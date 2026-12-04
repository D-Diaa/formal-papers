module

public import PaperLib.NumberTheory.Divisor.DirichletHyperbolaShiu.DirichletHyperbolaHooley
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Davenport's Theorem for Abundant and $k$-Free Abundant Integers: Analytic Preliminaries

This module develops the finite prime-power truncation and CRT concentration machinery for Harold
Davenport's theorem (1933) on the natural asymptotic density distribution of the abundancy index
$I(n) = \sigma_1(n) / n$, both unrestricted and restricted to $k$-free integers ($k \ge 2$), using
standard Lean axioms (with the natural-density and witness corollaries developed downstream in
`DavenportNaturalDensity`):

1. **Truncated prime-factor models and Parseval mean-square identity**: finite prime-power
   truncations `cappedAbundancy` over `Nat.primesLE`, periodic distribution functions
   `truncAbundantDensity` and `truncKFreeAbundantDensity`, limiting distributions
   `abundantDistribution` and `kFreeAbundantDistribution`, and the exact Parseval mean-square
   identity `finiteCharFun_parseval_meanSquare` on $[-T, T]$.
2. **Odd-prime product injectivity and CRT concentration**: injectivity of
   $S \mapsto \prod_{p \in S} (1 + 1/p)$ over finite sets of odd primes
   (`oddPrime_prod_abundancy_injective`), quantitative Chinese Remainder concentration bounds over
   prime-interval tails (`exists_crt_cutoff`, `truncKFreeAbundantDensity_sub_lt`), and continuity
   of `abundantDistribution`.

## Main declarations

- `cappedAbundancy`, `cappedAbundancy_le_abundancyIndex`, `cappedAbundancy_mono_left`,
  `cappedAbundancy_mono_right`: $(y, A)$-truncated abundancy index over `Nat.primesLE y`.
- `truncAbundantDensity`, `truncKFreeAbundantDensity`, `hasNaturalDensity_truncAbundant`,
  `hasNaturalDensity_truncKFreeAbundant`: periodic truncated abundancy tail probabilities and their
  natural densities.
- `abundantDistribution`, `kFreeAbundantDistribution`: Davenport's limiting abundancy distribution
  $D(t)$ and $k$-free distribution $D_k(t)$.
- `finiteCharFun_parseval_meanSquare`: exact Parseval mean-square identity on $[-T, T]$ for finite
  exponential sums.
- `oddPrime_prod_abundancy_injective`, `exists_crt_cutoff`, `truncKFreeAbundantDensity_sub_lt`,
  `continuous_abundantDistribution`: injectivity of odd-prime abundancy products, quantitative CRT
  cutoff and concentration bounds, and continuity of `abundantDistribution`.
-/

public section

namespace PaperLib.NumberTheory.HyperbolaSatakeProth

/-! ### 1. Truncated Prime-Factor Models, CRT Characteristic Functions, and Parseval -/

private lemma prod_primesLE_pow_pos (y K : ℕ) : 1 ≤ ∏ p ∈ Nat.primesLE y, p ^ K :=
  Finset.one_le_prod fun p hp ↦ Nat.one_le_pow K p (Nat.prime_of_mem_primesLE hp).pos

private lemma rat_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl hf

private lemma rat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hm := Finset.mem_insert_self a t
    exact mul_le_mul (hfg a hm)
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a hm).trans (hfg a hm))

private lemma rat_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℚ)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i hi ↦ by linarith [hf i (hst hi)])
    (rat_one_le_prod _ _ fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1)

/-- The `y`-truncated, `A`-capped abundancy index
`I_{y,A}(n) = ∏_{p ≤ y} I(p^{min(v_p(n), A)})`. -/
@[expose] def cappedAbundancy (y A n : ℕ) : ℚ :=
  ∏ p ∈ Nat.primesLE y, (p ^ min (n.factorization p) A).abundancyIndex

/-- Definitional unfolding of `cappedAbundancy`. -/
theorem cappedAbundancy_def (y A n : ℕ) :
    cappedAbundancy y A n =
      ∏ p ∈ Nat.primesLE y, (p ^ min (n.factorization p) A).abundancyIndex :=
  rfl

/-- `cappedAbundancy` at prime cutoff `0` equals `1`. -/
@[simp] theorem cappedAbundancy_zero_left (A n : ℕ) : cappedAbundancy 0 A n = 1 := by
  simp [cappedAbundancy, Nat.primesLE_zero]

/-- `cappedAbundancy` at prime cutoff `1` equals `1`. -/
@[simp] theorem cappedAbundancy_one_left (A n : ℕ) : cappedAbundancy 1 A n = 1 := by
  simp [cappedAbundancy, Nat.primesLE_one]

/-- `cappedAbundancy` at exponent cap `0` equals `1`. -/
@[simp] theorem cappedAbundancy_zero_mid (y n : ℕ) : cappedAbundancy y 0 n = 1 := by
  simp [cappedAbundancy, Nat.abundancyIndex_one]

/-- `cappedAbundancy` evaluated at `0` equals `1`. -/
@[simp] theorem cappedAbundancy_zero_right (y A : ℕ) : cappedAbundancy y A 0 = 1 := by
  simp [cappedAbundancy, Nat.abundancyIndex_one]

/-- `cappedAbundancy` evaluated at `1` equals `1`. -/
@[simp] theorem cappedAbundancy_one_right (y A : ℕ) : cappedAbundancy y A 1 = 1 := by
  simp [cappedAbundancy, Nat.abundancyIndex_one]

/-- `1 ≤ cappedAbundancy y A n` for all `y, A, n`. -/
theorem one_le_cappedAbundancy (y A n : ℕ) : 1 ≤ cappedAbundancy y A n :=
  rat_one_le_prod _ _ fun p hp ↦ by
    simpa [Nat.abundancyIndex_one] using
      Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).pos.ne')
        (one_dvd _)

/-- `cappedAbundancy y A n ≤ n.abundancyIndex` for all `n ≠ 0`. -/
theorem cappedAbundancy_le_abundancyIndex (y A n : ℕ) (hn : n ≠ 0) :
    cappedAbundancy y A n ≤ n.abundancyIndex := by
  rw [cappedAbundancy_def, Nat.abundancyIndex_eq_prod_primeFactors hn,
    show Nat.primesLE y =
        (Nat.primesLE y ∩ n.primeFactors) ∪ (Nat.primesLE y \ n.primeFactors) from by
      ext; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto,
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
  have hrest : ∏ p ∈ Nat.primesLE y \ n.primeFactors,
      (p ^ min (n.factorization p) A).abundancyIndex = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      have hnot : p ∉ n.factorization.support := by
        rw [Nat.support_factorization]; exact (Finset.mem_sdiff.mp hp).2
      simp [Finsupp.notMem_support_iff.mp hnot, Nat.abundancyIndex_one]
  rw [hrest, mul_one]
  refine (rat_prod_le_prod _ _ _ (fun _ _ ↦ Nat.abundancyIndex_nonneg _) fun p hp ↦
    Nat.abundancyIndex_le_of_dvd (pow_ne_zero _
      (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).pos.ne')
      (Nat.pow_dvd_pow p (min_le_left _ _))).trans
    (rat_prod_le_prod_of_subset Finset.inter_subset_right _ fun p hp ↦ by
      simpa [Nat.abundancyIndex_one] using
        Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ (Nat.pos_of_mem_primeFactors hp).ne')
          (one_dvd _))

/-- Monotonicity of `cappedAbundancy` in the exponent cap `A`. -/
theorem cappedAbundancy_mono_right (y : ℕ) {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) (n : ℕ) :
    cappedAbundancy y A₁ n ≤ cappedAbundancy y A₂ n :=
  rat_prod_le_prod _ _ _ (fun _ _ ↦ Nat.abundancyIndex_nonneg _) fun p hp ↦
    Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).pos.ne')
      (Nat.pow_dvd_pow p (min_le_min_left _ hA))

/-- Monotonicity of `cappedAbundancy` in the prime cutoff `y`. -/
theorem cappedAbundancy_mono_left {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) (A n : ℕ) :
    cappedAbundancy y₁ A n ≤ cappedAbundancy y₂ A n :=
  rat_prod_le_prod_of_subset (Nat.primesLE_mono hy) _ fun p hp ↦ by
    simpa [Nat.abundancyIndex_one] using
      Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).pos.ne')
        (one_dvd _)

private lemma min_factorization_eq_of_mod_eq {p K A a b : ℕ} (hp : p.Prime)
    (hAK : A ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) (hmod : a % p ^ K = b % p ^ K) :
    min (a.factorization p) A = min (b.factorization p) A := by
  have hle : ∀ j ≤ A, (j ≤ min (a.factorization p) A ↔ j ≤ min (b.factorization p) A) :=
    fun j hj ↦ by
      simp only [le_min_iff, and_iff_left hj]
      rw [← hp.pow_dvd_iff_le_factorization (by omega),
        ← hp.pow_dvd_iff_le_factorization (by omega), Nat.dvd_iff_mod_eq_zero,
        Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow p (hj.trans hAK)),
        ← Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow p (hj.trans hAK)), hmod]
  exact Nat.le_antisymm ((hle _ (min_le_right _ _)).mp le_rfl)
    ((hle _ (min_le_right _ _)).mpr le_rfl)

private lemma cappedAbundancy_mod_eq {y K A a b : ℕ} (hAK : A ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmod : a % (∏ p ∈ Nat.primesLE y, p ^ K) = b % (∏ p ∈ Nat.primesLE y, p ^ K)) :
    cappedAbundancy y A a = cappedAbundancy y A b :=
  Finset.prod_congr rfl fun p hp ↦ by
    have hpk := Finset.dvd_prod_of_mem (fun q ↦ q ^ K) hp
    rw [min_factorization_eq_of_mod_eq (Nat.prime_of_mem_primesLE hp) hAK ha hb
      (by rw [← Nat.mod_mod_of_dvd a hpk, ← Nat.mod_mod_of_dvd b hpk, hmod])]

/-- Exact periodic tail probability of the `(y, A)`-truncated abundancy index. -/
@[expose] noncomputable def truncAbundantDensity (y A : ℕ) (t : ℝ) : ℝ :=
  (((Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ (A + 1))).filter
    (fun n ↦ t ≤ (cappedAbundancy y A n : ℝ))).card : ℝ) /
    ((∏ p ∈ Nat.primesLE y, p ^ (A + 1) : ℕ) : ℝ)

/-- Definitional unfolding of `truncAbundantDensity`. -/
theorem truncAbundantDensity_def (y A : ℕ) (t : ℝ) :
    truncAbundantDensity y A t =
      (((Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ (A + 1))).filter
        (fun n ↦ t ≤ (cappedAbundancy y A n : ℝ))).card : ℝ) /
        ((∏ p ∈ Nat.primesLE y, p ^ (A + 1) : ℕ) : ℝ) :=
  rfl

/-- At prime cutoff `0`, `truncAbundantDensity 0 A t` is `1` for `t ≤ 1` and `0` otherwise. -/
@[simp] theorem truncAbundantDensity_zero_left (A : ℕ) (t : ℝ) :
    truncAbundantDensity 0 A t = if t ≤ 1 then 1 else 0 := by
  rw [truncAbundantDensity_def, Nat.primesLE_zero]
  split_ifs with ht <;> simp [ht]

/-- At prime cutoff `1`, `truncAbundantDensity 1 A t` is `1` for `t ≤ 1` and `0` otherwise. -/
@[simp] theorem truncAbundantDensity_one_left (A : ℕ) (t : ℝ) :
    truncAbundantDensity 1 A t = if t ≤ 1 then 1 else 0 := by
  rw [truncAbundantDensity_def, Nat.primesLE_one]
  split_ifs with ht <;> simp [ht]

/-- Exact periodic tail probability for `k`-free `(y)`-truncated abundancy. -/
@[expose] noncomputable def truncKFreeAbundantDensity (k y : ℕ) (t : ℝ) : ℝ :=
  (((Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ k)).filter
    (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
      t ≤ (cappedAbundancy y (k - 1) n : ℝ))).card : ℝ) /
    ((∏ p ∈ Nat.primesLE y, p ^ k : ℕ) : ℝ)

/-- Definitional unfolding of `truncKFreeAbundantDensity`. -/
theorem truncKFreeAbundantDensity_def (k y : ℕ) (t : ℝ) :
    truncKFreeAbundantDensity k y t =
      (((Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ k)).filter
        (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
          t ≤ (cappedAbundancy y (k - 1) n : ℝ))).card : ℝ) /
        ((∏ p ∈ Nat.primesLE y, p ^ k : ℕ) : ℝ) :=
  rfl

/-- At prime cutoff `0`, `truncKFreeAbundantDensity k 0 t` is `1` for `t ≤ 1` and `0`
otherwise. -/
@[simp] theorem truncKFreeAbundantDensity_zero_mid (k : ℕ) (t : ℝ) :
    truncKFreeAbundantDensity k 0 t = if t ≤ 1 then 1 else 0 := by
  rw [truncKFreeAbundantDensity_def, Nat.primesLE_zero]
  split_ifs with ht <;> simp [ht]

/-- At prime cutoff `1`, `truncKFreeAbundantDensity k 1 t` is `1` for `t ≤ 1` and `0`
otherwise. -/
@[simp] theorem truncKFreeAbundantDensity_one_mid (k : ℕ) (t : ℝ) :
    truncKFreeAbundantDensity k 1 t = if t ≤ 1 then 1 else 0 := by
  rw [truncKFreeAbundantDensity_def, Nat.primesLE_one]
  split_ifs with ht <;> simp [ht]

/-- Davenport's abundancy distribution function `D(t) = sup_{y, A} P(I_{y,A} ≥ t)`. -/
@[expose] noncomputable def abundantDistribution (t : ℝ) : ℝ :=
  ⨆ y : ℕ, ⨆ A : ℕ, truncAbundantDensity y A t

/-- Definitional unfolding of `abundantDistribution`. -/
theorem abundantDistribution_def (t : ℝ) :
    abundantDistribution t = ⨆ y : ℕ, ⨆ A : ℕ, truncAbundantDensity y A t :=
  rfl

/-- `k`-free abundancy distribution function
`D_k(t) = limsup_{y → ∞} P(IsKFree_{y}(k) ∧ I_y ≥ t)`. -/
@[expose] noncomputable def kFreeAbundantDistribution (k : ℕ) (t : ℝ) : ℝ :=
  Filter.limsup (fun y : ℕ ↦ truncKFreeAbundantDensity k y t) Filter.atTop

/-- Definitional unfolding of `kFreeAbundantDistribution`. -/
theorem kFreeAbundantDistribution_def (k : ℕ) (t : ℝ) :
    kFreeAbundantDistribution k t =
      Filter.limsup (fun y : ℕ ↦ truncKFreeAbundantDensity k y t) Filter.atTop :=
  rfl

/-- Natural asymptotic density of `{n ≥ 1 | t ≤ cappedAbundancy y A n}` equals
`truncAbundantDensity y A t`. -/
theorem hasNaturalDensity_truncAbundant (y A : ℕ) (t : ℝ) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y A n : ℝ)}
      (truncAbundantDensity y A t) := by
  classical
  set M := ∏ p ∈ Nat.primesLE y, p ^ (A + 1)
  have hper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a % M = b % M →
      (a ∈ {n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y A n : ℝ)} ↔
        b ∈ {n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y A n : ℝ)}) := fun a b ha hb hmod ↦ by
    simp only [Set.mem_ofPred_eq]; rw [cappedAbundancy_mod_eq (Nat.le_succ A) ha hb hmod]; tauto
  have hd := hasNaturalDensity_periodic (prod_primesLE_pow_pos y (A + 1)) hper
  rwa [show ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y A n : ℝ)})) =
      (Finset.Icc 1 M).filter (fun n ↦ t ≤ (cappedAbundancy y A n : ℝ)) from by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]; tauto] at hd

/-- Natural asymptotic density of the truncated `k`-free abundant set equals
`truncKFreeAbundantDensity k y t`. -/
theorem hasNaturalDensity_truncKFreeAbundant (k y : ℕ) (t : ℝ) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t ≤ (cappedAbundancy y (k - 1) n : ℝ)}
      (truncKFreeAbundantDensity k y t) := by
  classical
  set M := ∏ p ∈ Nat.primesLE y, p ^ k
  have hper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a % M = b % M →
      (a ∈ {n : ℕ | 1 ≤ n ∧ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t ≤ (cappedAbundancy y (k - 1) n : ℝ)} ↔
        b ∈ {n : ℕ | 1 ≤ n ∧ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
          t ≤ (cappedAbundancy y (k - 1) n : ℝ)}) := fun a b ha hb hmod ↦ by
    simp only [Set.mem_ofPred_eq]
    have hdvd : ∀ p ∈ Nat.primesLE y, (p ^ k ∣ a ↔ p ^ k ∣ b) := fun p hp ↦ by
      have hp_dvd : p ^ k ∣ M := Finset.dvd_prod_of_mem _ hp
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        ← Nat.mod_mod_of_dvd a hp_dvd, ← Nat.mod_mod_of_dvd b hp_dvd, hmod]
    rw [cappedAbundancy_mod_eq (Nat.sub_le k 1) ha hb hmod]
    simp only [ha, hb, true_and]
    exact and_congr (forall₂_congr fun p hp ↦ not_congr (hdvd p hp)) Iff.rfl
  have hd := hasNaturalDensity_periodic (prod_primesLE_pow_pos y k) hper
  rwa [show ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | 1 ≤ n ∧
      (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧ t ≤ (cappedAbundancy y (k - 1) n : ℝ)})) =
      (Finset.Icc 1 M).filter (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t ≤ (cappedAbundancy y (k - 1) n : ℝ)) from by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]; tauto] at hd

/-- Nonnegativity of `truncAbundantDensity`. -/
theorem truncAbundantDensity_nonneg (y A : ℕ) (t : ℝ) : 0 ≤ truncAbundantDensity y A t := by
  rw [truncAbundantDensity_def]; positivity

/-- Upper bound `truncAbundantDensity y A t ≤ 1`. -/
theorem truncAbundantDensity_le_one (y A : ℕ) (t : ℝ) : truncAbundantDensity y A t ≤ 1 :=
  hasNaturalDensity_mono (Set.subset_univ _) (hasNaturalDensity_truncAbundant y A t)
    hasNaturalDensity_univ

/-- Antitonicity of `truncAbundantDensity` in `t`. -/
theorem truncAbundantDensity_antitone (y A : ℕ) : Antitone (truncAbundantDensity y A) := by
  intro _ _ ht
  refine hasNaturalDensity_mono ?_
    (hasNaturalDensity_truncAbundant y A _) (hasNaturalDensity_truncAbundant y A _)
  exact fun _ hn ↦ ⟨hn.1, ht.trans hn.2⟩

/-- For `t ≤ 1`, `truncAbundantDensity y A t = 1`. -/
theorem truncAbundantDensity_of_le_one (y A : ℕ) {t : ℝ} (ht : t ≤ 1) :
    truncAbundantDensity y A t = 1 := by
  have huniv : {n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y A n : ℝ)} = Set.univ \ {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact ⟨fun h ↦ by omega,
      fun hn ↦ ⟨by omega, ht.trans (by exact_mod_cast one_le_cappedAbundancy y A n)⟩⟩
  exact hasNaturalDensity_unique (huniv ▸ hasNaturalDensity_truncAbundant y A t) (by
    simpa using hasNaturalDensity_sdiff_of_subset (Set.subset_univ _)
      (hasNaturalDensity_of_finite (Set.finite_singleton 0)) hasNaturalDensity_univ)

/-- At `t = 0`, `truncAbundantDensity y A 0 = 1`. -/
@[simp] theorem truncAbundantDensity_zero (y A : ℕ) : truncAbundantDensity y A 0 = 1 :=
  truncAbundantDensity_of_le_one y A zero_le_one

/-- At `t = 1`, `truncAbundantDensity y A 1 = 1`. -/
@[simp] theorem truncAbundantDensity_one (y A : ℕ) : truncAbundantDensity y A 1 = 1 :=
  truncAbundantDensity_of_le_one y A le_rfl

/-- Monotonicity of `truncAbundantDensity` in `A`. -/
theorem truncAbundantDensity_mono_right (y : ℕ) {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) (t : ℝ) :
    truncAbundantDensity y A₁ t ≤ truncAbundantDensity y A₂ t := by
  refine hasNaturalDensity_mono ?_
    (hasNaturalDensity_truncAbundant y A₁ t) (hasNaturalDensity_truncAbundant y A₂ t)
  exact fun n hn ↦ ⟨hn.1, hn.2.trans (Rat.cast_le.mpr (cappedAbundancy_mono_right y hA n))⟩

/-- Monotonicity of `truncAbundantDensity` in `y`. -/
theorem truncAbundantDensity_mono_left {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) (A : ℕ) (t : ℝ) :
    truncAbundantDensity y₁ A t ≤ truncAbundantDensity y₂ A t := by
  refine hasNaturalDensity_mono ?_
    (hasNaturalDensity_truncAbundant y₁ A t) (hasNaturalDensity_truncAbundant y₂ A t)
  exact fun n hn ↦ ⟨hn.1, hn.2.trans (Rat.cast_le.mpr (cappedAbundancy_mono_left hy A n))⟩

/-- Nonnegativity of `truncKFreeAbundantDensity`. -/
theorem truncKFreeAbundantDensity_nonneg (k y : ℕ) (t : ℝ) :
    0 ≤ truncKFreeAbundantDensity k y t := by
  rw [truncKFreeAbundantDensity_def]; positivity

/-- Upper bound `truncKFreeAbundantDensity k y t ≤ 1`. -/
theorem truncKFreeAbundantDensity_le_one (k y : ℕ) (t : ℝ) :
    truncKFreeAbundantDensity k y t ≤ 1 :=
  hasNaturalDensity_mono (Set.subset_univ _) (hasNaturalDensity_truncKFreeAbundant k y t)
    hasNaturalDensity_univ

/-- Antitonicity of `truncKFreeAbundantDensity k y` in `t`. -/
theorem truncKFreeAbundantDensity_antitone (k y : ℕ) :
    Antitone (truncKFreeAbundantDensity k y) := by
  intro _ _ ht
  refine hasNaturalDensity_mono ?_
    (hasNaturalDensity_truncKFreeAbundant k y _) (hasNaturalDensity_truncKFreeAbundant k y _)
  exact fun _ hn ↦ ⟨hn.1, hn.2.1, ht.trans hn.2.2⟩

private lemma bddAbove_truncAbundant_A (y : ℕ) (t : ℝ) :
    BddAbove (Set.range fun A : ℕ ↦ truncAbundantDensity y A t) :=
  ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ truncAbundantDensity_le_one y A t⟩

private lemma bddAbove_truncAbundant_y (t : ℝ) :
    BddAbove (Set.range fun y : ℕ ↦ ⨆ A : ℕ, truncAbundantDensity y A t) :=
  ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ ciSup_le fun A ↦ truncAbundantDensity_le_one y A t⟩

/-- Every truncated abundant density is bounded above by `abundantDistribution`. -/
theorem truncAbundantDensity_le_abundantDistribution (y A : ℕ) (t : ℝ) :
    truncAbundantDensity y A t ≤ abundantDistribution t :=
  (le_ciSup (bddAbove_truncAbundant_A y t) A).trans (le_ciSup (bddAbove_truncAbundant_y t) y)

/-- Nonnegativity of `abundantDistribution`. -/
theorem abundantDistribution_nonneg (t : ℝ) : 0 ≤ abundantDistribution t :=
  (truncAbundantDensity_nonneg 0 0 t).trans (truncAbundantDensity_le_abundantDistribution 0 0 t)

/-- Upper bound `abundantDistribution t ≤ 1`. -/
theorem abundantDistribution_le_one (t : ℝ) : abundantDistribution t ≤ 1 :=
  ciSup_le fun y ↦ ciSup_le fun A ↦ truncAbundantDensity_le_one y A t

/-- Antitonicity of `abundantDistribution`. -/
theorem abundantDistribution_antitone : Antitone abundantDistribution := fun t₁ _ ht ↦
  ciSup_le fun y ↦ ciSup_le fun A ↦
    (truncAbundantDensity_antitone y A ht).trans
      (truncAbundantDensity_le_abundantDistribution y A t₁)

/-- For `t ≤ 1`, `abundantDistribution t = 1`. -/
theorem abundantDistribution_of_le_one {t : ℝ} (ht : t ≤ 1) : abundantDistribution t = 1 :=
  le_antisymm (abundantDistribution_le_one t) <| by
    calc (1 : ℝ) = truncAbundantDensity 0 0 t := (truncAbundantDensity_of_le_one 0 0 ht).symm
      _ ≤ abundantDistribution t := truncAbundantDensity_le_abundantDistribution 0 0 t

/-- At `t = 0`, `abundantDistribution 0 = 1`. -/
@[simp] theorem abundantDistribution_zero : abundantDistribution 0 = 1 :=
  abundantDistribution_of_le_one zero_le_one

/-- At `t = 1`, `abundantDistribution 1 = 1`. -/
@[simp] theorem abundantDistribution_one : abundantDistribution 1 = 1 :=
  abundantDistribution_of_le_one le_rfl

/-- Exact Parseval mean-square identity on `[-T, T]` for any finite exponential sum
`φ(t) = ∑ i ∈ s, w_i e^{i t x_i}`. -/
theorem finiteCharFun_parseval_meanSquare {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (1 / (2 * T)) * ∫ t in (-T)..T,
        ‖∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x i : ℂ))‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (w i * w j) *
        (if x i = x j then (1 : ℝ) else Real.sin (T * (x i - x j)) / (T * (x i - x j))) := by
  have hint_fn : ∀ i j : ι, IntervalIntegrable
      (fun t : ℝ ↦ ((w i * w j : ℝ) : ℂ) *
        Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (t : ℂ)))
      MeasureTheory.volume (-T) T := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hid : ∀ t : ℝ,
      (‖∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x i : ℂ))‖ ^ 2 : ℝ) =
      Complex.re (∑ i ∈ s, ∑ j ∈ s, ((w i * w j : ℝ) : ℂ) *
        Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (t : ℂ))) := fun t ↦ by
    set S := ∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x i : ℂ))
    have hconj : S * starRingEnd ℂ S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.mul_conj' S
    have hprod : S * starRingEnd ℂ S = ∑ i ∈ s, ∑ j ∈ s, ((w i * w j : ℝ) : ℂ) *
        Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (t : ℂ)) := by
      dsimp only [S]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [← hprod, hconj, Complex.ofReal_re]
  have hcomm : ∫ t in (-T)..T, Complex.re (∑ i ∈ s, ∑ j ∈ s, ((w i * w j : ℝ) : ℂ) *
      Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (t : ℂ))) =
      Complex.re (∫ t in (-T)..T, ∑ i ∈ s, ∑ j ∈ s, ((w i * w j : ℝ) : ℂ) *
        Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (t : ℂ))) :=
    Complex.reCLM.intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_congr fun t _ ↦ hid t, hcomm,
    intervalIntegral.integral_finsetSum fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_fn i j, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hij
  · rw [hij, sub_self, Complex.ofReal_zero, mul_zero]
    simp only [zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      Complex.real_smul, mul_one]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hT.ne']; ring
  · have hne : x i - x j ≠ 0 := sub_ne_zero.mpr hij
    have hc : Complex.I * ((x i - x j : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (T : ℂ)) =
        ((Real.cos (T * (x i - x j)) : ℝ) : ℂ) +
          ((Real.sin (T * (x i - x j)) : ℝ) : ℂ) * Complex.I := by
      rw [show (Complex.I * ((x i - x j : ℝ) : ℂ)) * (T : ℂ) =
          ((T * (x i - x j) : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * ((-T : ℝ) : ℂ)) =
        ((Real.cos (T * (x i - x j)) : ℝ) : ℂ) -
          ((Real.sin (T * (x i - x j)) : ℝ) : ℂ) * Complex.I := by
      rw [show (Complex.I * ((x i - x j : ℝ) : ℂ)) * ((-T : ℝ) : ℂ) =
          ((-(T * (x i - x j)) : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hexp : (Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * (T : ℂ)) -
        Complex.exp ((Complex.I * ((x i - x j : ℝ) : ℂ)) * ((-T : ℝ) : ℂ))) /
        (Complex.I * ((x i - x j : ℝ) : ℂ)) =
        (((2 : ℝ) * Real.sin (T * (x i - x j)) / (x i - x j) : ℝ) : ℂ) := by
      rw [h1, h2]; field_simp [hc, Complex.ofReal_ne_zero.mpr hne]; push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]; field_simp [hT.ne', hne]

/-! ### 2. Odd-Prime Product Injectivity, CRT Concentration, and Continuity -/

private lemma prime_abundancyIndex_pow_one {p : ℕ} (hp : p.Prime) :
    (p ^ 1).abundancyIndex = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
  rw [Nat.Prime.abundancyIndex_pow_eq_sub_div hp 1]
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast; field_simp [hp1, hp0]; ring

private lemma oddPrime_max_not_mem_left {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hA : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) (hB : ∀ q ∈ B, q.Prime ∧ 3 ≤ q)
    (hmul : (∏ p ∈ A, (p + 1)) * (∏ q ∈ B, q) = (∏ q ∈ B, (q + 1)) * (∏ p ∈ A, p))
    {m : ℕ} (hmA : m ∈ A) (hmax : ∀ x ∈ A ∪ B, x ≤ m) : False := by
  have hm_pr : m.Prime := (hA m hmA).1
  have hm3 : 3 ≤ m := (hA m hmA).2
  have hm_dvd_A : m ∣ ∏ p ∈ A, p := Finset.dvd_prod_of_mem _ hmA
  have hm_dvd : m ∣ (∏ p ∈ A, (p + 1)) * (∏ q ∈ B, q) := by
    rw [hmul]; exact dvd_mul_of_dvd_right hm_dvd_A _
  rcases hm_pr.dvd_mul.mp hm_dvd with hdivA | hdivB
  · obtain ⟨p, hpA, hmp⟩ := hm_pr.prime.exists_mem_finset_dvd hdivA
    have hp_pr : p.Prime := (hA p hpA).1
    have hp3 : 3 ≤ p := (hA p hpA).2
    have hpm : p ≤ m := hmax p (Finset.mem_union_left B hpA)
    rcases eq_or_lt_of_le hpm with rfl | hlt
    · exact absurd (Nat.le_of_dvd one_pos ((Nat.dvd_add_right dvd_rfl).mp hmp)) (by omega)
    · have hp1_even : Even (p + 1) :=
        (Nat.odd_iff.mpr (hp_pr.eq_two_or_odd.resolve_left (by omega))).add_one
      have hm_odd : Odd m := Nat.odd_iff.mpr (hm_pr.eq_two_or_odd.resolve_left (by omega))
      have hne : p + 1 ≠ m := fun heq ↦ (Nat.not_odd_iff_even.mpr (heq ▸ hp1_even)) hm_odd
      have hm_le : m ≤ p + 1 := Nat.le_of_dvd (by omega) hmp
      omega
  · obtain ⟨q, hqB, hmq⟩ := hm_pr.prime.exists_mem_finset_dvd hdivB
    have hqm : m = q := ((Nat.dvd_prime (hB q hqB).1).mp hmq).resolve_left hm_pr.ne_one
    exact Finset.disjoint_left.mp hdisj hmA (hqm ▸ hqB)

/-- For finite sets `S₁, S₂` of odd primes, equality of `∏ p ∈ S, I(p)` forces `S₁ = S₂`. -/
theorem oddPrime_prod_abundancy_injective {S₁ S₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, p.Prime ∧ 3 ≤ p) (hS₂ : ∀ p ∈ S₂, p.Prime ∧ 3 ≤ p)
    (heq : ∏ p ∈ S₁, (p ^ 1).abundancyIndex = ∏ p ∈ S₂, (p ^ 1).abundancyIndex) :
    S₁ = S₂ := by
  classical
  set C := S₁ ∩ S₂
  set A := S₁ \ S₂
  set B := S₂ \ S₁
  have hS1_split : S₁ = C ∪ A := by
    ext p; simp only [C, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hS2_split : S₂ = C ∪ B := by
    ext p; simp only [C, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hCA : Disjoint C A := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hCB : Disjoint C B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hC_ne : ∏ p ∈ C, (p ^ 1).abundancyIndex ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (Nat.abundancyIndex_pos (pow_pos (hS₁ p (Finset.mem_inter.mp hp).1).1.pos 1)).ne'
  rw [hS1_split, Finset.prod_union hCA, hS2_split, Finset.prod_union hCB] at heq
  have hAB_eq : ∏ p ∈ A, (p ^ 1).abundancyIndex = ∏ q ∈ B, (q ^ 1).abundancyIndex :=
    mul_left_cancel₀ hC_ne heq
  have hA : ∀ p ∈ A, p.Prime ∧ 3 ≤ p := fun p hp ↦ hS₁ p (Finset.mem_sdiff.mp hp).1
  have hB : ∀ q ∈ B, q.Prime ∧ 3 ≤ q := fun q hq ↦ hS₂ q (Finset.mem_sdiff.mp hq).1
  have hA_rat : ∏ p ∈ A, (p ^ 1).abundancyIndex =
      ((∏ p ∈ A, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ A, p : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl fun p hp ↦ prime_abundancyIndex_pow_one (hA p hp).1,
      Finset.prod_div_distrib]
    push_cast; rfl
  have hB_rat : ∏ q ∈ B, (q ^ 1).abundancyIndex =
      ((∏ q ∈ B, (q + 1) : ℕ) : ℚ) / ((∏ q ∈ B, q : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl fun q hq ↦ prime_abundancyIndex_pow_one (hB q hq).1,
      Finset.prod_div_distrib]
    push_cast; rfl
  have hA_pos : ((∏ p ∈ A, p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun p hp ↦ (hA p hp).1.pos).ne'
  have hB_pos : ((∏ q ∈ B, q : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun q hq ↦ (hB q hq).1.pos).ne'
  rw [hA_rat, hB_rat, div_eq_div_iff hA_pos hB_pos] at hAB_eq
  have hmul : (∏ p ∈ A, (p + 1)) * (∏ q ∈ B, q) = (∏ q ∈ B, (q + 1)) * (∏ p ∈ A, p) := by
    exact_mod_cast hAB_eq
  by_contra hne
  have hU_ne : (A ∪ B).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hE
    apply hne; ext p
    have hp1 : p ∉ A := fun h ↦ by rw [hE.1] at h; exact Finset.notMem_empty p h
    have hp2 : p ∉ B := fun h ↦ by rw [hE.2] at h; exact Finset.notMem_empty p h
    simp only [A, B, Finset.mem_sdiff] at hp1 hp2
    tauto
  set m := (A ∪ B).max' hU_ne
  have hm_mem : m ∈ A ∪ B := Finset.max'_mem (A ∪ B) hU_ne
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rcases Finset.mem_union.mp hm_mem with hmA | hmB
  · exact oddPrime_max_not_mem_left hdisj hA hB hmul hmA fun x hx ↦ Finset.le_max' _ x hx
  · exact oddPrime_max_not_mem_left hdisj.symm hB hA hmul.symm hmB fun x hx ↦
      Finset.le_max' _ x (by simpa [Finset.union_comm] using hx)

private lemma exists_gap_oddPrime_prod (P₀ : Finset ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime ∧ 3 ≤ p) :
    ∃ η : ℝ, 0 < η ∧ ∀ S₁ ⊆ P₀, ∀ S₂ ⊆ P₀, S₁ ≠ S₂ →
      η ≤ |∏ p ∈ S₁, ((p ^ 1).abundancyIndex : ℝ) -
        ∏ p ∈ S₂, ((p ^ 1).abundancyIndex : ℝ)| := by
  classical
  let val : Finset ℕ → ℝ := fun S ↦ ∏ p ∈ S, ((p ^ 1).abundancyIndex : ℝ)
  let pairs := (P₀.powerset ×ˢ P₀.powerset).filter fun uv ↦ uv.1 ≠ uv.2
  let diffs := pairs.image fun uv ↦ |val uv.1 - val uv.2|
  by_cases hne : diffs.Nonempty
  · refine ⟨diffs.min' hne, ?_, fun S₁ hS1 S₂ hS2 hS12 ↦ ?_⟩
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨⟨S₁, S₂⟩, hpair, rfl⟩ := Finset.mem_image.mp hd
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hpair
      refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hpair.2 ?_)
      refine oddPrime_prod_abundancy_injective (fun p hp ↦ hP₀ p (hpair.1.1 hp))
        (fun p hp ↦ hP₀ p (hpair.1.2 hp)) ?_
      dsimp only [val] at heq
      exact_mod_cast heq
    · exact Finset.min'_le diffs _ (Finset.mem_image.mpr ⟨(S₁, S₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hS1, Finset.mem_powerset.mpr hS2⟩, hS12⟩, rfl⟩)
  · refine ⟨1, zero_lt_one, fun S₁ hS1 S₂ hS2 hS12 ↦ ?_⟩
    exfalso
    exact hne ⟨|val S₁ - val S₂|, Finset.mem_image.mpr ⟨(S₁, S₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hS1, Finset.mem_powerset.mpr hS2⟩, hS12⟩, rfl⟩⟩

private lemma sum_Ioc_add_one_div_sq_le (y k : ℕ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Ioc y (y + k), (1 : ℝ) / (d : ℝ) ^ 2 ≤
      1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ioc y (y + (k + 1)) = Finset.Ioc y (y + k) ∪ {y + k + 1} := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
      Finset.sum_singleton]
    have hm0 : (0 : ℝ) < ((y + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ y + k)
    have hstep : (1 : ℝ) / (((y + k + 1 : ℕ) : ℝ)) ^ 2 ≤
        1 / ((y + k : ℕ) : ℝ) - 1 / (((y + k + 1 : ℕ) : ℝ)) := by
      rw [show (((y + k + 1 : ℕ) : ℝ)) = ((y + k : ℕ) : ℝ) + 1 by push_cast; ring,
        div_sub_div _ _ hm0.ne' (by linarith), one_mul, mul_one, add_sub_cancel_left]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    rw [show y + (k + 1) = y + k + 1 by omega]; linarith

/-- Telescoping bound `∑_{y < d ≤ N} 1/d² ≤ 1/y` for `1 ≤ y`. -/
theorem sum_Ioc_one_div_sq_le {y N : ℕ} (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Ioc y N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  by_cases hyN : N ≤ y
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ N)
  exact (sum_Ioc_add_one_div_sq_le y k hy).trans (sub_le_self _ (by positivity))

private lemma card_filter_Icc_dvd_local (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [show (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) from by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.pos_of_ne_zero (by rintro rfl; omega),
        (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, by linarith [(Nat.le_div_iff_mul_le hd).mp hkN]⟩, ⟨k, rfl⟩⟩]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (by omega) h),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_filter_range_prod_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (cond : ℕ → ℕ → Prop) [DecidableRel cond]
    (hcond : ∀ p ∈ s, ((Finset.range p).filter (cond p)).card ≤ p - 1) :
    ((Finset.range (∏ p ∈ s, p)).filter (fun x ↦ ∀ p ∈ s, cond p (x % p))).card ≤
      ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hQ_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq ↦ (hs' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hps ?_
      obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      rwa [((Nat.dvd_prime (hs' q hqs)).mp hpq).resolve_left hp.ne_one]
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hcard : ((Finset.range (p * ∏ q ∈ s, q)).filter
        (fun x ↦ ∀ q ∈ insert p s, cond q (x % q))).card ≤
        (((Finset.range p).filter (cond p)) ×ˢ
          ((Finset.range (∏ q ∈ s, q)).filter (fun y ↦ ∀ q ∈ s, cond q (y % q)))).card :=
      Finset.card_le_card_of_injOn (fun x ↦ (x % p, x % ∏ q ∈ s, q))
        (fun x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product]
            at hx ⊢
          refine ⟨⟨Nat.mod_lt x hp.pos, hx.2 p (Finset.mem_insert_self p s)⟩,
            Nat.mod_lt x hQ_pos, fun q hq ↦ ?_⟩
          rw [Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem _ hq)]
          exact hx.2 q (Finset.mem_insert_of_mem hq))
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
          have h1 : x₁ ≡ x₂ [MOD p] := congrArg Prod.fst heq
          have h2 : x₁ ≡ x₂ [MOD ∏ q ∈ s, q] := congrArg Prod.snd heq
          have hmod : x₁ ≡ x₂ [MOD p * ∏ q ∈ s, q] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
          change x₁ % (p * ∏ q ∈ s, q) = x₂ % (p * ∏ q ∈ s, q) at hmod
          rwa [Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at hmod)
    rw [Finset.card_product] at hcard
    have ih' := ih hs' fun q hq ↦ by
      convert hcond q (Finset.mem_insert_of_mem hq)
    have hp_cond : ((Finset.range p).filter (cond p)).card ≤ p - 1 := by
      convert hcond p (Finset.mem_insert_self p s)
    exact hcard.trans (Nat.mul_le_mul hp_cond ih')

private lemma card_filter_Icc_pow_prod_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {K : ℕ} (hK : 1 ≤ K) (S₀ : Finset ℕ) :
    ((Finset.Icc 1 (∏ p ∈ s, p ^ K)).filter
      (fun a ↦ ∀ p ∈ s, if p ∈ S₀ then p ∣ a else ¬ p ∣ a)).card ≤
      (∏ p ∈ s, (p - 1)) * ∏ p ∈ s, p ^ (K - 1) := by
  classical
  set P := ∏ p ∈ s, p
  set R := ∏ p ∈ s, p ^ (K - 1)
  have hM_eq : (∏ p ∈ s, p ^ K) = P * R := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hs p hp).pos
  rw [hM_eq]
  have hcond : ∀ p ∈ s, ((Finset.range p).filter
      (fun r ↦ if p ∈ S₀ then r = 0 else r ≠ 0)).card ≤ p - 1 := fun p hp ↦ by
    have hp2 : 2 ≤ p := (hs p hp).two_le
    by_cases hpS : p ∈ S₀
    · simp only [hpS, ↓reduceIte]
      have : (Finset.range p).filter (· = 0) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨(hs p hp).pos, rfl⟩⟩
      rw [this, Finset.card_singleton]; omega
    · simp only [hpS, ↓reduceIte]
      have : (Finset.range p).filter (· ≠ 0) = (Finset.range p).erase 0 := by
        ext r; simp [and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_range.mpr (hs p hp).pos),
        Finset.card_range]
  have hrange := card_filter_range_prod_le s hs (fun p r ↦ if p ∈ S₀ then r = 0 else r ≠ 0)
    (fun p hp ↦ by convert hcond p hp)
  have hbij : ((Finset.Icc 1 (P * R)).filter
      (fun a ↦ ∀ p ∈ s, if p ∈ S₀ then p ∣ a else ¬ p ∣ a)).card ≤
      ((Finset.range P).filter
        (fun x ↦ ∀ p ∈ s, if p ∈ S₀ then x % p = 0 else x % p ≠ 0)).card * R := by
    calc ((Finset.Icc 1 (P * R)).filter
          (fun a ↦ ∀ p ∈ s, if p ∈ S₀ then p ∣ a else ¬ p ∣ a)).card
        ≤ (((Finset.range P).filter
            (fun x ↦ ∀ p ∈ s, if p ∈ S₀ then x % p = 0 else x % p ≠ 0)) ×ˢ
              Finset.range R).card :=
          Finset.card_le_card_of_injOn (fun a ↦ (a % P, (a - 1) / P))
            (fun a ha ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
                Finset.mem_range] at ha ⊢
              refine ⟨⟨Nat.mod_lt a hP_pos, fun p hp ↦ ?_⟩, ?_⟩
              · have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hp
                have hm : (a % P) % p = a % p := Nat.mod_mod_of_dvd a hpP
                have h := ha.2 p hp
                by_cases hpS : p ∈ S₀
                · simp only [hpS, ↓reduceIte] at h ⊢; rwa [hm, ← Nat.dvd_iff_mod_eq_zero]
                · simp only [hpS, ↓reduceIte] at h ⊢; rw [hm, ne_eq,
                  ← Nat.dvd_iff_mod_eq_zero]; exact h
              · exact (Nat.div_lt_iff_lt_mul hP_pos).mpr (by rw [mul_comm]; omega))
            (fun a ha b hb hab ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
              have hq : (a - 1) / P = (b - 1) / P := congrArg Prod.snd hab
              have hr : (a - 1) + 1 ≡ (b - 1) + 1 [MOD P] := by
                have hfst := congrArg Prod.fst hab; dsimp only at hfst
                change (a - 1 + 1) % P = (b - 1 + 1) % P
                rw [Nat.sub_add_cancel ha.1.1, Nat.sub_add_cancel hb.1.1]
                exact hfst
              have hmod : (a - 1) % P = (b - 1) % P := Nat.ModEq.add_right_cancel' 1 hr
              have ha_eq := Nat.div_add_mod' (a - 1) P
              have hb_eq := Nat.div_add_mod' (b - 1) P
              rw [hq, hmod] at ha_eq; omega)
      _ = ((Finset.range P).filter
            (fun x ↦ ∀ p ∈ s, if p ∈ S₀ then x % p = 0 else x % p ≠ 0)).card * R := by
          rw [Finset.card_product, Finset.card_range]
  exact hbij.trans (Nat.mul_le_mul_right R (by convert hrange))

private lemma crt_split_concentration_aux {B Y y A : ℕ} (hB : 2 ≤ B)
    (hYy : Y ≤ y) (hA : 1 ≤ A) {ε η : ℝ}
    (hB_eps : 1 / (B : ℝ) < ε / 4)
    (hY_eps : ∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) < ε / 4)
    (hgap : ∀ S₁ ⊆ (Nat.primesLE Y).filter (B < ·),
      ∀ S₂ ⊆ (Nat.primesLE Y).filter (B < ·), S₁ ≠ S₂ →
      η ≤ |∏ p ∈ S₁, ((p ^ 1).abundancyIndex : ℝ) -
        ∏ p ∈ S₂, ((p ^ 1).abundancyIndex : ℝ)|) :
    ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ - t₁ ≤ η →
      (((Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ (A + 1))).filter
        (fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
          (cappedAbundancy y A n : ℝ) < t₂)).card : ℝ) /
        ((∏ p ∈ Nat.primesLE y, p ^ (A + 1) : ℕ) : ℝ) < ε / 2 := by
  classical
  set P₀ := (Nat.primesLE Y).filter (B < ·)
  have hP₀_pr : ∀ p ∈ P₀, p.Prime ∧ 3 ≤ p := fun p hp ↦ by
    have hpm := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hpm.1, by omega⟩
  intro t₁ t₂ _ht12 hwidth
  set Q := Nat.primesLE y \ P₀
  have hP₀_sub : P₀ ⊆ Nat.primesLE y := fun p hp ↦
    Nat.primesLE_mono hYy (Finset.mem_filter.mp hp).1
  have hPQ : Nat.primesLE y = P₀ ∪ Q := by
    ext p; simp only [Q, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hp ↦ by by_cases p ∈ P₀ <;> tauto, fun h ↦ h.elim (hP₀_sub ·) (·.1)⟩
  have hdisj : Disjoint P₀ Q := Finset.disjoint_sdiff
  set K := A + 1
  set M₀ := ∏ p ∈ P₀, p ^ K
  set M₁ := ∏ q ∈ Q, q ^ K
  set M := ∏ p ∈ Nat.primesLE y, p ^ K
  have hM_eq : M = M₀ * M₁ := by
    rw [show M = ∏ p ∈ P₀ ∪ Q, p ^ K from by rw [← hPQ], Finset.prod_union hdisj]
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun p hp ↦ pow_pos (hP₀_pr p hp).1.pos K
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1).pos K
  have hcop : Nat.Coprime M₀ M₁ :=
    Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ by
      have hp_pr := (hP₀_pr p hp).1
      have hq_pr := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun heq ↦ Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
      exact (hp_pr.coprime_iff_not_dvd.mpr fun hd ↦
        hne (((Nat.dvd_prime hq_pr).mp hd).resolve_left hp_pr.ne_one)).pow K K
  let f₀ : ℕ → ℝ := fun a ↦ ∏ p ∈ P₀, ((p ^ min (a.factorization p) A).abundancyIndex : ℝ)
  let f₁ : ℕ → ℝ := fun b ↦ ∏ q ∈ Q, ((q ^ min (b.factorization q) A).abundancyIndex : ℝ)
  have hf_eq : ∀ n : ℕ, 1 ≤ n → (cappedAbundancy y A n : ℝ) = f₀ n * f₁ n := fun n _ ↦ by
    rw [cappedAbundancy_def, hPQ, Finset.prod_union hdisj]; push_cast; rfl
  have hf₁_ge : ∀ b : ℕ, 1 ≤ f₁ b := fun b ↦
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun q hq ↦ by
      have hq_pr := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
      exact_mod_cast (by simpa [Nat.abundancyIndex_one] using
        Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ hq_pr.pos.ne') (one_dvd _) :
        1 ≤ (q ^ min (b.factorization q) A).abundancyIndex)
  have hf₀_mod : ∀ a n : ℕ, 1 ≤ a → 1 ≤ n → n ≡ a [MOD M₀] → f₀ n = f₀ a :=
    fun a n ha hn hmod ↦ Finset.prod_congr rfl fun p hp ↦ by
      have hpM := Finset.dvd_prod_of_mem (fun x ↦ x ^ K) hp
      change n % M₀ = a % M₀ at hmod
      rw [min_factorization_eq_of_mod_eq (hP₀_pr p hp).1 (Nat.le_succ A) hn ha
        (by rw [← Nat.mod_mod_of_dvd n hpM, ← Nat.mod_mod_of_dvd a hpM, hmod])]
  have hf₁_mod : ∀ b n : ℕ, 1 ≤ b → 1 ≤ n → n ≡ b [MOD M₁] → f₁ n = f₁ b :=
    fun b n hb hn hmod ↦ Finset.prod_congr rfl fun q hq ↦ by
      have hqM := Finset.dvd_prod_of_mem (fun x ↦ x ^ K) hq
      have hq_pr := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
      change n % M₁ = b % M₁ at hmod
      rw [min_factorization_eq_of_mod_eq hq_pr (Nat.le_succ A) hn hb
        (by rw [← Nat.mod_mod_of_dvd n hqM, ← Nat.mod_mod_of_dvd b hqM, hmod])]
  set E := (Finset.Icc 1 M).filter
    (fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧ (cappedAbundancy y A n : ℝ) < t₂)
  set P_ab := (Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₁).filter
    (fun ab ↦ t₁ ≤ f₀ ab.1 * f₁ ab.2 ∧ f₀ ab.1 * f₁ ab.2 < t₂)
  have hE_le_P : E.card ≤ P_ab.card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ ((n - 1) % M₀ + 1, (n - 1) % M₁ + 1))
      (fun n hn ↦ by
        simp only [E, P_ab, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_product] at hn ⊢
        have hmod0 : n ≡ (n - 1) % M₀ + 1 [MOD M₀] := by
          change n % M₀ = ((n - 1) % M₀ + 1) % M₀
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          simp [Nat.add_mod]
        have hmod1 : n ≡ (n - 1) % M₁ + 1 [MOD M₁] := by
          change n % M₁ = ((n - 1) % M₁ + 1) % M₁
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          simp [Nat.add_mod]
        rw [← hf₀_mod _ n (by omega) hn.1.1 hmod0, ← hf₁_mod _ n (by omega) hn.1.1 hmod1,
          ← hf_eq n hn.1.1]
        exact ⟨⟨⟨by omega, by have := Nat.mod_lt (n - 1) hM₀_pos; omega⟩,
          ⟨by omega, by have := Nat.mod_lt (n - 1) hM₁_pos; omega⟩⟩, hn.2⟩)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
        rw [hM_eq] at hn₁ hn₂
        have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd
        have hmod : n₁ - 1 ≡ n₂ - 1 [MOD M₀ * M₁] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨by change (n₁ - 1) % M₀ = (n₂ - 1) % M₀; omega,
             by change (n₁ - 1) % M₁ = (n₂ - 1) % M₁; omega⟩
        change (n₁ - 1) % (M₀ * M₁) = (n₂ - 1) % (M₀ * M₁) at hmod
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega)
  set Bad₀ := (Finset.Icc 1 M₀).filter (fun a ↦ ∃ p ∈ P₀, p ^ 2 ∣ a)
  set Good₀ := (Finset.Icc 1 M₀).filter (fun a ↦ ∀ p ∈ P₀, ¬ p ^ 2 ∣ a)
  have hBad_card : (Bad₀.card : ℝ) ≤ (M₀ : ℝ) * (1 / (B : ℝ)) := by
    have hsub : Bad₀ ⊆ P₀.biUnion (fun p ↦ (Finset.Icc 1 M₀).filter (p ^ 2 ∣ ·)) := fun a ha ↦ by
      simp only [Bad₀, Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
      obtain ⟨haI, p, hp, hdvd⟩ := ha; exact ⟨p, hp, haI, hdvd⟩
    calc (Bad₀.card : ℝ)
        ≤ ∑ p ∈ P₀, (((Finset.Icc 1 M₀).filter (p ^ 2 ∣ ·)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ p ∈ P₀, ((M₀ / p ^ 2 : ℕ) : ℝ) := Finset.sum_congr rfl fun p hp ↦ by
          rw [card_filter_Icc_dvd_local M₀ (p ^ 2) (pow_pos (hP₀_pr p hp).1.pos 2)]
      _ ≤ ∑ p ∈ P₀, (M₀ : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum fun p _ ↦
          (Nat.cast_div_le (m := M₀) (n := p ^ 2) (α := ℝ)).trans_eq (by push_cast; rfl)
      _ = (M₀ : ℝ) * ∑ p ∈ P₀, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (M₀ : ℝ) * ∑ d ∈ Finset.Ioc B Y, (1 : ℝ) / (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
            have hpm := Finset.mem_filter.mp hp
            exact Finset.mem_Ioc.mpr ⟨hpm.2, Nat.le_of_mem_primesLE hpm.1⟩)
            fun _ _ _ ↦ by positivity) (Nat.cast_nonneg M₀)
      _ ≤ (M₀ : ℝ) * (1 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le (by omega)) (Nat.cast_nonneg M₀)
  let Good_b := fun b : ℕ ↦ Good₀.filter fun a ↦ t₁ ≤ f₀ a * f₁ b ∧ f₀ a * f₁ b < t₂
  have hGood_card : ∀ b ∈ Finset.Icc 1 M₁,
      ((Good_b b).card : ℝ) ≤ (M₀ : ℝ) * (∏ p ∈ P₀, (1 - (p : ℝ)⁻¹)) := fun b _ ↦ by
    have hf₀_good : ∀ a ∈ Good₀,
        f₀ a = ∏ p ∈ P₀.filter (· ∣ a), ((p ^ 1).abundancyIndex : ℝ) := fun a ha ↦ by
      have ha_ndvd := (Finset.mem_filter.mp ha).2
      have ha_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_pos
      have hsplit : P₀ = (P₀.filter (· ∣ a)) ∪ (P₀.filter (¬ · ∣ a)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj_a : Disjoint (P₀.filter (· ∣ a)) (P₀.filter (¬ · ∣ a)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h1 : ∏ p ∈ P₀.filter (· ∣ a), ((p ^ min (a.factorization p) A).abundancyIndex : ℝ) =
          ∏ p ∈ P₀.filter (· ∣ a), ((p ^ 1).abundancyIndex : ℝ) :=
        Finset.prod_congr rfl fun p hp ↦ by
          have hpm := Finset.mem_filter.mp hp; have hp_pr := (hP₀_pr p hpm.1).1
          have hfac1 : 1 ≤ a.factorization p :=
            hp_pr.pow_dvd_iff_le_factorization ha_ne |>.mp (by simpa using hpm.2)
          have hfac2 : a.factorization p < 2 := by
            by_contra hge; push Not at hge
            exact ha_ndvd p hpm.1 (hp_pr.pow_dvd_iff_le_factorization ha_ne |>.mpr hge)
          rw [show a.factorization p = 1 by omega, min_eq_left hA]
      have h2 : ∏ p ∈ P₀.filter (¬ · ∣ a), ((p ^ min (a.factorization p) A).abundancyIndex : ℝ) =
          1 := Finset.prod_eq_one fun p hp ↦ by
        simp [Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hp).2,
          Nat.abundancyIndex_one]
      dsimp only [f₀]; conv_lhs => rw [hsplit]
      rw [Finset.prod_union hdisj_a, h1, h2, mul_one]
    by_cases hGb : (Good_b b).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hGb
      set S₀ := P₀.filter (· ∣ a₀)
      have ha₀G : a₀ ∈ Good₀ := (Finset.mem_filter.mp ha₀).1
      have ha₀I := (Finset.mem_filter.mp ha₀).2
      have huniq : ∀ a ∈ Good_b b, P₀.filter (· ∣ a) = S₀ := fun a ha ↦ by
        by_contra hne
        have haG : a ∈ Good₀ := (Finset.mem_filter.mp ha).1
        have haI := (Finset.mem_filter.mp ha).2
        have hgapS := hgap (P₀.filter (· ∣ a)) (Finset.filter_subset _ _) S₀
          (Finset.filter_subset _ _) hne
        rw [← hf₀_good a haG, ← hf₀_good a₀ ha₀G] at hgapS
        have hdiff : |f₀ a - f₀ a₀| * f₁ b = |f₀ a * f₁ b - f₀ a₀ * f₁ b| := by
          rw [← sub_mul, abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one (hf₁_ge b))]
        have hlt : |f₀ a * f₁ b - f₀ a₀ * f₁ b| < t₂ - t₁ := by
          rw [abs_lt]; constructor <;> linarith [haI.1, haI.2, ha₀I.1, ha₀I.2]
        linarith [hgapS.trans (le_mul_of_one_le_right (abs_nonneg _) (hf₁_ge b))]
      have hsub_S : Good_b b ⊆ (Finset.Icc 1 M₀).filter
          (fun a ↦ ∀ p ∈ P₀, if p ∈ S₀ then p ∣ a else ¬ p ∣ a) := fun a ha ↦ by
        have hS := huniq a ha
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
          fun p hp ↦ ?_⟩
        by_cases hpS : p ∈ S₀
        · simp only [hpS, ↓reduceIte]; rw [← hS] at hpS; exact (Finset.mem_filter.mp hpS).2
        · simp only [hpS, ↓reduceIte]; rw [← hS] at hpS
          exact fun hdvd ↦ hpS (Finset.mem_filter.mpr ⟨hp, hdvd⟩)
      have hle_real : ((Good_b b).card : ℝ) ≤
          ((∏ p ∈ P₀, (p - 1) : ℕ) : ℝ) * ((∏ p ∈ P₀, p ^ (K - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_S).trans
          (card_filter_Icc_pow_prod_le P₀ (fun p hp ↦ (hP₀_pr p hp).1) (by omega) S₀)
      have hM₀_real : (M₀ : ℝ) = ((∏ p ∈ P₀, p : ℕ) : ℝ) * ((∏ p ∈ P₀, p ^ (K - 1) : ℕ) : ℝ) := by
        exact_mod_cast show M₀ = (∏ p ∈ P₀, p) * ∏ p ∈ P₀, p ^ (K - 1) by
          dsimp only [M₀]; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ ↦ by
            conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
      have hprod_eq : ((∏ p ∈ P₀, (p - 1) : ℕ) : ℝ) =
          ((∏ p ∈ P₀, p : ℕ) : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹) := by
        push_cast; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP₀_pr p hp).1.ne_zero
        rw [Nat.cast_sub (hP₀_pr p hp).1.one_le, Nat.cast_one]; field_simp [hp0]
      calc ((Good_b b).card : ℝ)
          ≤ ((∏ p ∈ P₀, (p - 1) : ℕ) : ℝ) * ((∏ p ∈ P₀, p ^ (K - 1) : ℕ) : ℝ) := hle_real
        _ = (M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹) := by rw [hprod_eq, hM₀_real]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hGb
      simp only [hGb, Finset.card_empty, Nat.cast_zero]
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p hp ↦ ?_)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP₀_pr p hp).1.one_le
      linarith [inv_le_one_of_one_le₀ hp1]
  have hP_split : (P_ab.card : ℝ) ≤
      (Bad₀.card : ℝ) * (M₁ : ℝ) + (M₁ : ℝ) * ((M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹)) := by
    have hP_sub : P_ab ⊆ (Bad₀ ×ˢ Finset.Icc 1 M₁) ∪
        ((Finset.Icc 1 M₁).biUnion fun b ↦ (Good_b b).image (fun a ↦ (a, b))) := by
      rintro ⟨a, b⟩ hab
      simp only [P_ab, Good_b, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_image, Bad₀, Good₀] at hab ⊢
      by_cases hbad : ∃ p ∈ P₀, p ^ 2 ∣ a
      · exact Or.inl ⟨⟨hab.1.1, hbad⟩, hab.1.2⟩
      · push Not at hbad; exact Or.inr ⟨b, hab.1.2, a, ⟨⟨hab.1.1, hbad⟩, hab.2⟩, rfl⟩
    have h1 : (P_ab.card : ℝ) ≤ ((Bad₀ ×ˢ Finset.Icc 1 M₁).card : ℝ) +
        ∑ b ∈ Finset.Icc 1 M₁, (((Good_b b).image (fun a ↦ (a, b))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hP_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have h2 : ∑ b ∈ Finset.Icc 1 M₁, (((Good_b b).image (fun a ↦ (a, b))).card : ℝ) ≤
        (M₁ : ℝ) * ((M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹)) := by
      calc _ ≤ ∑ _b ∈ Finset.Icc 1 M₁, (M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹) :=
            Finset.sum_le_sum fun b hb ↦
              (Nat.cast_le.mpr Finset.card_image_le).trans (hGood_card b hb)
        _ = (M₁ : ℝ) * ((M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul] at h1; linarith
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (hM_eq ▸ Nat.mul_pos hM₀_pos hM₁_pos)
  calc ((Finset.Icc 1 M).filter (fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
          (cappedAbundancy y A n : ℝ) < t₂)).card / (M : ℝ)
      = (E.card : ℝ) / (M : ℝ) := rfl
    _ ≤ (P_ab.card : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hE_le_P) hM_pos_r.le
    _ ≤ ((M₀ : ℝ) * (1 / (B : ℝ)) * (M₁ : ℝ) +
          (M₁ : ℝ) * ((M₀ : ℝ) * ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹))) / ((M₀ : ℝ) * (M₁ : ℝ)) := by
        rw [show (M : ℝ) = (M₀ : ℝ) * (M₁ : ℝ) from by exact_mod_cast hM_eq]
        exact div_le_div_of_nonneg_right (by
          linarith [mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg M₁)]) (by positivity)
    _ = 1 / (B : ℝ) + ∏ p ∈ P₀, (1 - (p : ℝ)⁻¹) := by
        have hM0r : (M₀ : ℝ) ≠ 0 := by exact_mod_cast hM₀_pos.ne'
        have hM1r : (M₁ : ℝ) ≠ 0 := by exact_mod_cast hM₁_pos.ne'
        field_simp [hM0r, hM1r]
    _ < ε / 4 + ε / 4 := add_lt_add hB_eps hY_eps
    _ = ε / 2 := by ring

/-- Quantitative CRT cutoff parameters `(B, Y, η)` for concentration bounds at tolerance `ε > 0`. -/
theorem exists_crt_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ B Y : ℕ, ∃ η : ℝ, 2 ≤ B ∧ 0 < η ∧ 1 / (B : ℝ) < ε / 4 ∧
      (∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) < ε / 4) ∧
      (∀ S₁ ⊆ (Nat.primesLE Y).filter (B < ·),
        ∀ S₂ ⊆ (Nat.primesLE Y).filter (B < ·), S₁ ≠ S₂ →
        η ≤ |∏ p ∈ S₁, ((p ^ 1).abundancyIndex : ℝ) -
          ∏ p ∈ S₂, ((p ^ 1).abundancyIndex : ℝ)|) := by
  obtain ⟨B₀, hB₀⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
  set B := max 2 (B₀ + 1)
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hB_eps : 1 / (B : ℝ) < ε / 4 := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right 2 (B₀ + 1))) hB₀
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ∏ p ∈ (Nat.primesLE n).filter (B < ·), (1 - (p : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    have htend := tendsto_inv_atTop_zero.comp
      (Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop (Finset.Icc 0 B))
    refine htend.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have hset : (Nat.primesLE n).filter (· ∉ Finset.Icc 0 B) =
        (Nat.primesLE n).filter (B < ·) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and, not_le]
    rw [hset, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ inv_inv _
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith)
  set Y := max B Y₀
  have hY_eps : ∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) < ε / 4 := by
    have hd := hY₀ Y (le_max_right B Y₀)
    have hnn : 0 ≤ ∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) :=
      Finset.prod_nonneg fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le
        linarith [inv_le_one_of_one_le₀ hp1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  have hP₀_pr : ∀ p ∈ (Nat.primesLE Y).filter (B < ·), p.Prime ∧ 3 ≤ p := fun p hp ↦ by
    have hpm := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hpm.1, by omega⟩
  obtain ⟨η, hη, hgap⟩ := exists_gap_oddPrime_prod ((Nat.primesLE Y).filter (B < ·)) hP₀_pr
  exact ⟨B, Y, η, hB2, hη, hB_eps, hY_eps, hgap⟩

private lemma truncAbundantDensity_sub_lt {B Y y A : ℕ} (hB : 2 ≤ B)
    (hYy : Y ≤ y) (hA : 1 ≤ A) {ε η : ℝ}
    (hB_eps : 1 / (B : ℝ) < ε / 4)
    (hY_eps : ∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) < ε / 4)
    (hgap : ∀ S₁ ⊆ (Nat.primesLE Y).filter (B < ·),
      ∀ S₂ ⊆ (Nat.primesLE Y).filter (B < ·), S₁ ≠ S₂ →
      η ≤ |∏ p ∈ S₁, ((p ^ 1).abundancyIndex : ℝ) -
        ∏ p ∈ S₂, ((p ^ 1).abundancyIndex : ℝ)|) :
    ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ - t₁ ≤ η →
      truncAbundantDensity y A t₁ - truncAbundantDensity y A t₂ < ε / 2 := by
  intro t₁ t₂ ht12 hwidth
  have hb := crt_split_concentration_aux hB hYy hA hB_eps hY_eps hgap t₁ t₂ ht12 hwidth
  set M := ∏ p ∈ Nat.primesLE y, p ^ (A + 1)
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast prod_primesLE_pow_pos y (A + 1)
  have hcard : ((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ)).card ≤
      ((Finset.Icc 1 M).filter fun n ↦ t₂ ≤ (cappedAbundancy y A n : ℝ)).card +
        ((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
          (cappedAbundancy y A n : ℝ) < t₂).card := by
    refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases ht2 : t₂ ≤ (cappedAbundancy y A n : ℝ)
    · exact Or.inl ⟨hn.1, ht2⟩
    · exact Or.inr ⟨hn.1, hn.2, lt_of_not_ge ht2⟩
  rw [truncAbundantDensity_def, truncAbundantDensity_def, ← sub_div]
  have hsub : (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ)).card : ℝ) -
      (((Finset.Icc 1 M).filter fun n ↦ t₂ ≤ (cappedAbundancy y A n : ℝ)).card : ℝ) ≤
      (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
        (cappedAbundancy y A n : ℝ) < t₂).card : ℝ) := by
    have hcard' : ((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ)).card ≤
        ((Finset.Icc 1 M).filter fun n ↦ t₂ ≤ (cappedAbundancy y A n : ℝ)).card +
          ((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
            (cappedAbundancy y A n : ℝ) < t₂).card := hcard
    have hcr : (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ)).card : ℝ) ≤
        (((Finset.Icc 1 M).filter fun n ↦ t₂ ≤ (cappedAbundancy y A n : ℝ)).card : ℝ) +
          (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y A n : ℝ) ∧
            (cappedAbundancy y A n : ℝ) < t₂).card : ℝ) := by exact_mod_cast hcard'
    linarith
  exact (div_le_div_of_nonneg_right hsub hM0.le).trans_lt hb

/-- Uniform CRT small-interval concentration bound for `truncKFreeAbundantDensity` (`k ≥ 2`). -/
theorem truncKFreeAbundantDensity_sub_lt {k B Y y : ℕ} (hk : 2 ≤ k) (hB : 2 ≤ B)
    (hYy : Y ≤ y) {ε η : ℝ} (hB_eps : 1 / (B : ℝ) < ε / 4)
    (hY_eps : ∏ p ∈ (Nat.primesLE Y).filter (B < ·), (1 - (p : ℝ)⁻¹) < ε / 4)
    (hgap : ∀ S₁ ⊆ (Nat.primesLE Y).filter (B < ·),
      ∀ S₂ ⊆ (Nat.primesLE Y).filter (B < ·), S₁ ≠ S₂ →
      η ≤ |∏ p ∈ S₁, ((p ^ 1).abundancyIndex : ℝ) -
        ∏ p ∈ S₂, ((p ^ 1).abundancyIndex : ℝ)|) :
    ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ - t₁ ≤ η →
      truncKFreeAbundantDensity k y t₁ - truncKFreeAbundantDensity k y t₂ < ε / 2 := by
  intro t₁ t₂ ht12 hwidth
  have hA : 1 ≤ k - 1 := by omega
  have hb := crt_split_concentration_aux hB hYy hA hB_eps hY_eps hgap t₁ t₂ ht12 hwidth
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [hk_eq] at hb
  set M := ∏ p ∈ Nat.primesLE y, p ^ k
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast prod_primesLE_pow_pos y k
  have hcard : ((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card ≤
      ((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t₂ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card +
        ((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ) ∧
          (cappedAbundancy y (k - 1) n : ℝ) < t₂).card := by
    refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases ht2 : t₂ ≤ (cappedAbundancy y (k - 1) n : ℝ)
    · exact Or.inl ⟨hn.1, hn.2.1, ht2⟩
    · exact Or.inr ⟨hn.1, hn.2.2, lt_of_not_ge ht2⟩
  rw [truncKFreeAbundantDensity_def, truncKFreeAbundantDensity_def, ← sub_div]
  have hsub : (((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card : ℝ) -
      (((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t₂ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card : ℝ) ≤
      (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ) ∧
        (cappedAbundancy y (k - 1) n : ℝ) < t₂).card : ℝ) := by
    have hcr : (((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
        t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card : ℝ) ≤
        (((Finset.Icc 1 M).filter fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
          t₂ ≤ (cappedAbundancy y (k - 1) n : ℝ)).card : ℝ) +
        (((Finset.Icc 1 M).filter fun n ↦ t₁ ≤ (cappedAbundancy y (k - 1) n : ℝ) ∧
          (cappedAbundancy y (k - 1) n : ℝ) < t₂).card : ℝ) := by exact_mod_cast hcard
    linarith
  exact (div_le_div_of_nonneg_right hsub hM0.le).trans_lt hb

/-- Continuity of Davenport's abundancy distribution function `abundantDistribution`. -/
theorem continuous_abundantDistribution : Continuous abundantDistribution := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨B, Y, η, hB, hη, hB_eps, hY_eps, hgap⟩ := exists_crt_cutoff hε
  refine ⟨η, hη, fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have hdiff : ∀ {a b : ℝ}, a < b → b - a < η →
      abundantDistribution a - abundantDistribution b < ε := fun {a b} hab hba ↦ by
    obtain ⟨y₀, hy₀⟩ := exists_lt_of_lt_ciSup
      (show abundantDistribution a - ε / 2 < abundantDistribution a by linarith)
    obtain ⟨A₀, hA₀⟩ := exists_lt_of_lt_ciSup hy₀
    set y := max y₀ Y
    set A := max A₀ 1
    have hDa : abundantDistribution a ≤ truncAbundantDensity y A a + ε / 2 := by
      have h1 : truncAbundantDensity y₀ A₀ a ≤ truncAbundantDensity y A a :=
        (truncAbundantDensity_mono_left (le_max_left y₀ Y) A₀ a).trans
          (truncAbundantDensity_mono_right y (le_max_left A₀ 1) a)
      linarith
    have hDb : truncAbundantDensity y A b ≤ abundantDistribution b :=
      (le_ciSup (bddAbove_truncAbundant_A y b) A).trans (le_ciSup (bddAbove_truncAbundant_y b) y)
    have hsub := truncAbundantDensity_sub_lt hB (le_max_right y₀ Y) (le_max_right A₀ 1)
      hB_eps hY_eps hgap a b hab hba.le
    linarith
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · rw [abs_of_nonpos (sub_nonpos.mpr (abundantDistribution_antitone hlt.le)), neg_sub]
    exact hdiff hlt (by rw [abs_of_pos (sub_pos.mpr hlt)] at ht'; exact ht')
  · simpa using hε
  · rw [abs_of_nonneg (sub_nonneg.mpr (abundantDistribution_antitone hgt.le))]
    exact hdiff hgt (by rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at ht'; exact ht')

/-- For `k = 0`, `kFreeAbundantDistribution 0 t = 0`. -/
@[simp] theorem kFreeAbundantDistribution_zero (t : ℝ) :
    kFreeAbundantDistribution 0 t = 0 := by
  have hlim : Filter.Tendsto (fun y : ℕ ↦ truncKFreeAbundantDensity 0 y t)
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with y hy
    have h2 : 2 ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
    have hempty : (Finset.Icc 1 (∏ p ∈ Nat.primesLE y, p ^ 0)).filter
        (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ 0 ∣ n) ∧
          t ≤ (cappedAbundancy y (0 - 1) n : ℝ)) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hforall; exact absurd (by simp : 2 ^ 0 ∣ n) (hforall 2 h2)
    rw [truncKFreeAbundantDensity_def, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  exact hlim.limsup_eq

/-- For `k = 1`, `kFreeAbundantDistribution 1 t = 0`. -/
@[simp] theorem kFreeAbundantDistribution_one (t : ℝ) :
    kFreeAbundantDistribution 1 t = 0 := by
  have hprod_lim : Filter.Tendsto (fun y : ℕ ↦ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    have htend := tendsto_inv_atTop_zero.comp
      (Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop ∅)
    refine htend.congr' (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    have hset : (Nat.primesLE y).filter (· ∉ (∅ : Finset ℕ)) = Nat.primesLE y := by
      ext p; simp
    rw [hset, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ inv_inv _
  have hbound : ∀ y : ℕ,
      truncKFreeAbundantDensity 1 y t ≤ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by
    intro y
    set M := ∏ p ∈ Nat.primesLE y, p ^ 1
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast prod_primesLE_pow_pos y 1
    have hsub : (Finset.Icc 1 M).filter (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ 1 ∣ n) ∧
          t ≤ (cappedAbundancy y (1 - 1) n : ℝ)) ⊆
        (Finset.Icc 1 M).filter (fun a ↦ ∀ p ∈ Nat.primesLE y,
          if p ∈ (∅ : Finset ℕ) then p ∣ a else ¬ p ∣ a) := fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.notMem_empty, ↓reduceIte] at hn ⊢
      exact ⟨hn.1, fun p hp ↦ by simpa using hn.2.1 p hp⟩
    have hcard := (Finset.card_le_card hsub).trans
      (card_filter_Icc_pow_prod_le (Nat.primesLE y)
        (fun p hp ↦ Nat.prime_of_mem_primesLE hp) le_rfl ∅)
    have hcard_r : (((Finset.Icc 1 M).filter (fun n ↦ (∀ p ∈ Nat.primesLE y, ¬ p ^ 1 ∣ n) ∧
        t ≤ (cappedAbundancy y (1 - 1) n : ℝ))).card : ℝ) ≤
        ((∏ p ∈ Nat.primesLE y, (p - 1) : ℕ) : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hcard
    have hprod_eq : ((∏ p ∈ Nat.primesLE y, (p - 1) : ℕ) : ℝ) =
        (M : ℝ) * ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by
      have hM1 : (M : ℝ) = ((∏ p ∈ Nat.primesLE y, p : ℕ) : ℝ) := by
        exact_mod_cast (Finset.prod_congr rfl fun p _ ↦ pow_one p : M = ∏ p ∈ Nat.primesLE y, p)
      rw [hM1]; push_cast; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]; field_simp [hp0]
    rw [truncKFreeAbundantDensity_def]
    calc _ ≤ ((∏ p ∈ Nat.primesLE y, (p - 1) : ℕ) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcard_r hM0.le
      _ = ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by rw [hprod_eq]; field_simp [hM0.ne']
  have hlim : Filter.Tendsto (fun y : ℕ ↦ truncKFreeAbundantDensity 1 y t)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_lim
      (fun y ↦ truncKFreeAbundantDensity_nonneg 1 y t) hbound
  exact hlim.limsup_eq

end PaperLib.NumberTheory.HyperbolaSatakeProth
