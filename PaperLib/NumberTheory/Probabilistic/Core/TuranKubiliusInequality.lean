module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Additive Arithmetic Functions, Turán–Kubilius Inequality, and Hardy–Ramanujan Normal Order

This module develops a unified framework for additive and strongly additive arithmetic functions,
Mertens–Chebyshev prime and prime-power reciprocal bounds, the unconditional Turán–Kubilius
second-moment inequality over `ℂ`, and the Hardy–Ramanujan normal order theorems for `ω(n)` and
`Ω(n)`, all proved under standard Lean axioms.

## Main declarations

- Additive and strongly additive arithmetic functions:
  `NumberTheory.TuranKubilius.IsAdditiveArithFn`,
  `NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn`, prime-factor decompositions, closure
  laws, bridge to `ArithmeticFunction.IsAdditive`, and separation witnesses (`ω`, `Ω`, `n ↦ n`).
- Chebyshev and Mertens estimates: `abs_sum_primesLE_log_div_sub_log_le`,
  `NumberTheory.TuranKubilius.chebyshev_sum_log_div_prime_asymptotic`,
  `NumberTheory.TuranKubilius.mertens_sum_inv_primes_asymptotic`, higher prime-power and large
  prime-power reciprocal bounds.
- Turán–Kubilius second-moment inequality:
  `NumberTheory.TuranKubilius.primePowersLE`, `NumberTheory.TuranKubilius.primePowerDensity`,
  `NumberTheory.TuranKubilius.primePowerMean`, `NumberTheory.TuranKubilius.primePowerVarianceSq`,
  `NumberTheory.TuranKubilius.exactPrimePowDvd`,
  `NumberTheory.TuranKubilius.turanKubilius_variance_inequality`.
- Normal order theorems:
  `NumberTheory.TuranKubilius.hardyRamanujan_omega_normalOrder`,
  `NumberTheory.TuranKubilius.hardyRamanujan_bigOmega_normalOrder`.
-/

public section

open Filter Finset
open scoped Asymptotics Topology ArithmeticFunction.omega ArithmeticFunction.Omega

namespace NumberTheory.TuranKubilius

/-! ### Additive and strongly additive arithmetic functions -/

section AdditiveFunctions

/-- A function `f : ℕ → M` valued in an additive monoid `M` is additive if `f 1 = 0` and
`f (m * n) = f m + f n` for all nonzero coprime natural numbers `m, n`. -/
@[expose]
def IsAdditiveArithFn {M : Type*} [AddMonoid M] (f : ℕ → M) : Prop :=
  f 1 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n
/-- Definitional unfolding of `NumberTheory.TuranKubilius.IsAdditiveArithFn`. -/
theorem isAdditiveArithFn_def {M : Type*} [AddMonoid M] (f : ℕ → M) :
    IsAdditiveArithFn f =
      (f 1 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n) := rfl
/-- Characterization of `NumberTheory.TuranKubilius.IsAdditiveArithFn`. -/
theorem isAdditiveArithFn_iff {M : Type*} [AddMonoid M] {f : ℕ → M} :
    IsAdditiveArithFn f ↔
      f 1 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n := Iff.rfl
/-- An additive arithmetic function vanishes at `1`. -/
theorem IsAdditiveArithFn.map_one {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) : f 1 = 0 := hf.1
/-- An additive arithmetic function sends products of nonzero coprime integers to sums. -/
theorem IsAdditiveArithFn.map_mul_of_coprime {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    f (m * n) = f m + f n := hf.2 hm hn hcop

/-- A function `f : ℕ → M` valued in an additive monoid `M` is strongly additive if it is
additive and satisfies `f (p ^ k) = f p` for every prime `p` and every `k ≥ 1`. -/
@[expose]
def IsStronglyAdditiveArithFn {M : Type*} [AddMonoid M] (f : ℕ → M) : Prop :=
  IsAdditiveArithFn f ∧ ∀ ⦃p k : ℕ⦄, p.Prime → 1 ≤ k → f (p ^ k) = f p
/-- Definitional unfolding of `NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn`. -/
theorem isStronglyAdditiveArithFn_def {M : Type*} [AddMonoid M] (f : ℕ → M) :
    IsStronglyAdditiveArithFn f =
      (IsAdditiveArithFn f ∧ ∀ ⦃p k : ℕ⦄, p.Prime → 1 ≤ k → f (p ^ k) = f p) := rfl
/-- Characterization of `NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn`. -/
theorem isStronglyAdditiveArithFn_iff {M : Type*} [AddMonoid M] {f : ℕ → M} :
    IsStronglyAdditiveArithFn f ↔
      IsAdditiveArithFn f ∧ ∀ ⦃p k : ℕ⦄, p.Prime → 1 ≤ k → f (p ^ k) = f p := Iff.rfl
/-- Every strongly additive arithmetic function is additive. -/
theorem IsStronglyAdditiveArithFn.isAdditiveArithFn {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) : IsAdditiveArithFn f := hf.1
/-- A strongly additive arithmetic function vanishes at `1`. -/
theorem IsStronglyAdditiveArithFn.map_one {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) : f 1 = 0 := hf.1.1
/-- A strongly additive arithmetic function sends products of nonzero coprime integers to sums. -/
theorem IsStronglyAdditiveArithFn.map_mul_of_coprime {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) : f (m * n) = f m + f n := hf.1.2 hm hn hcop
/-- A strongly additive arithmetic function satisfies `f (p ^ k) = f p` for `p.Prime`, `1 ≤ k`. -/
theorem IsStronglyAdditiveArithFn.map_prime_pow {M : Type*} [AddMonoid M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    f (p ^ k) = f p := hf.2 hp hk

/-- Bridge between `IsAdditiveArithFn` on `f : ArithmeticFunction M` and
`ArithmeticFunction.IsAdditive`. -/
theorem isAdditiveArithFn_coe_iff {M : Type*} [AddMonoid M] (f : ArithmeticFunction M) :
    IsAdditiveArithFn (f : ℕ → M) ↔ f.IsAdditive := by
  rw [isAdditiveArithFn_iff, ArithmeticFunction.isAdditive_iff]
/-- Every `ArithmeticFunction` satisfying `ArithmeticFunction.IsAdditive` satisfies
`IsAdditiveArithFn`. -/
theorem isAdditiveArithFn_of_arithmeticFunction {M : Type*} [AddMonoid M]
    {f : ArithmeticFunction M} (hf : f.IsAdditive) : IsAdditiveArithFn (f : ℕ → M) :=
  (isAdditiveArithFn_coe_iff f).mpr hf
/-- Any `IsAdditiveArithFn` yields an `ArithmeticFunction` satisfying
`ArithmeticFunction.IsAdditive` upon setting the value at `0` to `0`. -/
theorem IsAdditiveArithFn.toArithmeticFunction_isAdditive {M : Type*} [AddMonoid M]
    {f : ℕ → M} (hf : IsAdditiveArithFn f) :
    ArithmeticFunction.IsAdditive
      (⟨fun n ↦ if n = 0 then 0 else f n, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)⟩ :
        ArithmeticFunction M) :=
  ArithmeticFunction.isAdditive_iff.mpr ⟨by simp [hf.map_one], fun {m n} hm hn hcop ↦ by
    simp [hm, hn, mul_ne_zero hm hn, hf.map_mul_of_coprime hm hn hcop]⟩

open scoped Function in
/-- An additive arithmetic function sends a finite product of pairwise coprime nonzero natural
numbers to the sum of its values. -/
theorem IsAdditiveArithFn.map_prod {ι M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) (g : ι → ℕ) (s : Finset ι) (hne : ∀ i ∈ s, g i ≠ 0)
    (hcop : (s : Set ι).Pairwise (Nat.Coprime on g)) :
    f (∏ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_one]
  | insert a s has ih =>
    rw [coe_insert, Set.pairwise_insert_of_symm] at hcop
    have ha0 : g a ≠ 0 := hne a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hne i (mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    have hcop_prod : (g a).Coprime (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop.2 i hi (ne_of_mem_of_not_mem hi has).symm
    rw [prod_insert has, sum_insert has, hf.map_mul_of_coprime ha0 hprod0 hcop_prod,
      ih hs0 hcop.1]

/-- Prime-power decomposition of an additive arithmetic function for nonzero `n`. -/
theorem IsAdditiveArithFn.sum_primeFactors {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  refine hf.map_prod (fun p ↦ p ^ n.factorization p) n.primeFactors
    (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- Prime-factor decomposition of a strongly additive arithmetic function for nonzero `n`. -/
theorem IsStronglyAdditiveArithFn.sum_primeFactors {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f p := by
  rw [hf.isAdditiveArithFn.sum_primeFactors hn]
  refine sum_congr rfl fun p hp ↦ hf.map_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- The zero function is additive. -/
theorem isAdditiveArithFn_zero {M : Type*} [AddMonoid M] :
    IsAdditiveArithFn (fun _ : ℕ ↦ (0 : M)) := ⟨rfl, fun _ _ _ _ _ ↦ (add_zero 0).symm⟩
/-- The zero function is strongly additive. -/
theorem isStronglyAdditiveArithFn_zero {M : Type*} [AddMonoid M] :
    IsStronglyAdditiveArithFn (fun _ : ℕ ↦ (0 : M)) := ⟨isAdditiveArithFn_zero, fun _ _ _ _ ↦ rfl⟩
/-- The sum of two additive arithmetic functions is additive. -/
theorem IsAdditiveArithFn.add {M : Type*} [AddCommMonoid M] {f g : ℕ → M}
    (hf : IsAdditiveArithFn f) (hg : IsAdditiveArithFn g) :
    IsAdditiveArithFn (fun n ↦ f n + g n) := by
  refine ⟨by simp [hf.map_one, hg.map_one], fun m n hm hn hcop ↦ ?_⟩
  simp only [hf.map_mul_of_coprime hm hn hcop, hg.map_mul_of_coprime hm hn hcop]; abel
/-- The sum of two strongly additive arithmetic functions is strongly additive. -/
theorem IsStronglyAdditiveArithFn.add {M : Type*} [AddCommMonoid M] {f g : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) (hg : IsStronglyAdditiveArithFn g) :
    IsStronglyAdditiveArithFn (fun n ↦ f n + g n) :=
  ⟨hf.isAdditiveArithFn.add hg.isAdditiveArithFn, fun p k hp hk ↦ by
    simp [hf.map_prime_pow hp hk, hg.map_prime_pow hp hk]⟩
/-- Scalar multiplication preserves additivity. -/
theorem IsAdditiveArithFn.smul {α M : Type*} [AddMonoid M] [DistribSMul α M] (c : α)
    {f : ℕ → M} (hf : IsAdditiveArithFn f) : IsAdditiveArithFn (fun n ↦ c • f n) :=
  ⟨by simp [hf.map_one], fun m n hm hn hcop ↦ by
    simp [hf.map_mul_of_coprime hm hn hcop, smul_add]⟩
/-- Scalar multiplication preserves strong additivity. -/
theorem IsStronglyAdditiveArithFn.smul {α M : Type*} [AddMonoid M] [DistribSMul α M] (c : α)
    {f : ℕ → M} (hf : IsStronglyAdditiveArithFn f) :
    IsStronglyAdditiveArithFn (fun n ↦ c • f n) :=
  ⟨hf.isAdditiveArithFn.smul c, fun p k hp hk ↦ by simp [hf.map_prime_pow hp hk]⟩
/-- Post-composition with an additive monoid homomorphism preserves additivity. -/
theorem IsAdditiveArithFn.comp_addMonoidHom {M N : Type*} [AddMonoid M] [AddMonoid N]
    (φ : M →+ N) {f : ℕ → M} (hf : IsAdditiveArithFn f) :
    IsAdditiveArithFn (fun n ↦ φ (f n)) :=
  ⟨by simp [hf.map_one], fun m n hm hn hcop ↦ by simp [hf.map_mul_of_coprime hm hn hcop]⟩
/-- Post-composition with an additive monoid homomorphism preserves strong additivity. -/
theorem IsStronglyAdditiveArithFn.comp_addMonoidHom {M N : Type*} [AddMonoid M] [AddMonoid N]
    (φ : M →+ N) {f : ℕ → M} (hf : IsStronglyAdditiveArithFn f) :
    IsStronglyAdditiveArithFn (fun n ↦ φ (f n)) :=
  ⟨hf.isAdditiveArithFn.comp_addMonoidHom φ, fun p k hp hk ↦ by
    simp [hf.map_prime_pow hp hk]⟩

/-- The distinct prime-factor counting function `ω` is strongly additive on `ℕ`. -/
theorem isStronglyAdditiveArithFn_cardDistinctFactors :
    IsStronglyAdditiveArithFn (fun n ↦ ω n) := by
  refine ⟨isAdditiveArithFn_of_arithmeticFunction
    ArithmeticFunction.isAdditive_cardDistinctFactors, fun p k hp hk ↦ ?_⟩
  dsimp only; rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega),
    ArithmeticFunction.cardDistinctFactors_apply_prime hp]
/-- The complex-valued distinct prime-factor counting function `n ↦ (ω n : ℂ)` is strongly
additive. -/
theorem isStronglyAdditiveArithFn_cardDistinctFactors_complex :
    IsStronglyAdditiveArithFn (fun n ↦ (ω n : ℂ)) :=
  isStronglyAdditiveArithFn_cardDistinctFactors.comp_addMonoidHom (Nat.castAddMonoidHom ℂ)
/-- The prime-factor counting function with multiplicity `Ω` is additive on `ℕ`. -/
theorem isAdditiveArithFn_cardFactors : IsAdditiveArithFn (fun n ↦ Ω n) :=
  isAdditiveArithFn_of_arithmeticFunction
    ArithmeticFunction.isCompletelyAdditive_cardFactors.isAdditive
/-- The complex-valued prime-factor counting function `n ↦ (Ω n : ℂ)` is additive. -/
theorem isAdditiveArithFn_cardFactors_complex :
    IsAdditiveArithFn (fun n ↦ (Ω n : ℂ)) :=
  isAdditiveArithFn_cardFactors.comp_addMonoidHom (Nat.castAddMonoidHom ℂ)
/-- `Ω` is not strongly additive because `Ω 4 = 2 ≠ 1 = Ω 2`. -/
theorem not_isStronglyAdditiveArithFn_cardFactors :
    ¬ IsStronglyAdditiveArithFn (fun n ↦ Ω n) := fun h ↦ by
  have h4 := h.map_prime_pow Nat.prime_two (by decide : 1 ≤ 2)
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h4; omega
/-- The complex-valued function `n ↦ (Ω n : ℂ)` is not strongly additive. -/
theorem not_isStronglyAdditiveArithFn_cardFactors_complex :
    ¬ IsStronglyAdditiveArithFn (fun n ↦ (Ω n : ℂ)) := fun h ↦ by
  have h4 := h.map_prime_pow Nat.prime_two (by decide : 1 ≤ 2)
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h4; norm_num at h4
/-- Separation witness: `n ↦ (n : ℂ)` is not an additive arithmetic function. -/
theorem not_isAdditiveArithFn_natCast_complex :
    ¬ IsAdditiveArithFn (fun n : ℕ ↦ (n : ℂ)) := fun h ↦ by
  have h1 : ((1 : ℕ) : ℂ) = 0 := h.map_one; norm_num at h1

end AdditiveFunctions

/-! ### Chebyshev, Mertens, and prime-power reciprocal estimates -/

section MertensEstimates

/-- The finite set of prime powers `q = p ^ k` (`p` prime, `k ≥ 1`) satisfying `q ≤ x`. -/
@[expose]
noncomputable def primePowersLE (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow
/-- Definitional unfolding of `NumberTheory.TuranKubilius.primePowersLE`. -/
theorem primePowersLE_def (x : ℝ) :
    primePowersLE x = (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow := rfl
/-- Membership characterization for `NumberTheory.TuranKubilius.primePowersLE`. -/
@[simp, grind =]
theorem mem_primePowersLE {x : ℝ} {q : ℕ} :
    q ∈ primePowersLE x ↔ q ≤ ⌊x⌋₊ ∧ IsPrimePow q := by
  simp only [primePowersLE_def, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨_, hq⟩, hpp⟩ ↦ ⟨hq, hpp⟩, fun ⟨hq, hpp⟩ ↦ ⟨⟨hpp.one_lt.le, hq⟩, hpp⟩⟩
/-- Monotonicity of `primePowersLE` in the cutoff `x`. -/
theorem primePowersLE_mono {x y : ℝ} (hxy : x ≤ y) : primePowersLE x ⊆ primePowersLE y :=
  fun _ hq ↦ mem_primePowersLE.mpr
    ⟨(mem_primePowersLE.mp hq).1.trans (Nat.floor_mono hxy), (mem_primePowersLE.mp hq).2⟩
/-- Quantitative Chebyshev–Mertens first estimate for `x ≥ 2`. -/
theorem abs_sum_primesLE_log_div_sub_log_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7 :=
  EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx
/-- Asymptotic form of Mertens' first estimate:
`∑_{p ≤ x} (log p) / p - log x = O(1)` as `x → ∞`. -/
theorem chebyshev_sum_log_div_prime_asymptotic :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨7, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using abs_sum_primesLE_log_div_sub_log_le hx
/-- Quantitative Mertens second estimate with the Meissel–Mertens constant for `x ≥ 2`. -/
theorem abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
      EulerProduct.meisselMertensConstant| ≤ 15 / Real.log x := by
  simpa only [EulerProduct.mertensSecondSum_eq] using
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
/-- Asymptotic form of Mertens' second estimate:
`∑_{p ≤ x} 1 / p - log (log x) = O(1)` as `x → ∞`. -/
theorem mertens_sum_inv_primes_asymptotic :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  have hlim : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      atTop (𝓝 EulerProduct.meisselMertensConstant) := by
    simpa only [EulerProduct.mertensSecondSum_eq] using
      EulerProduct.tendsto_mertensSecondSum_sub_log_log
  exact hlim.isBigO_one ℝ

private lemma sum_Icc_two_inv_mul_pred_le_one (M : ℕ) :
    ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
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

private lemma sum_primesLE_inv_mul_pred_le_one (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,
    (Nat.mem_primesLE.mp hp).1⟩) fun m hm _ ↦ by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))).trans
    (sum_Icc_two_inv_mul_pred_le_one M)

private lemma sum_Icc_two_geom_inv_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]; simp_rw [← one_div_pow, pow_add, ← mul_sum]
  rw [geom_sum_eq (by rw [one_div, inv_ne_one]; exact hp1.ne'),
    show ((1 / (p : ℝ)) ^ (Order.succ K - 2) - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ (Order.succ K - 2)) / (1 - 1 / (p : ℝ)) by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self 1 (by positivity))
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1.le))) (sq_nonneg _)).trans_eq ?_
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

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

/-- Higher prime-power reciprocal bound: for every `x : ℝ`,
`∑_{q ∈ primePowersLE x, ¬ q.Prime} 1 / q ≤ 1`. -/
theorem sum_higher_primePowers_inv_le (x : ℝ) :
    ∑ q ∈ (primePowersLE x).filter (fun q ↦ ¬ q.Prime), (1 : ℝ) / (q : ℝ) ≤ 1 := by
  rw [sum_filter, sum_primePowersLE_eq_sigma]
  refine (sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊)
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
  rw [← add_sum_Ioc_eq_sum_Icc hlog1, pow_one, ite_eq_right_iff.mpr (fun h ↦ absurd hpr h),
    zero_add, show Ioc 1 (Nat.log p ⌊x⌋₊) = Icc 2 (Nat.log p ⌊x⌋₊) by
      ext k; simp only [mem_Ioc, mem_Icc]; omega]
  calc ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊),
          (if ¬ (p ^ k).Prime then (1 : ℝ) / ((p ^ k : ℕ) : ℝ) else 0)
      ≤ ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k :=
        sum_le_sum fun k _ ↦ by
          by_cases h : (p ^ k).Prime
          · simp only [h, not_true_eq_false, ite_false]; positivity
          · simp only [h, not_false_eq_true, ite_true]; push_cast; rfl
    _ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := sum_Icc_two_geom_inv_pow_le hpr _

private lemma sum_primes_gt_sqrt_inv_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
      (1 : ℝ) / (p : ℝ) ≤ 25 := by
  by_cases hx4 : x < 4
  · have hfl : ⌊x⌋₊ ≤ 3 :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx4))
    have hsub : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) ⊆
        ({2, 3} : Finset ℕ) := fun p hp ↦ by
      have hpm := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      have := hpm.2.two_le; have := hpm.1.trans hfl; simp only [mem_insert, mem_singleton]; omega
    exact ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (sum_pair (by decide : (2 : ℕ) ≠ 3))).trans (by norm_num)
  · have hx4' : 4 ≤ x := le_of_not_gt hx4
    have hsqrt2 : 2 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_le : Real.sqrt x ≤ x :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self (by linarith))
    have hlogx : 1.38 < Real.log x := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_le_log (by norm_num) hx4', Real.log_two_gt_d9]
    have hlog_sq_pos : 0 < Real.log (Real.sqrt x) := by rw [Real.log_sqrt (by linarith)]; linarith
    have hflt_sub : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) ⊆
        Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊ := fun p hp ↦
      mem_sdiff.mpr ⟨(mem_filter.mp hp).1, fun hps ↦ by
        linarith [(mem_filter.mp hp).2, (Nat.cast_le.mpr (Nat.mem_primesLE.mp hps).1).trans
          (Nat.floor_le (by positivity))]⟩
    have h1 : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ≤ (1 / Real.log (Real.sqrt x)) *
          ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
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
        ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hsqrt_le), (Nat.mem_primesLE.mp hp).2⟩,
        Real.log_sqrt (by linarith)] at *; linarith
    have h2 : (1 / Real.log (Real.sqrt x)) * (Real.log x / 2 + 14) = 1 + 28 / Real.log x := by
      rw [Real.log_sqrt (by linarith)]
      have hl : Real.log x ≠ 0 := by linarith
      field_simp; ring
    have h28 : 28 / Real.log x ≤ 24 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [h1.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))]

/-- Large prime-power reciprocal bound: for `1 ≤ x`,
`∑_{q ∈ primePowersLE x, √x < q} 1 / q ≤ 35`. -/
theorem sum_large_primePowers_inv_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ (primePowersLE x).filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ)),
      (1 : ℝ) / (q : ℝ) ≤ 35 := by
  let L := (primePowersLE x).filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ))
  have hL1 : L.filter Nat.Prime ⊆ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) :=
    fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqL, hp⟩; rcases mem_filter.mp hqL with ⟨hqx, hgt⟩
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_primePowersLE.mp hqx).1, hp⟩, hgt⟩
  have hL2 : L.filter (fun q ↦ ¬ q.Prime) ⊆ (primePowersLE x).filter (fun q ↦ ¬ q.Prime) :=
    fun q hq ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  have hb1 := (sum_le_sum_of_subset_of_nonneg hL1 fun _ _ _ ↦ by positivity).trans
    (sum_primes_gt_sqrt_inv_le hx)
  have hb2 := (sum_le_sum_of_subset_of_nonneg hL2 fun _ _ _ ↦ by positivity).trans
    (sum_higher_primePowers_inv_le x)
  change ∑ q ∈ L, (1 : ℝ) / (q : ℝ) ≤ 35
  rw [← filter_union_filter_not_eq Nat.Prime L,
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]; linarith

end MertensEstimates

/-! ### Turán–Kubilius second-moment inequality -/

section TuranKubiliusInequality

/-- The exact prime-power divisibility density `δ(q) = 1 / q - 1 / (q.minFac * q)`, equal to
`p⁻ᵏ (1 - p⁻¹)` when `q = p ^ k`. -/
@[expose]
noncomputable def primePowerDensity (q : ℕ) : ℝ :=
  (1 : ℝ) / (q : ℝ) - (1 : ℝ) / ((q.minFac * q : ℕ) : ℝ)
/-- Definitional unfolding of `NumberTheory.TuranKubilius.primePowerDensity`. -/
theorem primePowerDensity_def (q : ℕ) :
    primePowerDensity q = (1 : ℝ) / (q : ℝ) - (1 : ℝ) / ((q.minFac * q : ℕ) : ℝ) := rfl
/-- Nonnegativity of `primePowerDensity`. -/
theorem primePowerDensity_nonneg (q : ℕ) : 0 ≤ primePowerDensity q := by
  rw [primePowerDensity_def]; rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0))
      (by exact_mod_cast Nat.le_mul_of_pos_left q (Nat.minFac_pos q)))
/-- Upper bound `primePowerDensity q ≤ 1 / q`. -/
theorem primePowerDensity_le_inv (q : ℕ) : primePowerDensity q ≤ (1 : ℝ) / (q : ℝ) := by
  rw [primePowerDensity_def]; linarith [show (0 : ℝ) ≤ 1 / ((q.minFac * q : ℕ) : ℝ) by positivity]
/-- On any prime power `q`, `primePowerDensity q ≤ 1 / 2`. -/
theorem primePowerDensity_le_half {q : ℕ} (hq : IsPrimePow q) :
    primePowerDensity q ≤ 1 / 2 := by
  have h2 : 2 ≤ q := hq.two_le; rcases eq_or_ne q 2 with rfl | hne
  · rw [primePowerDensity_def, Nat.Prime.minFac_eq Nat.prime_two]; norm_num
  · have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    exact (primePowerDensity_le_inv q).trans ((one_div_le_one_div_of_le (by norm_num) h3).trans
      (by norm_num))
/-- Evaluation of `primePowerDensity` at a positive prime power `p ^ k`. -/
theorem primePowerDensity_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    primePowerDensity (p ^ k) = (1 : ℝ) / (p : ℝ) ^ k - (1 : ℝ) / (p : ℝ) ^ (k + 1) := by
  rw [primePowerDensity_def, hp.pow_minFac (by omega)]; push_cast; rw [pow_succ']

/-- The Turán–Kubilius prime-power mean `A(f, x) = ∑_{q ∈ primePowersLE x} f(q) δ(q)`. -/
@[expose]
noncomputable def primePowerMean (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ q ∈ primePowersLE x, f q * (primePowerDensity q : ℂ)
/-- Definitional unfolding of `NumberTheory.TuranKubilius.primePowerMean`. -/
theorem primePowerMean_def (f : ℕ → ℂ) (x : ℝ) :
    primePowerMean f x = ∑ q ∈ primePowersLE x, f q * (primePowerDensity q : ℂ) := rfl
/-- Evaluation of `primePowerMean` at `x`. -/
theorem primePowerMean_apply (f : ℕ → ℂ) (x : ℝ) :
    primePowerMean f x = ∑ q ∈ primePowersLE x, f q * (primePowerDensity q : ℂ) := rfl
/-- `primePowerMean` vanishes on the zero function. -/
@[simp, grind =]
theorem primePowerMean_zero (x : ℝ) : primePowerMean (fun _ ↦ (0 : ℂ)) x = 0 := by
  simp [primePowerMean_def]

/-- The Turán–Kubilius variance sum `B(f, x)^2 = ∑_{q ∈ primePowersLE x} ‖f(q)‖^2 / q`. -/
@[expose]
noncomputable def primePowerVarianceSq (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ q ∈ primePowersLE x, ‖f q‖ ^ 2 / (q : ℝ)
/-- Definitional unfolding of `NumberTheory.TuranKubilius.primePowerVarianceSq`. -/
theorem primePowerVarianceSq_def (f : ℕ → ℂ) (x : ℝ) :
    primePowerVarianceSq f x = ∑ q ∈ primePowersLE x, ‖f q‖ ^ 2 / (q : ℝ) := rfl
/-- Evaluation of `primePowerVarianceSq` at `x`. -/
theorem primePowerVarianceSq_apply (f : ℕ → ℂ) (x : ℝ) :
    primePowerVarianceSq f x = ∑ q ∈ primePowersLE x, ‖f q‖ ^ 2 / (q : ℝ) := rfl
/-- Nonnegativity of `primePowerVarianceSq`. -/
theorem primePowerVarianceSq_nonneg (f : ℕ → ℂ) (x : ℝ) : 0 ≤ primePowerVarianceSq f x :=
  sum_nonneg fun _ _ ↦ by positivity
/-- `primePowerVarianceSq` vanishes on the zero function. -/
@[simp, grind =]
theorem primePowerVarianceSq_zero (x : ℝ) : primePowerVarianceSq (fun _ ↦ (0 : ℂ)) x = 0 := by
  simp [primePowerVarianceSq_def]
/-- Monotonicity of `primePowerVarianceSq` in the cutoff `x`. -/
theorem primePowerVarianceSq_mono (f : ℕ → ℂ) {x y : ℝ} (hxy : x ≤ y) :
    primePowerVarianceSq f x ≤ primePowerVarianceSq f y :=
  sum_le_sum_of_subset_of_nonneg (primePowersLE_mono hxy) fun _ _ _ ↦ by positivity

/-- Exact prime-power divisibility `q ∥ n`: `q` is a prime power, `q ∣ n`, and `p * q ∤ n`
where `p = q.minFac`. -/
@[expose]
def exactPrimePowDvd (q n : ℕ) : Prop := IsPrimePow q ∧ q ∣ n ∧ ¬ (q.minFac * q ∣ n)
/-- Decidability of `exactPrimePowDvd`. -/
instance instDecidableExactPrimePowDvd (q n : ℕ) : Decidable (exactPrimePowDvd q n) :=
  inferInstanceAs (Decidable (IsPrimePow q ∧ q ∣ n ∧ ¬ (q.minFac * q ∣ n)))
/-- Definitional unfolding of `NumberTheory.TuranKubilius.exactPrimePowDvd`. -/
theorem exactPrimePowDvd_def (q n : ℕ) :
    exactPrimePowDvd q n = (IsPrimePow q ∧ q ∣ n ∧ ¬ (q.minFac * q ∣ n)) := rfl
/-- Characterization of `NumberTheory.TuranKubilius.exactPrimePowDvd`. -/
theorem exactPrimePowDvd_iff {q n : ℕ} :
    exactPrimePowDvd q n ↔ IsPrimePow q ∧ q ∣ n ∧ ¬ (q.minFac * q ∣ n) := Iff.rfl

/-- For `n ≠ 0` and `p ∈ n.primeFactors`, `p ^ n.factorization p` exactly divides `n`. -/
theorem exactPrimePowDvd_ordProj {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    exactPrimePowDvd (p ^ n.factorization p) n := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hfac := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  refine ⟨hpr.isPrimePow.pow (by omega), Nat.ordProj_dvd n p, ?_⟩
  rw [hpr.pow_minFac (by omega), ← pow_succ']; exact Nat.pow_succ_factorization_not_dvd hn hpr

/-- If `exactPrimePowDvd q n` holds for `n ≠ 0`, then `q.minFac ∈ n.primeFactors` and
`q = q.minFac ^ n.factorization q.minFac`. -/
theorem exactPrimePowDvd.eq_pow_factorization {q n : ℕ} (hn : n ≠ 0)
    (hq : exactPrimePowDvd q n) :
    q.minFac ∈ n.primeFactors ∧ q = q.minFac ^ n.factorization q.minFac := by
  have hp := Nat.minFac_prime hq.1.ne_one
  have hk_pos := Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hq.1.one_lt)
  have heq := hq.1.minFac_pow_factorization_eq
  have hd1 : q.minFac ^ q.factorization q.minFac ∣ n := by rw [heq]; exact hq.2.1
  have hd2 : ¬ q.minFac ^ (q.factorization q.minFac + 1) ∣ n := by rw [pow_succ', heq]; exact hq.2.2
  rw [hp.pow_dvd_iff_le_factorization hn] at hd1 hd2
  refine ⟨by rw [← Nat.support_factorization n, Finsupp.mem_support_iff]; omega, ?_⟩
  rw [show n.factorization q.minFac = q.factorization q.minFac by omega, heq]

/-- Exact prime-power divisor representation of any additive arithmetic function on `Icc 1 ⌊x⌋₊`. -/
theorem IsAdditiveArithFn.eq_sum_exactPrimePowDvd {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) {x : ℝ} {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
    f n = ∑ q ∈ primePowersLE x with exactPrimePowDvd q n, f q := by
  rcases mem_Icc.mp hn with ⟨hn1, hn_fl⟩; have hn0 : n ≠ 0 := by omega
  rw [hf.sum_primeFactors hn0]
  refine sum_nbij' (fun p ↦ p ^ n.factorization p) (fun q ↦ q.minFac)
    (fun p hp ↦ ?_) (fun q hq ↦ ((mem_filter.mp hq).2.eq_pow_factorization hn0).1)
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pow_minFac
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))
    (fun q hq ↦ ((mem_filter.mp hq).2.eq_pow_factorization hn0).2.symm) (fun _ _ ↦ rfl)
  have hex := exactPrimePowDvd_ordProj hn0 hp
  exact mem_filter.mpr ⟨mem_primePowersLE.mpr ⟨(Nat.le_of_dvd hn1 hex.2.1).trans hn_fl, hex.1⟩,
    hex⟩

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
  · simp [exactPrimePowDvd, hmq, dvd_trans (dvd_mul_left q q.minFac) hmq]
  · by_cases hq_dvd : q ∣ n <;> simp [exactPrimePowDvd, hq, hmq, hq_dvd]

private lemma sum_exactPrimePowDvd_indicator (N : ℕ) {q : ℕ} (hq : IsPrimePow q) :
    ∑ n ∈ Icc 1 N, (if exactPrimePowDvd q n then (1 : ℝ) else 0) =
      (N : ℝ) * primePowerDensity q + (divRem N q - divRem N (q.minFac * q)) := by
  simp_rw [indicator_exactPrimePowDvd_eq hq, sum_sub_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, card_filter_dvd_Icc N q hq.pos,
    card_filter_dvd_Icc N (q.minFac * q) (Nat.mul_pos (Nat.minFac_pos q) hq.pos)]
  rw [primePowerDensity_def, divRem, divRem]; ring

private lemma abs_sum_centeredInd_le_one (N : ℕ) {q : ℕ} (hq : IsPrimePow q) :
    |∑ n ∈ Icc 1 N, centeredInd q n| ≤ 1 := by
  have hsum : ∑ n ∈ Icc 1 N, centeredInd q n = divRem N q - divRem N (q.minFac * q) := by
    simp_rw [centeredInd, sum_sub_distrib, sum_exactPrimePowDvd_indicator N hq, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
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

private lemma abs_sub_add_divRem_le {N a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    |divRem N a + divRem N b - divRem N c - divRem N d| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [(divRem_bounds N a ha).1, (divRem_bounds N a ha).2,
    (divRem_bounds N b hb).1, (divRem_bounds N b hb).2,
    (divRem_bounds N c hc).1, (divRem_bounds N c hc).2,
    (divRem_bounds N d hd).1, (divRem_bounds N d hd).2]

private lemma abs_sum_centeredInd_mul_le (N : ℕ) {q₁ q₂ : ℕ}
    (hq₁ : IsPrimePow q₁) (hq₂ : IsPrimePow q₂) :
    |∑ n ∈ Icc 1 N, centeredInd q₁ n * centeredInd q₂ n| ≤
      3 + (if q₁ = q₂ then 2 * (N : ℝ) / (q₁ : ℝ) else 0) +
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
  have ht2 : |δ₂ * E₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg hδ₂_nn]; nlinarith [abs_nonneg E₁]
  have ht3 : |δ₁ * E₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg hδ₁_nn]; nlinarith [abs_nonneg E₂]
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
    rw [mul_div_assoc]; linarith [abs_add_le ((N : ℝ) * δ₁ * (1 - δ₁)) ((1 - 2 * δ₁) * E₁),
      show (0 : ℝ) ≤ (N : ℝ) / ((q₁ : ℝ) * (q₁ : ℝ)) by positivity,
      show (0 : ℝ) ≤ (N : ℝ) / (q₁ : ℝ) by positivity]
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
      have hrem_abs : |R| ≤ 2 := abs_sub_add_divRem_le (Nat.mul_pos hq₁.pos hq₂.pos)
        (Nat.mul_pos hpq₁0 hpq₂0) (Nat.mul_pos hpq₁0 hq₂.pos) (Nat.mul_pos hq₁.pos hpq₂0)
      rw [hexp, hprod_sum, ite_eq_right_iff.mpr (fun h ↦ absurd h hqq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmf), add_zero, add_zero,
        show (N : ℝ) * δ₁ * δ₂ + R - (N : ℝ) * δ₁ * δ₂ - δ₂ * E₁ - δ₁ * E₂ =
          R - δ₂ * E₁ - δ₁ * E₂ by ring]
      linarith [abs_sub (R - δ₂ * E₁) (δ₁ * E₂), abs_sub R (δ₂ * E₁)]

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
    (∑ q ∈ S, a q / (q : ℝ)) ^ 2 ≤ (∑ q ∈ S, (a q) ^ 2 / (q : ℝ)) * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun q ↦ a q / Real.sqrt q) (fun q ↦ 1 / Real.sqrt q)
  have hL : ∑ q ∈ S, (a q / Real.sqrt q) * (1 / Real.sqrt q) = ∑ q ∈ S, a q / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt (hS q hq).le]
  have hR1 : ∑ q ∈ S, (a q / Real.sqrt q) ^ 2 = ∑ q ∈ S, (a q) ^ 2 / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_pow, Real.sq_sqrt (hS q hq).le]
  have hR2 : ∑ q ∈ S, (1 / Real.sqrt q) ^ 2 = ∑ q ∈ S, (1 : ℝ) / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_pow, one_pow, Real.sq_sqrt (hS q hq).le]
  rwa [hL, hR1, hR2] at hcs

private lemma sum_real_small_primePowers_sq_le {x : ℝ} (hx : 1 ≤ x)
    (Q : Finset ℕ) (hQ : Q ⊆ (primePowersLE x).filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.sqrt x))
    (a : ℕ → ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ Q, a q * centeredInd q n) ^ 2 ≤
      6 * x * ∑ q ∈ Q, (a q) ^ 2 / (q : ℝ) := by
  let N : ℕ := ⌊x⌋₊; have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hQ_pp : ∀ q ∈ Q, IsPrimePow q := fun q hq ↦
    (mem_primePowersLE.mp (mem_filter.mp (hQ hq)).1).2
  have hQ_pos : ∀ q ∈ Q, (0 : ℝ) < (q : ℝ) := fun q hq ↦ Nat.cast_pos.mpr (hQ_pp q hq).pos
  let B : ℝ := ∑ q ∈ Q, (a q) ^ 2 / (q : ℝ)
  have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ by positivity
  have hexpand : ∑ n ∈ Icc 1 N, (∑ q ∈ Q, a q * centeredInd q n) ^ 2 ≤
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| *
        (3 + (if q₁ = q₂ then 2 * (N : ℝ) / (q₁ : ℝ) else 0) +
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
              (abs_sum_centeredInd_mul_le N (hQ_pp q₁ hq₁) (hQ_pp q₂ hq₂)) (by positivity))
  have hdiag : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
      |a q₁| * |a q₂| * (if q₁ = q₂ then 2 * (N : ℝ) / (q₁ : ℝ) else 0) ≤ 2 * x * B := by
    calc _ = ∑ q₁ ∈ Q, |a q₁| * |a q₁| * (2 * (N : ℝ) / (q₁ : ℝ)) :=
          sum_congr rfl fun q₁ hq₁ ↦ by
            simp_rw [mul_ite, mul_zero]
            rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hq₁ h)]
      _ = 2 * (N : ℝ) * B := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [← sq, sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNx (by norm_num)) hB_nn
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
            rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun q hq ↦ (mem_filter.mp (hQ hq)).2
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg x)
        _ ≤ x := (Real.mul_self_sqrt (by linarith)).le
    have hsum_eq : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| * (3 : ℝ) = 3 * (∑ q ∈ Q, |a q|) ^ 2 := by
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
            by_cases h : q₁.minFac = q₂.minFac
            · simp [h]; ring
            · simp [h, Ne.symm h]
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

/-- **Turán–Kubilius Variance Inequality**: for any complex-valued additive arithmetic function `f`
and any `x ≥ 1`,
`x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 ≤ 156 * primePowerVarianceSq f x`. -/
theorem turanKubilius_variance_inequality {f : ℕ → ℂ} (hf : IsAdditiveArithFn f)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 ≤
      156 * primePowerVarianceSq f x := by
  have hx_pos : 0 < x := by linarith
  rw [inv_mul_le_iff₀ hx_pos, mul_comm x _]
  let N : ℕ := ⌊x⌋₊; have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  let Q := primePowersLE x
  let Qs := Q.filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.sqrt x)
  let Ql := Q.filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ))
  have hdisj : Disjoint Qs Ql := disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
  have hunion : Qs ∪ Ql = Q := by
    ext q; simp only [Qs, Ql, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hq ↦ (le_or_gt (q : ℝ) (Real.sqrt x)).elim
        (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩)⟩
  let Bs : ℝ := ∑ q ∈ Qs, ‖f q‖ ^ 2 / (q : ℝ)
  let Bl : ℝ := ∑ q ∈ Ql, ‖f q‖ ^ 2 / (q : ℝ)
  have hBs_nn : 0 ≤ Bs := sum_nonneg fun _ _ ↦ by positivity
  have hBl_nn : 0 ≤ Bl := sum_nonneg fun _ _ ↦ by positivity
  have hB_eq : primePowerVarianceSq f x = Bs + Bl := by
    rw [primePowerVarianceSq_def]; change ∑ q ∈ Q, _ = Bs + Bl; rw [← hunion, sum_union hdisj]
  let fs : ℕ → ℂ := fun n ↦ ∑ q ∈ Qs with exactPrimePowDvd q n, f q
  let fl : ℕ → ℂ := fun n ↦ ∑ q ∈ Ql with exactPrimePowDvd q n, f q
  let As : ℂ := ∑ q ∈ Qs, f q * (primePowerDensity q : ℂ)
  let Al : ℂ := ∑ q ∈ Ql, f q * (primePowerDensity q : ℂ)
  have hsmall : ∑ n ∈ Icc 1 N, ‖fs n - As‖ ^ 2 ≤ 6 * x * Bs := by
    have hdiff (n : ℕ) : fs n - As = ∑ q ∈ Qs, f q * (centeredInd q n : ℂ) := by
      dsimp [fs, As, centeredInd]; rw [sum_filter, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ ↦ by
        by_cases h : exactPrimePowDvd q n <;> [simp [h, mul_sub]; simp [h]]
    have hnorm (n : ℕ) : ‖fs n - As‖ ^ 2 =
        (∑ q ∈ Qs, (f q).re * centeredInd q n) ^ 2 +
        (∑ q ∈ Qs, (f q).im * centeredInd q n) ^ 2 := by
      rw [hdiff n, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum,
        Complex.im_sum]; simp [sq]
    simp_rw [hnorm, sum_add_distrib]
    have hre_le := sum_real_small_primePowers_sq_le hx Qs Subset.rfl (fun q ↦ (f q).re)
    have him_le := sum_real_small_primePowers_sq_le hx Qs Subset.rfl (fun q ↦ (f q).im)
    have hB_split : (∑ q ∈ Qs, (f q).re ^ 2 / (q : ℝ)) +
        ∑ q ∈ Qs, (f q).im ^ 2 / (q : ℝ) = Bs := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun q _ ↦ by
        rw [← add_div, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    calc _ ≤ 6 * x * (∑ q ∈ Qs, (f q).re ^ 2 / (q : ℝ)) +
          6 * x * (∑ q ∈ Qs, (f q).im ^ 2 / (q : ℝ)) := add_le_add hre_le him_le
      _ = 6 * x * Bs := by rw [← mul_add, hB_split]
  have hlarge_fl : ∑ n ∈ Icc 1 N, ‖fl n‖ ^ 2 ≤ x * Bl := by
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
    have hpt (n : ℕ) (hn : n ∈ Icc 1 N) : ‖fl n‖ ^ 2 ≤ ∑ q ∈ Ql with q ∣ n, ‖f q‖ ^ 2 := by
      dsimp [fl]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcard_one n hn) with h0 | h1
      · rw [card_eq_zero.mp h0, sum_empty, norm_zero, sq, zero_mul]
        exact sum_nonneg fun _ _ ↦ sq_nonneg _
      · obtain ⟨q, hq_eq⟩ := card_eq_one.mp h1
        have hq_mem : q ∈ Ql.filter (fun q ↦ exactPrimePowDvd q n) := by rw [hq_eq, mem_singleton]
        rw [hq_eq, sum_singleton]
        exact Finset.single_le_sum (f := fun q ↦ ‖f q‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_filter.mpr ⟨(mem_filter.mp hq_mem).1, (mem_filter.mp hq_mem).2.2.1⟩)
    calc ∑ n ∈ Icc 1 N, ‖fl n‖ ^ 2 ≤ ∑ n ∈ Icc 1 N, ∑ q ∈ Ql with q ∣ n, ‖f q‖ ^ 2 :=
          sum_le_sum hpt
      _ = ∑ q ∈ Ql, ‖f q‖ ^ 2 * (((Icc 1 N).filter (q ∣ ·)).card : ℝ) := by
          simp_rw [sum_filter]; rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Ql, ‖f q‖ ^ 2 * (x / (q : ℝ)) := sum_le_sum fun q hq ↦ by
          have hqn := (mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos
          have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqn
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [card_filter_dvd_Icc N q hqn]
          exact ((le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self N q)).trans
            (div_le_div_of_nonneg_right hNx hqp.le)
      _ = x * Bl := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hlarge_mean : ‖Al‖ ^ 2 ≤ 35 * Bl := by
    have htri : ‖Al‖ ≤ ∑ q ∈ Ql, ‖f q‖ / (q : ℝ) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun q _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (primePowerDensity_nonneg q), ← mul_one_div]
        exact mul_le_mul_of_nonneg_left (primePowerDensity_le_inv q) (norm_nonneg _)
    have hcs := @sq_sum_div_le_mul_sum_inv Ql
      (fun q hq ↦ Nat.cast_pos.mpr (mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos)
      (fun q ↦ ‖f q‖)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hcs.trans (mul_le_mul_of_nonneg_left (sum_large_primePowers_inv_le hx) hBl_nn)]
  have hsq2 (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hlarge : ∑ n ∈ Icc 1 N, ‖fl n - Al‖ ^ 2 ≤ 72 * x * Bl := by
    calc _ ≤ ∑ n ∈ Icc 1 N, (2 * ‖fl n‖ ^ 2 + 2 * ‖Al‖ ^ 2) :=
          sum_le_sum fun n _ ↦ by simpa [sub_eq_add_neg] using hsq2 (fl n) (-Al)
      _ = 2 * (∑ n ∈ Icc 1 N, ‖fl n‖ ^ 2) + 2 * ((N : ℝ) * ‖Al‖ ^ 2) := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
      _ ≤ 2 * (x * Bl) + 2 * (x * (35 * Bl)) := by gcongr
      _ = 72 * x * Bl := by ring
  have hsplit_main : ∑ n ∈ Icc 1 N, ‖f n - primePowerMean f x‖ ^ 2 ≤
      2 * (∑ n ∈ Icc 1 N, ‖fs n - As‖ ^ 2) + 2 * (∑ n ∈ Icc 1 N, ‖fl n - Al‖ ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun n hn ↦ ?_
    have hfn : f n = fs n + fl n := by
      rw [hf.eq_sum_exactPrimePowDvd hn]; change ∑ q ∈ Q with exactPrimePowDvd q n, f q =
        fs n + fl n
      rw [← hunion, filter_union]
      exact sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))
    have hAn : primePowerMean f x = As + Al := by
      rw [primePowerMean_def]; change ∑ q ∈ Q, _ = As + Al; rw [← hunion, sum_union hdisj]
    rw [show f n - primePowerMean f x = (fs n - As) + (fl n - Al) by rw [hfn, hAn]; ring]
    exact hsq2 (fs n - As) (fl n - Al)
  have h1 := mul_nonneg hx_pos.le hBs_nn; have h2 := mul_nonneg hx_pos.le hBl_nn
  rw [show 156 * primePowerVarianceSq f x * x = 156 * x * (Bs + Bl) by rw [hB_eq]; ring]; linarith

/-- Real-valued specialization of the Turán–Kubilius variance inequality. -/
theorem turanKubilius_variance_inequality_real {f : ℕ → ℝ} (hf : IsAdditiveArithFn f)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q) ^ 2 ≤
      156 * ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
  have hfc : IsAdditiveArithFn (fun k ↦ (f k : ℂ)) :=
    ⟨by simp [hf.map_one], fun m n hm hn hc ↦ by simp [hf.map_mul_of_coprime hm hn hc]⟩
  have htk := turanKubilius_variance_inequality hfc hx
  have hmean : primePowerMean (fun k ↦ (f k : ℂ)) x =
      ((∑ q ∈ primePowersLE x, f q * primePowerDensity q : ℝ) : ℂ) := by
    rw [primePowerMean_def, Complex.ofReal_sum]; exact sum_congr rfl fun _ _ ↦ by simp
  have hvar : primePowerVarianceSq (fun k ↦ (f k : ℂ)) x =
      ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
    rw [primePowerVarianceSq_def]
    exact sum_congr rfl fun _ _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hmean, hvar] at htk
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using htk

end TuranKubiliusInequality

/-! ### Hardy–Ramanujan normal order theorems for `ω(n)` and `Ω(n)` -/

section HardyRamanujanNormalOrder


private lemma sum_Icc_one_telescope_density (p K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, ((1 : ℝ) / (p : ℝ) ^ k - (1 : ℝ) / (p : ℝ) ^ (k + 1)) =
      (1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih]; ring

private lemma sum_Icc_one_mul_telescope_density (p K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (k : ℝ) * ((1 : ℝ) / (p : ℝ) ^ k - (1 : ℝ) / (p : ℝ) ^ (k + 1)) =
      (∑ k ∈ Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k) - (K : ℝ) / (p : ℝ) ^ (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]; push_cast; ring

private lemma isBigO_sub_log_log_of_sub_mertens {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ x : ℝ, |f x - EulerProduct.mertensSecondSum x| ≤ K) :
    (fun x : ℝ ↦ f x - Real.log (Real.log x)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun x : ℝ ↦ f x - EulerProduct.mertensSecondSum x) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨K, Eventually.of_forall fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hf x
  have h2 : (fun x : ℝ ↦ EulerProduct.mertensSecondSum x - Real.log (Real.log x))
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    simpa only [EulerProduct.mertensSecondSum_eq] using mertens_sum_inv_primes_asymptotic
  simpa only [sub_add_sub_cancel] using h1.add h2

/-- The prime-power mean of `ω` stays within `1` of Mertens' prime reciprocal sum. -/
theorem abs_primePowerMean_omega_sub_mertens_le (x : ℝ) :
    |(primePowerMean (fun n ↦ (ω n : ℂ)) x).re - EulerProduct.mertensSecondSum x| ≤ 1 := by
  have hmean : (primePowerMean (fun n ↦ (ω n : ℂ)) x).re =
      ∑ q ∈ primePowersLE x, primePowerDensity q := by
    rw [primePowerMean_def, Complex.re_sum]; refine sum_congr rfl fun q hq ↦ ?_
    rcases (isPrimePow_nat_iff q).mp (mem_primePowersLE.mp hq).2 with ⟨p, k, hp, hk, rfl⟩
    simp [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne']
  rw [hmean, sum_primePowersLE_eq_sigma, EulerProduct.mertensSecondSum_eq]
  have hinner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), primePowerDensity (p ^ k) =
        (1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := fun p hp ↦ by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
    exact (sum_congr rfl fun k hk ↦ primePowerDensity_prime_pow hpr (mem_Icc.mp hk).1).trans
      (sum_Icc_one_telescope_density p (Nat.log p ⌊x⌋₊) hlog1)
  rw [sum_congr rfl hinner, sum_sub_distrib, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
  refine (sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊)
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := by
    exact_mod_cast Nat.pow_le_pow_right hpr.pos (by omega : 2 ≤ Nat.log p ⌊x⌋₊ + 1)
  exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)

/-- Asymptotic formula for the prime-power mean of `ω`:
`Re (primePowerMean ω x) - log (log x) = O(1)` as `x → ∞`. -/
theorem primePowerMean_omega_sub_log_log_asymptotic :
    (fun x : ℝ ↦ (primePowerMean (fun n ↦ (ω n : ℂ)) x).re - Real.log (Real.log x))
      =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  isBigO_sub_log_log_of_sub_mertens abs_primePowerMean_omega_sub_mertens_le

/-- Upper bound `primePowerVarianceSq ω x ≤ mertensSecondSum x + 1`. -/
theorem primePowerVarianceSq_omega_le (x : ℝ) :
    primePowerVarianceSq (fun n ↦ (ω n : ℂ)) x ≤ EulerProduct.mertensSecondSum x + 1 := by
  have hvar : primePowerVarianceSq (fun n ↦ (ω n : ℂ)) x =
      ∑ q ∈ primePowersLE x, (1 : ℝ) / (q : ℝ) := by
    rw [primePowerVarianceSq_def]; refine sum_congr rfl fun q hq ↦ ?_
    rcases (isPrimePow_nat_iff q).mp (mem_primePowersLE.mp hq).2 with ⟨p, k, hp, hk, rfl⟩
    simp [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne']
  have hb1 : ∑ q ∈ (primePowersLE x).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(mem_primePowersLE.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩) fun _ _ _ ↦ by
        positivity
  rw [hvar, ← filter_union_filter_not_eq Nat.Prime (primePowersLE x),
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1), EulerProduct.mertensSecondSum_eq]
  linarith [sum_higher_primePowers_inv_le x]

private lemma nat_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']
    rw [Nat.add_sub_cancel, hpow]; omega

private lemma nat_sq_le_eight_mul_three_halves_pow {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 ≤ 8 * (3 / 2 : ℝ) ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases hk5 : k < 5
    · interval_cases k <;> norm_num
    · have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk5
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by push_cast; nlinarith
      calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (8 * (3 / 2 : ℝ) ^ (k - 2)) :=
            hsq.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = 8 * (3 / 2 : ℝ) ^ (k + 1 - 2) := by
            rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring

/-- The prime-power mean of `Ω` stays within `2` of Mertens' prime reciprocal sum. -/
theorem abs_primePowerMean_bigOmega_sub_mertens_le (x : ℝ) :
    |(primePowerMean (fun n ↦ (Ω n : ℂ)) x).re - EulerProduct.mertensSecondSum x| ≤ 2 := by
  have hmean : (primePowerMean (fun n ↦ (Ω n : ℂ)) x).re =
      ∑ q ∈ primePowersLE x, (Ω q : ℝ) * primePowerDensity q := by
    rw [primePowerMean_def, Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [hmean, sum_primePowersLE_eq_sigma, EulerProduct.mertensSecondSum_eq]
  have hinner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (Ω (p ^ k) : ℝ) * primePowerDensity (p ^ k) =
        (∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k) -
          (Nat.log p ⌊x⌋₊ : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := fun p hp ↦ by
    have hpr := (Nat.mem_primesLE.mp hp).2
    refine (sum_congr rfl fun k hk ↦ ?_).trans (sum_Icc_one_mul_telescope_density p _
      (Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1))
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hpr,
      primePowerDensity_prime_pow hpr (mem_Icc.mp hk).1]
  rw [sum_congr rfl hinner, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      |(∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k) -
        (Nat.log p ⌊x⌋₊ : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) - (1 : ℝ) / (p : ℝ)| ≤
      2 / ((p : ℝ) * ((p : ℝ) - 1)) := fun p hp ↦ by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hsplit : ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k =
        (1 : ℝ) / (p : ℝ) + ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k := by
      rw [← add_sum_Ioc_eq_sum_Icc hlog1, pow_one,
        show Ioc 1 (Nat.log p ⌊x⌋₊) = Icc 2 (Nat.log p ⌊x⌋₊) by
          ext k; simp only [mem_Ioc, mem_Icc]; omega]
    rw [hsplit, add_sub_assoc, add_sub_cancel_left]
    have h1 : |∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k| ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
      (abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)).trans_le
        (sum_Icc_two_geom_inv_pow_le hpr _)
    have h2 : |(Nat.log p ⌊x⌋₊ : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)| ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [abs_of_nonneg (by positivity)]
      have hk_le : (Nat.log p ⌊x⌋₊ : ℝ) ≤ (p : ℝ) ^ (Nat.log p ⌊x⌋₊ - 1) := by
        exact_mod_cast (nat_le_two_pow_pred hlog1).trans (Nat.pow_le_pow_left hpr.two_le _)
      have hpow_eq : (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) =
          (p : ℝ) ^ (Nat.log p ⌊x⌋₊ - 1) * (p : ℝ) ^ 2 := by
        rw [← pow_add, show Nat.log p ⌊x⌋₊ - 1 + 2 = Nat.log p ⌊x⌋₊ + 1 by omega]
      calc _ ≤ (p : ℝ) ^ (Nat.log p ⌊x⌋₊ - 1) / ((p : ℝ) ^ (Nat.log p ⌊x⌋₊ - 1) * (p : ℝ) ^ 2) :=
            by rw [hpow_eq]; exact div_le_div_of_nonneg_right hk_le (by positivity)
        _ = 1 / (p : ℝ) ^ 2 := by
            have hne : (p : ℝ) ^ (Nat.log p ⌊x⌋₊ - 1) ≠ 0 := by positivity
            field_simp
        _ ≤ _ := one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  calc _ ≤ 2 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [mul_sum]; refine sum_le_sum fun p hp ↦ (hterm p hp).trans_eq (by ring)
    _ ≤ 2 := by linarith [sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊]

/-- Asymptotic formula for the prime-power mean of `Ω`:
`Re (primePowerMean Ω x) - log (log x) = O(1)` as `x → ∞`. -/
theorem primePowerMean_bigOmega_sub_log_log_asymptotic :
    (fun x : ℝ ↦ (primePowerMean (fun n ↦ (Ω n : ℂ)) x).re - Real.log (Real.log x))
      =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  isBigO_sub_log_log_of_sub_mertens abs_primePowerMean_bigOmega_sub_mertens_le

/-- Upper bound `primePowerVarianceSq Ω x ≤ mertensSecondSum x + 32`. -/
theorem primePowerVarianceSq_bigOmega_le (x : ℝ) :
    primePowerVarianceSq (fun n ↦ (Ω n : ℂ)) x ≤ EulerProduct.mertensSecondSum x + 32 := by
  rw [primePowerVarianceSq_def]; simp_rw [Complex.norm_natCast]
  rw [sum_primePowersLE_eq_sigma, EulerProduct.mertensSecondSum_eq]
  have hinner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (Ω (p ^ k) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ≤
        (1 : ℝ) / (p : ℝ) + 32 / ((p : ℝ) * ((p : ℝ) - 1)) := fun p hp ↦ by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
    have hsplit : ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (Ω (p ^ k) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) =
        (1 : ℝ) / (p : ℝ) + ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (k : ℝ) ^ 2 / (p : ℝ) ^ k := by
      rw [← add_sum_Ioc_eq_sum_Icc hlog1, ArithmeticFunction.cardFactors_apply_prime_pow hpr,
        pow_one, show Ioc 1 (Nat.log p ⌊x⌋₊) = Icc 2 (Nat.log p ⌊x⌋₊) by
          ext k; simp only [mem_Ioc, mem_Icc]; omega]
      simp only [Nat.cast_one, one_pow]; congr 1; exact sum_congr rfl fun k _ ↦ by
        rw [ArithmeticFunction.cardFactors_apply_prime_pow hpr]; push_cast; rfl
    have htail : ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (k : ℝ) ^ 2 / (p : ℝ) ^ k ≤
        32 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hterm_le : ∀ k ∈ Icc 2 (Nat.log p ⌊x⌋₊),
          (k : ℝ) ^ 2 / (p : ℝ) ^ k ≤ (8 / (p : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (k - 2) := fun k hk ↦ by
        have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
        have hpow_eq : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        have hratio : ((3 / 2 : ℝ) / (p : ℝ)) ^ (k - 2) ≤ (3 / 4 : ℝ) ^ (k - 2) :=
          pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by linarith)]; nlinarith) _
        calc _ ≤ (8 * (3 / 2 : ℝ) ^ (k - 2)) / ((p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2)) := by
              rw [hpow_eq]; exact div_le_div_of_nonneg_right
                (nat_sq_le_eight_mul_three_halves_pow hk2) (by positivity)
          _ = (8 / (p : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ (k - 2) / (p : ℝ) ^ (k - 2)) := by ring
          _ = (8 / (p : ℝ) ^ 2) * ((3 / 2 : ℝ) / (p : ℝ)) ^ (k - 2) := by rw [← div_pow]
          _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
      have hgeom : ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (3 / 4 : ℝ) ^ (k - 2) ≤ 4 := by
        rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range,
          sum_congr rfl fun j _ ↦ by rw [show 2 + j - 2 = j by omega],
          geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1),
          show ((3 / 4 : ℝ) ^ (Order.succ (Nat.log p ⌊x⌋₊) - 2) - 1) / (3 / 4 - 1) =
            4 - 4 * (3 / 4 : ℝ) ^ (Order.succ (Nat.log p ⌊x⌋₊) - 2) by ring]
        linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (Order.succ (Nat.log p ⌊x⌋₊) - 2) by positivity]
      calc _ ≤ (8 / (p : ℝ) ^ 2) * ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (3 / 4 : ℝ) ^ (k - 2) :=
            (sum_le_sum hterm_le).trans_eq (mul_sum _ _ _).symm
        _ ≤ (8 / (p : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 32 / (p : ℝ) ^ 2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith))
            (by nlinarith)
    linarith
  calc _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((1 : ℝ) / (p : ℝ) + 32 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        sum_le_sum hinner
    _ = (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) +
          32 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [sum_add_distrib, mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by linarith [sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊]

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) := by
  have h1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  exact Real.log_pos h1

private lemma one_le_log_log_of_twentyone_le {x : ℝ} (hx : 21 ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  have hee : Real.exp (Real.exp 1) < 21 := by
    have h1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h4 : (Real.exp 1) ^ 3 < 2.75 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.75 : ℝ) ^ 3 < 21 by norm_num]
  rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) ?_
  rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) (hee.le.trans hx)

private lemma mertensSecondSum_le_log_log_add_const {x : ℝ} (hx : 2 ≤ x) :
    EulerProduct.mertensSecondSum x ≤ Real.log (Real.log x) +
      (15 / Real.log 2 + |EulerProduct.meisselMertensConstant|) := by
  have h := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)).2
  have h15 : 15 / Real.log x ≤ 15 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
  linarith [le_abs_self EulerProduct.meisselMertensConstant]

private lemma second_moment_log_log_of_additive {g : ℕ → ℝ} (hg : IsAdditiveArithFn g)
    (K₁ K₂ : ℝ) (hmean : ∀ x : ℝ, 2 ≤ x →
      |(primePowerMean (fun n ↦ (g n : ℂ)) x).re - EulerProduct.mertensSecondSum x| ≤ K₁)
    (hvar : ∀ x : ℝ, primePowerVarianceSq (fun n ↦ (g n : ℂ)) x ≤
      EulerProduct.mertensSecondSum x + K₂) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
        C * (Real.log (Real.log x) + 1) := by
  let B₀ := 15 / Real.log 2 + |EulerProduct.meisselMertensConstant|
  let D := K₁ + B₀
  let C := 312 * (1 + |K₂| + B₀) + 2 * D ^ 2 + 1
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hpos : 0 < x := by linarith
  have hll_pos := log_log_pos_of_three_le hx
  have htk := turanKubilius_variance_inequality_real hg (by linarith : 1 ≤ x)
  have hmert_diff : |EulerProduct.mertensSecondSum x - Real.log (Real.log x)| ≤ B₀ := by
    have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2
    have h15 : 15 / Real.log x ≤ 15 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num)
      (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx2)
    simpa [B₀] using (abs_add_le _ EulerProduct.meisselMertensConstant).trans
      (add_le_add (hm.trans h15) le_rfl)
  have hmean_diff : |(∑ q ∈ primePowersLE x, g q * primePowerDensity q) -
      Real.log (Real.log x)| ≤ D := by
    rw [show ∑ q ∈ primePowersLE x, g q * primePowerDensity q =
        (primePowerMean (fun n ↦ (g n : ℂ)) x).re by
      rw [primePowerMean_def, Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ by simp]
    simpa only [sub_add_sub_cancel, D] using (abs_add_le _ _).trans
      (add_le_add (hmean x hx2) hmert_diff)
  have hvar_le : ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ) ≤
      (1 + |K₂| + B₀) * (Real.log (Real.log x) + 1) := by
    rw [show ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ) =
        primePowerVarianceSq (fun n ↦ (g n : ℂ)) x by
      rw [primePowerVarianceSq_def]; exact sum_congr rfl fun _ _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    have h1 : primePowerVarianceSq (fun n ↦ (g n : ℂ)) x ≤ Real.log (Real.log x) + B₀ + |K₂| := by
      linarith [hvar x, mertensSecondSum_le_log_log_add_const hx2, le_abs_self K₂]
    exact h1.trans (by nlinarith [hll_pos, show 0 ≤ B₀ by positivity, abs_nonneg K₂])
  let μ := ∑ q ∈ primePowersLE x, g q * primePowerDensity q
  have hpt : ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
      2 * (∑ n ∈ Icc 1 ⌊x⌋₊, (g n - μ) ^ 2) +
        2 * ((⌊x⌋₊ : ℝ) * (μ - Real.log (Real.log x)) ^ 2) := by
    calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (2 * (g n - μ) ^ 2 + 2 * (μ - Real.log (Real.log x)) ^ 2) :=
          sum_le_sum fun n _ ↦ by
            rw [show g n - Real.log (Real.log x) = (g n - μ) + (μ - Real.log (Real.log x)) by ring]
            nlinarith [sq_nonneg ((g n - μ) - (μ - Real.log (Real.log x)))]
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
  have hfl_le : x⁻¹ * ((⌊x⌋₊ : ℝ) * (μ - Real.log (Real.log x)) ^ 2) ≤
      (μ - Real.log (Real.log x)) ^ 2 := by
    calc _ ≤ x⁻¹ * (x * (μ - Real.log (Real.log x)) ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp [hpos.ne']
  have hsplit : x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
      2 * (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - μ) ^ 2) + 2 * (μ - Real.log (Real.log x)) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hpos.le),
      show x⁻¹ * (2 * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - μ) ^ 2 +
        2 * ((⌊x⌋₊ : ℝ) * (μ - Real.log (Real.log x)) ^ 2)) =
      2 * (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - μ) ^ 2) +
        2 * (x⁻¹ * ((⌊x⌋₊ : ℝ) * (μ - Real.log (Real.log x)) ^ 2)) by ring]
  have hsq_D : (μ - Real.log (Real.log x)) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs (μ - Real.log (Real.log x))]; exact pow_le_pow_left₀ (abs_nonneg _) hmean_diff 2
  have hD_scale : 2 * D ^ 2 ≤ 2 * D ^ 2 * (Real.log (Real.log x) + 1) := by nlinarith [sq_nonneg D]
  calc _ ≤ 2 * (156 * ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ)) + 2 * D ^ 2 := by linarith [htk]
    _ ≤ 312 * ((1 + |K₂| + B₀) * (Real.log (Real.log x) + 1)) +
          2 * D ^ 2 * (Real.log (Real.log x) + 1) := by nlinarith
    _ ≤ C * (Real.log (Real.log x) + 1) := by dsimp [C]; nlinarith

/-- Turán's second-moment bound for `ω(n)`: there exists `C > 0` such that for all `x ≥ 3`,
`x⁻¹ * ∑_{n=1}^{⌊x⌋₊} (ω(n) - log (log x))^2 ≤ C * (log (log x) + 1)`. -/
theorem turan_omega_second_moment_bound :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ω n : ℝ) - Real.log (Real.log x)) ^ 2 ≤
        C * (Real.log (Real.log x) + 1) :=
  second_moment_log_log_of_additive
    (isStronglyAdditiveArithFn_cardDistinctFactors.isAdditiveArithFn.comp_addMonoidHom
      (Nat.castAddMonoidHom ℝ)) 1 1
    (fun x _ ↦ by simpa using abs_primePowerMean_omega_sub_mertens_le x)
    (fun x ↦ by simpa using primePowerVarianceSq_omega_le x)

/-- Turán's second-moment bound for `Ω(n)`: there exists `C > 0` such that for all `x ≥ 3`,
`x⁻¹ * ∑_{n=1}^{⌊x⌋₊} (Ω(n) - log (log x))^2 ≤ C * (log (log x) + 1)`. -/
theorem turan_bigOmega_second_moment_bound :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - Real.log (Real.log x)) ^ 2 ≤
        C * (Real.log (Real.log x) + 1) :=
  second_moment_log_log_of_additive
    (isAdditiveArithFn_cardFactors.comp_addMonoidHom (Nat.castAddMonoidHom ℝ)) 2 32
    (fun x _ ↦ by simpa using abs_primePowerMean_bigOmega_sub_mertens_le x)
    (fun x ↦ by simpa using primePowerVarianceSq_bigOmega_le x)

private lemma normalOrder_of_second_moment_bound {g : ℕ → ℝ}
    (hmom : ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
        C * (Real.log (Real.log x) + 1))
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  rcases hmom with ⟨C, hC_pos, hC⟩
  have hlim_zero : Tendsto (fun x : ℝ ↦ (2 * C) / (ψ x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Tendsto.atTop_mul_atTop₀ hψ hψ).congr fun x ↦ by rw [sq])
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_ hlim_zero
  · by_cases hx0 : 0 ≤ x
    · exact div_nonneg (Nat.cast_nonneg _) hx0
    · simp [Nat.floor_of_nonpos (le_of_not_ge hx0)]
  · filter_upwards [eventually_ge_atTop (21 : ℝ), hψ.eventually_ge_atTop 1] with x hx21 hψ1
    have hx_pos : 0 < x := by linarith
    have hll1 : 1 ≤ Real.log (Real.log x) := one_le_log_log_of_twentyone_le hx21
    let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
      |g n - Real.log (Real.log x)| > ψ x * Real.sqrt (Real.log (Real.log x)))
    have hcheb : (S.card : ℝ) * ((ψ x) ^ 2 * Real.log (Real.log x)) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 := by
      calc _ = ∑ _n ∈ S, (ψ x * Real.sqrt (Real.log (Real.log x))) ^ 2 := by
            rw [sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ ∑ n ∈ S, (g n - Real.log (Real.log x)) ^ 2 := sum_le_sum fun n hn ↦ by
            rw [← sq_abs (g n - Real.log (Real.log x))]
            exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hbound : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
        2 * C * x * Real.log (Real.log x) := by
      have h1 := (inv_mul_le_iff₀ hx_pos).mp (hC x (by linarith))
      calc _ ≤ x * (C * (2 * Real.log (Real.log x))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le) hx_pos.le)
        _ = 2 * C * x * Real.log (Real.log x) := by ring
    have hcancel := le_of_mul_le_mul_right (show
      ((S.card : ℝ) * (ψ x) ^ 2) * Real.log (Real.log x) ≤
        ((2 * C) * x) * Real.log (Real.log x) by linarith [hcheb.trans hbound]) (by linarith)
    rw [div_le_div_iff₀ hx_pos (by positivity)]; exact hcancel

/-- **Hardy–Ramanujan Normal Order Theorem for `ω(n)`**: for any diverging function `ψ(x) → ∞`,
the proportion of integers `n ≤ x` with `|ω(n) - log (log x)| > ψ(x) √(log (log x))` tends to
`0` as `x → ∞`. -/
theorem hardyRamanujan_omega_normalOrder {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(ω n : ℝ) - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) :=
  normalOrder_of_second_moment_bound turan_omega_second_moment_bound hψ

/-- **Hardy–Ramanujan Normal Order Theorem for `Ω(n)`**: for any diverging function `ψ(x) → ∞`,
the proportion of integers `n ≤ x` with `|Ω(n) - log (log x)| > ψ(x) √(log (log x))` tends to
`0` as `x → ∞`. -/
theorem hardyRamanujan_bigOmega_normalOrder {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(Ω n : ℝ) - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) :=
  normalOrder_of_second_moment_bound turan_bigOmega_second_moment_bound hψ

private lemma normalOrder_eps_of_normalOrder {g : ℕ → ℝ}
    (hg : ∀ {ψ : ℝ → ℝ}, Tendsto ψ atTop atTop →
      Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| >
          ε * Real.log (Real.log x))).card : ℝ) / x)
      atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun x ↦ ε * Real.sqrt (Real.log (Real.log x))
  have hψ : Tendsto ψ atTop atTop := Tendsto.const_mul_atTop hε
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr fun x ↦ by
        dsimp only [Function.comp_def]; rw [← Real.sqrt_eq_rpow])
  refine (hg hψ).congr' ?_
  filter_upwards [eventually_ge_atTop (21 : ℝ)] with x hx21
  have hll : 0 ≤ Real.log (Real.log x) := (one_le_log_log_of_twentyone_le hx21).trans' zero_le_one
  rw [filter_congr fun _ _ ↦ by dsimp [ψ]; rw [mul_assoc, Real.mul_self_sqrt hll]]

/-- Epsilon-form of the Hardy–Ramanujan normal order theorem for `ω(n)`. -/
theorem hardyRamanujan_omega_normalOrder_eps {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(ω n : ℝ) - Real.log (Real.log x)| >
          ε * Real.log (Real.log x))).card : ℝ) / x)
      atTop (𝓝 0) :=
  normalOrder_eps_of_normalOrder hardyRamanujan_omega_normalOrder hε

/-- Epsilon-form of the Hardy–Ramanujan normal order theorem for `Ω(n)`. -/
theorem hardyRamanujan_bigOmega_normalOrder_eps {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(Ω n : ℝ) - Real.log (Real.log x)| >
          ε * Real.log (Real.log x))).card : ℝ) / x)
      atTop (𝓝 0) :=
  normalOrder_eps_of_normalOrder hardyRamanujan_bigOmega_normalOrder hε

end HardyRamanujanNormalOrder

end NumberTheory.TuranKubilius
