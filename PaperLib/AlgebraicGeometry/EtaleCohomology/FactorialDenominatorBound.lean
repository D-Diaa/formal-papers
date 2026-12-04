module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Factorial Denominator Control and Higher Étale Chern Character Comparison

This module develops the $\ell$-adic factorial valuation bounds and module-theoretic comparison
between Soulé's higher étale Chern classes $c_{i,k}$ and higher étale Chern character components
$\mathrm{ch}_{i,k}$ following C. Soulé (1979, *Invent. Math.* 55, Section II.1, pp. 263–267),
Legendre's prime-power factorial valuation formula, and C. A. Weibel (2013, *The K-Book*,
Chapter V Section 11 and Chapter VI Section 8).

In Borel–Soulé weight $i \ge 2$, the universal Newton–Girard polynomial expressing the $i$-th
power-sum symmetric polynomial in elementary symmetric polynomials relates $\mathrm{ch}_{i,k}$
and $c_{i,k}$ through the factorial-scaled identity
$$
  (i - 1)! \, \mathrm{ch}_{i,k} = (-1)^{i - 1} c_{i,k}.
$$
Controlling the $\ell$-adic denominator needed to invert $(i - 1)!$ separates into two regimes:

1. **Large primes $\ell \ge i$**: no factor of $(i - 1)!$ is divisible by $\ell$, so
   $v_\ell((i - 1)!) = 0$ and $(i - 1)!$ is invertible both in the $\ell$-adic integers
   $\mathbb{Z}_\ell$ and in every finite torsion quotient $\mathbb{Z}/\ell^r\mathbb{Z}$. Hence
   $c_{i,k}$ and $\mathrm{ch}_{i,k}$ differ integrally by a unit scalar and have identical
   kernels, identical images, and canonically isomorphic cokernels.
2. **Small odd primes $3 \le \ell \le i - 1$**: Legendre's prime-power quotient sum and the
   base-$\ell$ digit identity $(\ell - 1) v_\ell(m!) + s_\ell(m) = m$ yield the sharp upper bound
   $$
     v_\ell((i - 1)!) \le \left\lfloor \frac{i - 2}{\ell - 1} \right\rfloor
     \le \left\lfloor \frac{i - 2}{2} \right\rfloor,
   $$
   attained with equality whenever $i - 1 = \ell^s$. Integrally over $\mathbb{Z}_\ell$, the
   kernel and image discrepancies between $c_{i,k}$ and $\mathrm{ch}_{i,k}$ are annihilated by
   $\ell^{v_\ell((i - 1)!)}$ and hence by $\ell^{\lfloor (i - 2)/(\ell - 1) \rfloor}$, while
   after tensoring with a characteristic-zero field such as $\mathbb{Q}_\ell$, $(i - 1)!$ becomes
   a unit and the kernels, images, and cokernels coincide across all odd primes $\ell \ge 3$.

## Main declarations

* `not_dvd_fact_pred_of_le`, `padicValNat_fact_pred_zero`,
  `coprime_fact_pred_prime_pow`: prime non-divisibility, zero valuation, and prime-power
  coprimality of $(i - 1)!$ when $2 \le i \le \ell$.
* `isUnit_padicInt_fact_pred`, `isUnit_zmod_pow_fact_pred`,
  `padicIntFactorialUnit`, `zmodPowFactorialUnit`: $\mathbb{Z}_\ell$-unit and
  $(\mathbb{Z}/\ell^r\mathbb{Z})$-unit theorems and explicit unit constructors for $(i - 1)!$.
* `padicValNat_fact_eq_sum_Ico`, `mul_padicValNat_fact_add_digits`,
  `souleValBound`, `padicValNat_fact_pred_le_div`, `padicValNat_fact_pred_le_half`,
  `mul_padicValNat_fact_eq_iff`: Legendre's finite sum, base-$\ell$ digit identity, Soulé's
  sharp denominator bound, and prime-power equality characterization.
* `factorialPrimeFreePart`, `isUnit_padicInt_primeFreePart`,
  `isUnit_zmod_pow_primeFreePart`: canonical unit-times-prime-power factorization
  $(i - 1)! = u_{\ell,i} \cdot \ell^{v_\ell((i - 1)!)}$.
* `ChernPair`, `IsSoulePair`, `RationalizedChernPair`, `IsCompatibleRationalization`:
  linear-algebraic carriers and predicates for higher Chern maps and $\ell$-adic rationalizations.
* `ker_chMap_eq_ker_cMap_padicInt`, `range_chMap_eq_padicInt`,
  `padicIntCokernelEquiv`, `zmodPowCokernelEquiv`, `pow_padicVal_smul_mem_ker`,
  `pow_souleBound_smul_mem_ker`, `rationalCokernelEquiv`, `padicCokernelEquiv`: integral
  large-prime equivalences, small-prime bounded torsion control, and rational coincidence.
* `largePrimePairFiveThree`, `modPowPairFiveThree`, `smallPrimePairThreeFour`,
  `smallPrimePairThreeTen`, `torsionPairThreeFour`, `modThreeSharpPair`,
  `ratComparisonThreeFour`, `ratComparisonThreeTen`: concrete multi-component examples and
  sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.EtaleCohomology.FactorialDenominatorBound

/-! ### 1. Large Primes `l ≥ i`: Prime Exclusion, Valuation Zero, and Integral Units -/

/-- For a prime `l` and Borel–Soulé weight `2 ≤ i` with `i ≤ l`, `l` does not divide `(i - 1)!`. -/
theorem not_dvd_fact_pred_of_le {l i : ℕ} [hp : Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : ¬ (l ∣ Nat.factorial (i - 1)) := by
  intro hdvd
  have hle : l ≤ i - 1 := (Nat.Prime.dvd_factorial hp.out).mp hdvd
  omega

/-- For a prime `l` and weight `2 ≤ i`, `l` divides `(i - 1)!` if and only if `l < i`. -/
theorem dvd_fact_pred_iff_lt {l i : ℕ} [hp : Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    l ∣ Nat.factorial (i - 1) ↔ l < i := by
  rw [Nat.Prime.dvd_factorial hp.out]
  omega

/-- When `2 ≤ i` and `i ≤ l`, the `l`-adic valuation `padicValNat l ((i - 1)!)` vanishes. -/
theorem padicValNat_fact_pred_zero {l i : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : padicValNat l (Nat.factorial (i - 1)) = 0 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  exact Or.inr (Or.inr (not_dvd_fact_pred_of_le hi hil))

/-- For `2 ≤ i`, `padicValNat l ((i - 1)!) = 0` holds if and only if `i ≤ l`. -/
theorem padicValNat_fact_pred_zero_iff {l i : ℕ} [hp : Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    padicValNat l (Nat.factorial (i - 1)) = 0 ↔ i ≤ l := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  constructor
  · intro h
    rcases h with hl1 | hfac0 | hndvd
    · exact False.elim (hp.out.ne_one hl1)
    · exact False.elim (Nat.factorial_ne_zero (i - 1) hfac0)
    · rw [dvd_fact_pred_iff_lt hi] at hndvd
      omega
  · intro hil
    exact Or.inr (Or.inr (not_dvd_fact_pred_of_le hi hil))

/-- When `2 ≤ i` and `i ≤ l`, `(i - 1)!` is coprime to `l`. -/
theorem coprime_fact_pred_prime {l i : ℕ} [hp : Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : Nat.Coprime (Nat.factorial (i - 1)) l := by
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  exact not_dvd_fact_pred_of_le hi hil

/-- When `2 ≤ i` and `i ≤ l`, `(i - 1)!` is coprime to every prime power `l ^ r`. -/
theorem coprime_fact_pred_prime_pow {l i : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) (r : ℕ) : Nat.Coprime (Nat.factorial (i - 1)) (l ^ r) :=
  (coprime_fact_pred_prime hi hil).pow_right r

/-- For `2 ≤ i` and `i ≤ l`, the `l`-adic norm of `(i - 1)!` in `ℤ_[l]` equals `1`. -/
theorem norm_padicInt_fact_pred_eq_one {l i : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : ‖((Nat.factorial (i - 1) : ℤ_[l]))‖ = 1 := by
  rw [PadicInt.norm_natCast_eq_one_iff, Nat.coprime_comm]
  exact coprime_fact_pred_prime hi hil

/-- Soulé's large-prime integral invertibility: when `2 ≤ i` and `i ≤ l`, `(i - 1)!` is a unit
in the ring of `l`-adic integers `ℤ_[l]`. -/
theorem isUnit_padicInt_fact_pred {l i : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : IsUnit ((Nat.factorial (i - 1) : ℤ_[l])) := by
  rw [PadicInt.isUnit_iff]
  exact norm_padicInt_fact_pred_eq_one hi hil

/-- Specialization of `ℤ_[l]`-invertibility and zero valuation to odd primes `3 ≤ l` with
`2 ≤ i ≤ l`. -/
theorem isUnit_padicInt_fact_pred_odd {l i : ℕ} [Fact (Nat.Prime l)]
    (hl : 3 ≤ l) (hi : 2 ≤ i) (hil : i ≤ l) :
    padicValNat l (Nat.factorial (i - 1)) = 0 ∧
      IsUnit ((Nat.factorial (i - 1) : ℤ_[l])) ∧ 2 ≤ l - 1 :=
  ⟨padicValNat_fact_pred_zero hi hil, isUnit_padicInt_fact_pred hi hil, by omega⟩

/-- Exact characterization: for `2 ≤ i`, `(i - 1)!` is a unit in `ℤ_[l]` iff `i ≤ l`. -/
theorem isUnit_padicInt_fact_pred_iff {l i : ℕ} [hp : Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    IsUnit ((Nat.factorial (i - 1) : ℤ_[l])) ↔ i ≤ l := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd,
    dvd_fact_pred_iff_lt hi]
  omega

/-- Finite torsion-level invertibility: when `2 ≤ i` and `i ≤ l`, `(i - 1)!` is a unit in
`ZMod (l ^ r)` at every torsion level `r : ℕ` (in particular every `r ≥ 1`). -/
theorem isUnit_zmod_pow_fact_pred {l i : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) (r : ℕ) : IsUnit ((Nat.factorial (i - 1) : ZMod (l ^ r))) := by
  rw [ZMod.isUnit_iff_coprime]
  exact coprime_fact_pred_prime_pow hi hil r

/-- Exact finite-level characterization: for `2 ≤ i` and `1 ≤ r`, `(i - 1)!` is a unit in
`ZMod (l ^ r)` if and only if `i ≤ l`. -/
theorem isUnit_zmod_pow_fact_pred_iff {l i r : ℕ} [hp : Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hr : 1 ≤ r) : IsUnit ((Nat.factorial (i - 1) : ZMod (l ^ r))) ↔ i ≤ l := by
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hcop
    have hcop_l : Nat.Coprime (Nat.factorial (i - 1)) l :=
      hcop.coprime_dvd_right (dvd_pow_self l (by omega))
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, dvd_fact_pred_iff_lt hi] at hcop_l
    omega
  · intro hil
    exact coprime_fact_pred_prime_pow hi hil r

/-- The explicit unit in `(ℤ_[l])ˣ` representing `(i - 1)!` when `2 ≤ i` and `i ≤ l`. -/
noncomputable def padicIntFactorialUnit (l i : ℕ) [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : (ℤ_[l])ˣ :=
  (isUnit_padicInt_fact_pred hi hil).unit

/-- Coercing `padicIntFactorialUnit` back to `ℤ_[l]` recovers `(i - 1)!`. -/
@[scoped simp]
theorem coe_padicIntFactorialUnit (l i : ℕ) [Fact (Nat.Prime l)] (hi : 2 ≤ i) (hil : i ≤ l) :
    ((padicIntFactorialUnit l i hi hil : (ℤ_[l])ˣ) : ℤ_[l]) = Nat.factorial (i - 1) :=
  IsUnit.unit_spec (isUnit_padicInt_fact_pred hi hil)

/-- The explicit unit in `(ZMod (l ^ r))ˣ` representing `(i - 1)!` when `2 ≤ i` and `i ≤ l`. -/
noncomputable def zmodPowFactorialUnit (l i r : ℕ) [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hil : i ≤ l) : (ZMod (l ^ r))ˣ :=
  (isUnit_zmod_pow_fact_pred hi hil r).unit

/-- Coercing `zmodPowFactorialUnit` back to `ZMod (l ^ r)` recovers `(i - 1)!`. -/
@[scoped simp]
theorem coe_zmodPowFactorialUnit (l i r : ℕ) [Fact (Nat.Prime l)] (hi : 2 ≤ i) (hil : i ≤ l) :
    ((zmodPowFactorialUnit l i r hi hil : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) =
      Nat.factorial (i - 1) :=
  IsUnit.unit_spec (isUnit_zmod_pow_fact_pred hi hil r)

/-! ### 2. Legendre's Formula, Base-`l` Digits, and Sharp Small-Prime Bounds -/

/-- **Legendre's finite prime-power quotient formula**: whenever `m < l ^ b`, the `l`-adic
valuation of `m!` equals `∑ t ∈ Finset.Ico 1 b, m / l ^ t`. -/
theorem padicValNat_fact_eq_sum_Ico {l m b : ℕ} [Fact (Nat.Prime l)] (hmb : m < l ^ b) :
    padicValNat l (Nat.factorial m) = ∑ t ∈ Finset.Ico 1 b, m / l ^ t := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Nat.padicValNat_def]
  · rw [Nat.padicValNat_def]
    exact multiplicity_factorial (Nat.log_lt_of_lt_pow hm hmb)

/-- Truncated level-`h` Legendre recurrence:
`v_l(m!) = v_l(⌊m / l^h⌋!) + ∑_{k=0}^{h-1} ⌊m / l^{k+1}⌋`. -/
theorem padicValNat_fact_eq_add_sum (l m h : ℕ) [Fact (Nat.Prime l)] :
    padicValNat l (Nat.factorial m) =
      padicValNat l (Nat.factorial (m / l ^ h)) + ∑ k ∈ Finset.range h, m / l ^ (k + 1) := by
  simp only [Nat.padicValNat_def]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [ih, Finset.sum_range_succ, ← multiplicity_mul_div_factorial (m / l ^ h),
      multiplicity_factorial_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    ring

/-- Step recurrence for factorial valuation: `v_l((m + 1)!) = v_l(m!) + v_l(m + 1)`. -/
theorem padicValNat_factorial_succ (l m : ℕ) [Fact (Nat.Prime l)] :
    padicValNat l (Nat.factorial (m + 1)) =
      padicValNat l (Nat.factorial m) + padicValNat l (m + 1) := by
  rw [Nat.factorial_succ, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

/-- Monotonicity of prime factorial valuations: if `m ≤ n`, then `v_l(m!) ≤ v_l(n!)`. -/
theorem padicValNat_factorial_mono {l m n : ℕ} [Fact (Nat.Prime l)] (hmn : m ≤ n) :
    padicValNat l (Nat.factorial m) ≤ padicValNat l (Nat.factorial n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, padicValNat_factorial_succ]
    exact Nat.le_add_right_of_le ih

/-- Prime-multiple scaling identity: `v_l((l * k)!) = v_l(k!) + k`. -/
theorem padicValNat_fact_mul_prime (l k : ℕ) [Fact (Nat.Prime l)] :
    padicValNat l (Nat.factorial (l * k)) = padicValNat l (Nat.factorial k) + k := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact multiplicity_factorial_mul k

/-- Remainder invariance below `l`: if `r < l`, then `v_l((l * k + r)!) = v_l((l * k)!)`. -/
theorem padicValNat_fact_mul_add_lt {l k r : ℕ} [Fact (Nat.Prime l)] (hr : r < l) :
    padicValNat l (Nat.factorial (l * k + r)) = padicValNat l (Nat.factorial (l * k)) := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact multiplicity_factorial_mul_add k hr

/-- **Legendre's base-`l` digit sum identity**: `(l - 1) * v_l(m!) + s_l(m) = m`, where `s_l(m)`
is the sum of the base-`l` digits `(Nat.digits l m).sum`. -/
theorem mul_padicValNat_fact_add_digits (l m : ℕ) [hp : Fact (Nat.Prime l)] :
    (l - 1) * padicValNat l (Nat.factorial m) + (Nat.digits l m).sum = m := by
  rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le l m)

/-- Every positive integer `1 ≤ m` has base-`l` digit sum at least `1`. -/
theorem one_le_sum_digits_of_one_le {l m : ℕ} [hp : Fact (Nat.Prime l)] (hm : 1 ≤ m) :
    1 ≤ (Nat.digits l m).sum := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    rw [Nat.digits_eq_cons_digits_div hp.out.two_le (by omega : k ≠ 0), List.sum_cons]
    by_cases hmod : k % l = 0
    · have hdiv_pos : 1 ≤ k / l := by
        have hmul : l * (k / l) = k := by
          have h := Nat.div_add_mod k l
          omega
        rcases Nat.eq_zero_or_pos (k / l) with h0 | hpos
        · rw [h0, mul_zero] at hmul
          omega
        · exact hpos
      have hlt : k / l < k := Nat.div_lt_self (by omega) hp.out.one_lt
      have hrec := ih (k / l) hlt hdiv_pos
      omega
    · omega

/-- Soulé's upper-bound exponent `⌊(i - 2) / (l - 1)⌋` controlling `v_l((i - 1)!)`. -/
def souleValBound (l i : ℕ) : ℕ := (i - 2) / (l - 1)

/-- Unfolding formula for `souleValBound`. -/
@[scoped simp]
theorem souleValBound_def (l i : ℕ) : souleValBound l i = (i - 2) / (l - 1) := rfl

/-- Multiplicative Soulé inequality: for any prime `l` and weight `2 ≤ i`,
`(l - 1) * v_l((i - 1)!) ≤ i - 2`. -/
theorem mul_padicValNat_fact_pred_le {l i : ℕ} [Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    (l - 1) * padicValNat l (Nat.factorial (i - 1)) ≤ i - 2 := by
  have hident := mul_padicValNat_fact_add_digits l (i - 1)
  have hdig : 1 ≤ (Nat.digits l (i - 1)).sum := one_le_sum_digits_of_one_le (by omega)
  omega

/-- **Soulé–Legendre factorial valuation bound**: for every prime `l` and Borel–Soulé weight
`2 ≤ i`, `padicValNat l ((i - 1)!) ≤ (i - 2) / (l - 1)`. -/
theorem padicValNat_fact_pred_le_div {l i : ℕ} [hp : Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    padicValNat l (Nat.factorial (i - 1)) ≤ (i - 2) / (l - 1) := by
  have hl1 : 0 < l - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  rw [Nat.le_div_iff_mul_le hl1, mul_comm]
  exact mul_padicValNat_fact_pred_le hi

/-- Reformulation of the Soulé–Legendre bound in terms of `souleValBound l i`. -/
theorem padicValNat_fact_pred_le_bound {l i : ℕ} [Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    padicValNat l (Nat.factorial (i - 1)) ≤ souleValBound l i :=
  padicValNat_fact_pred_le_div hi

/-- **Uniform odd-prime half-weight bound**: for every odd prime `3 ≤ l` and every weight
`2 ≤ i` (covering both `l ≥ i` and `3 ≤ l ≤ i - 1`), `v_l((i - 1)!) ≤ (i - 2) / 2`. -/
theorem padicValNat_fact_pred_le_half {l i : ℕ} [Fact (Nat.Prime l)]
    (hl : 3 ≤ l) (hi : 2 ≤ i) :
    padicValNat l (Nat.factorial (i - 1)) ≤ (i - 2) / 2 := by
  refine le_trans (padicValNat_fact_pred_le_div hi) ?_
  exact Nat.div_le_div_left (by omega) (by omega)

/-- In the small-prime regime `3 ≤ l` and `l + 1 ≤ i`, the valuation `v_l((i - 1)!)` is strictly
positive and simultaneously bounded above by `(i - 2) / (l - 1)`. -/
theorem pos_and_le_padicValNat_small {l i : ℕ} [Fact (Nat.Prime l)]
    (hl : 3 ≤ l) (hli : l + 1 ≤ i) :
    1 ≤ padicValNat l (Nat.factorial (i - 1)) ∧
      padicValNat l (Nat.factorial (i - 1)) ≤ (i - 2) / (l - 1) ∧
      2 ≤ l - 1 := by
  have hi : 2 ≤ i := by omega
  refine ⟨?_, padicValNat_fact_pred_le_div hi, by omega⟩
  by_contra hlt
  have hzero : padicValNat l (Nat.factorial (i - 1)) = 0 := by omega
  have hil : i ≤ l := (padicValNat_fact_pred_zero_iff hi).mp hzero
  omega

/-- The base-`l` digit sum of any prime power `l ^ s` equals `1`. -/
theorem sum_digits_prime_pow (l s : ℕ) [hp : Fact (Nat.Prime l)] :
    (Nat.digits l (l ^ s)).sum = 1 := by
  have hl1 : 1 < l := hp.out.one_lt
  rw [← mul_one (l ^ s), Nat.digits_base_pow_mul hl1 Nat.one_pos,
    Nat.digits_of_lt l 1 one_ne_zero hl1]
  simp

/-- Helper characterizing numbers with base-`l` digit sum equal to `1` as powers `l ^ s`. -/
private theorem sum_digits_eq_one_iff_pow {l m : ℕ} (hl : 1 < l) :
    (Nat.digits l m).sum = 1 ↔ ∃ s : ℕ, m = l ^ s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.digits_zero, List.sum_nil]
      constructor
      · intro h01
        omega
      · rintro ⟨s, hs⟩
        exact absurd hs.symm (pow_ne_zero s (by omega))
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      rw [Nat.digits_def' hl hm_pos, List.sum_cons]
      constructor
      · intro hsum
        have hdiv_lt : m / l < m := Nat.div_lt_self hm_pos hl
        rcases eq_or_ne (m / l) 0 with hq0 | hq_ne
        · rw [hq0, Nat.digits_zero, List.sum_nil, add_zero] at hsum
          refine ⟨0, ?_⟩
          have hmod := Nat.div_add_mod m l
          rw [hq0, mul_zero, zero_add, hsum] at hmod
          rw [pow_zero]
          exact hmod.symm
        · have hq_pos : 0 < (Nat.digits l (m / l)).sum := by
            have hnil : Nat.digits l (m / l) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hq_ne
            exact List.sum_pos_iff_exists_pos_nat.mpr
              ⟨(Nat.digits l (m / l)).getLast hnil, List.getLast_mem hnil,
                Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero l hq_ne)⟩
          have hrem0 : m % l = 0 := by omega
          have hq1 : (Nat.digits l (m / l)).sum = 1 := by omega
          obtain ⟨s, hs⟩ := (ih (m / l) hdiv_lt).mp hq1
          refine ⟨s + 1, ?_⟩
          have hmod := Nat.div_add_mod m l
          rw [hs, hrem0, add_zero] at hmod
          rw [← hmod, pow_succ']
      · rintro ⟨s, rfl⟩
        have hpow : (Nat.digits l (l ^ s)).sum = 1 := by
          rw [← mul_one (l ^ s), Nat.digits_base_pow_mul hl Nat.one_pos,
            Nat.digits_of_lt l 1 one_ne_zero hl]
          simp
        rw [← List.sum_cons, ← Nat.digits_def' hl hm_pos]
        exact hpow

/-- Exact evaluation at prime powers: `v_l((l ^ s)!) = (l ^ s - 1) / (l - 1)`. -/
theorem padicValNat_fact_prime_pow (l s : ℕ) [hp : Fact (Nat.Prime l)] :
    padicValNat l (Nat.factorial (l ^ s)) = (l ^ s - 1) / (l - 1) := by
  have hident := mul_padicValNat_fact_add_digits l (l ^ s)
  rw [sum_digits_prime_pow l s] at hident
  have hl1 : 0 < l - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hmul : (l - 1) * padicValNat l (Nat.factorial (l ^ s)) = l ^ s - 1 := by omega
  rw [← hmul, Nat.mul_div_right _ hl1]

/-- **Prime-power sharpness of Soulé's bound**: when `i = l ^ s + 1` (so `i - 1 = l ^ s`),
`padicValNat l ((i - 1)!)` attains `(i - 2) / (l - 1) = souleValBound l i` with equality. -/
theorem padicValNat_fact_pred_eq_bound {l i s : ℕ} [Fact (Nat.Prime l)]
    (his : i = l ^ s + 1) :
    padicValNat l (Nat.factorial (i - 1)) = souleValBound l i := by
  subst his
  simp only [Nat.add_sub_cancel, souleValBound_def]
  have hsub : l ^ s + 1 - 2 = l ^ s - 1 := by omega
  rw [hsub]
  exact padicValNat_fact_prime_pow l s

/-- **Exact equality characterization**: for `2 ≤ i`, the multiplicative Soulé bound
`(l - 1) * v_l((i - 1)!) ≤ i - 2` holds with equality if and only if `i = l ^ s + 1` for some
`s : ℕ`. -/
theorem mul_padicValNat_fact_eq_iff {l i : ℕ} [hp : Fact (Nat.Prime l)] (hi : 2 ≤ i) :
    (l - 1) * padicValNat l (Nat.factorial (i - 1)) = i - 2 ↔ ∃ s : ℕ, i = l ^ s + 1 := by
  have hident := mul_padicValNat_fact_add_digits l (i - 1)
  have hiff : (l - 1) * padicValNat l (Nat.factorial (i - 1)) = i - 2 ↔
      (Nat.digits l (i - 1)).sum = 1 := by omega
  rw [hiff, sum_digits_eq_one_iff_pow hp.out.one_lt]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by omega⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, by omega⟩

/-- The `l`-free factor of `(i - 1)!`, obtained by dividing out `l ^ v_l((i - 1)!)`. -/
def factorialPrimeFreePart (l i : ℕ) : ℕ := (Nat.factorial (i - 1)).divMaxPow l

/-- Exact prime-power factorization
`(factorialPrimeFreePart l i) * l ^ v_l((i - 1)!) = (i - 1)!`. -/
theorem factorialPrimeFreePart_mul_pow (l i : ℕ) :
    factorialPrimeFreePart l i * l ^ padicValNat l (Nat.factorial (i - 1)) =
      Nat.factorial (i - 1) :=
  Nat.divMaxPow_mul_pow_padicValNat l (Nat.factorial (i - 1))

/-- For any prime `l` and weight `i`, `l` does not divide `factorialPrimeFreePart l i`. -/
theorem not_dvd_factorialPrimeFreePart {l : ℕ} [hp : Fact (Nat.Prime l)] (i : ℕ) :
    ¬ (l ∣ factorialPrimeFreePart l i) :=
  Nat.not_dvd_divMaxPow hp.out.one_lt (Nat.factorial_ne_zero (i - 1))

/-- `l` is coprime to `factorialPrimeFreePart l i`. -/
theorem coprime_factorialPrimeFreePart {l : ℕ} [hp : Fact (Nat.Prime l)] (i : ℕ) :
    Nat.Coprime l (factorialPrimeFreePart l i) :=
  hp.out.coprime_iff_not_dvd.mpr (not_dvd_factorialPrimeFreePart i)

/-- The `l`-free factor `factorialPrimeFreePart l i` is a unit in `ℤ_[l]` for every weight `i`. -/
theorem isUnit_padicInt_primeFreePart {l : ℕ} [Fact (Nat.Prime l)] (i : ℕ) :
    IsUnit ((factorialPrimeFreePart l i : ℤ_[l])) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact coprime_factorialPrimeFreePart i

/-- The `l`-free factor `factorialPrimeFreePart l i` is a unit in `ZMod (l ^ r)` at every level
`r : ℕ`. -/
theorem isUnit_zmod_pow_primeFreePart {l : ℕ} [Fact (Nat.Prime l)] (i r : ℕ) :
    IsUnit ((factorialPrimeFreePart l i : ZMod (l ^ r))) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
  exact (coprime_factorialPrimeFreePart i).pow_left r

/-! ### 3. Soulé Higher Chern Pairs and Unconditional Commutative-Ring Relations -/

/-- A pair of `R`-linear higher Chern maps `(cMap, chMap) : KMod →ₗ[R] CohMod` tagged with a
Borel–Soulé weight `weight : ℕ` (modeling `(c_{i,k}, ch_{i,k})` in weight `i = weight`). -/
structure ChernPair (R KMod CohMod : Type*) [CommRing R]
    [AddCommGroup KMod] [Module R KMod]
    [AddCommGroup CohMod] [Module R CohMod] where
  /-- Borel–Soulé weight `i` indexing the factorial `(i - 1)!` and sign `(-1) ^ (i - 1)`. -/
  weight : ℕ
  /-- Higher étale Chern class homomorphism `c_{i,k} : KMod →ₗ[R] CohMod`. -/
  cMap : KMod →ₗ[R] CohMod
  /-- Higher étale Chern character component `ch_{i,k} : KMod →ₗ[R] CohMod`. -/
  chMap : KMod →ₗ[R] CohMod

section CommRingRelations

variable {R KMod CohMod : Type*} [CommRing R]
  [AddCommGroup KMod] [Module R KMod] [AddCommGroup CohMod] [Module R CohMod]

/-- Predicate asserting that `P : ChernPair R KMod CohMod` has weight `2 ≤ P.weight` and obeys
`((P.weight - 1)! : R) • P.chMap = ((-1 : R) ^ (P.weight - 1)) • P.cMap`. -/
def IsSoulePair (P : ChernPair R KMod CohMod) : Prop :=
  2 ≤ P.weight ∧
    ((Nat.factorial (P.weight - 1) : R)) • P.chMap = ((-1 : R) ^ (P.weight - 1)) • P.cMap

/-- Unfolding characterization of `IsSoulePair`. -/
theorem isSoulePair_iff (P : ChernPair R KMod CohMod) :
    IsSoulePair P ↔
      2 ≤ P.weight ∧
        ((Nat.factorial (P.weight - 1) : R)) • P.chMap = ((-1 : R) ^ (P.weight - 1)) • P.cMap :=
  Iff.rfl

/-- Pointwise evaluation of Soulé's factorial relation on an element `x : KMod`. -/
theorem IsSoulePair.fact_smul_chMap {P : ChernPair R KMod CohMod}
    (hP : IsSoulePair P) (x : KMod) :
    ((Nat.factorial (P.weight - 1) : R)) • P.chMap x = ((-1 : R) ^ (P.weight - 1)) • P.cMap x := by
  simpa only [LinearMap.smul_apply] using LinearMap.congr_fun hP.2 x

/-- Since `((-1 : R) ^ m) ^ 2 = 1`, `cMap` is unconditionally an `R`-multiple of `chMap`. -/
theorem IsSoulePair.cMap_eq_smul_chMap {P : ChernPair R KMod CohMod} (hP : IsSoulePair P) :
    P.cMap = (((-1 : R) ^ (P.weight - 1)) * (Nat.factorial (P.weight - 1) : R)) • P.chMap := by
  ext x
  have hsign : (-1 : R) ^ (P.weight - 1) * (-1 : R) ^ (P.weight - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [LinearMap.smul_apply, mul_smul]
  rw [hP.fact_smul_chMap x, ← mul_smul, hsign, one_smul]

/-- Pointwise formula expressing `P.cMap x` as a scalar multiple of `P.chMap x`. -/
theorem IsSoulePair.cMap_apply_eq {P : ChernPair R KMod CohMod} (hP : IsSoulePair P) (x : KMod) :
    P.cMap x =
      (((-1 : R) ^ (P.weight - 1)) * (Nat.factorial (P.weight - 1) : R)) • P.chMap x := by
  simpa only [LinearMap.smul_apply] using LinearMap.congr_fun hP.cMap_eq_smul_chMap x

/-- Over any commutative ring `R`, `ker chMap` is unconditionally contained in `ker cMap`. -/
theorem ker_chMap_le_ker_cMap {P : ChernPair R KMod CohMod} (hP : IsSoulePair P) :
    LinearMap.ker P.chMap ≤ LinearMap.ker P.cMap := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hP.cMap_apply_eq x, hx, smul_zero]

/-- Over any commutative ring `R`, `range cMap` is unconditionally contained in `range chMap`. -/
theorem range_cMap_le_range_chMap {P : ChernPair R KMod CohMod} (hP : IsSoulePair P) :
    LinearMap.range P.cMap ≤ LinearMap.range P.chMap := by
  rintro y ⟨x, rfl⟩
  refine ⟨(((-1 : R) ^ (P.weight - 1)) * (Nat.factorial (P.weight - 1) : R)) • x, ?_⟩
  rw [map_smul, ← hP.cMap_apply_eq x]

/-- Canonical surjective cokernel projection `(CohMod ⧸ range cMap) →ₗ[R] (CohMod ⧸ range chMap)`
induced by the unconditional inclusion `range cMap ≤ range chMap`. -/
def cokernelComparisonMap (P : ChernPair R KMod CohMod) (hP : IsSoulePair P) :
    (CohMod ⧸ LinearMap.range P.cMap) →ₗ[R] (CohMod ⧸ LinearMap.range P.chMap) :=
  (LinearMap.range P.cMap).liftQ (LinearMap.range P.chMap).mkQ (by
    rw [Submodule.ker_mkQ]
    exact range_cMap_le_range_chMap hP)

/-- Action of `cokernelComparisonMap` on a quotient class `Submodule.Quotient.mk y`. -/
@[scoped simp]
theorem cokernelComparisonMap_mk (P : ChernPair R KMod CohMod) (hP : IsSoulePair P) (y : CohMod) :
    cokernelComparisonMap P hP (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

/-- `cokernelComparisonMap P hP` is surjective over every commutative ring `R`. -/
theorem surjective_cokernelComparison (P : ChernPair R KMod CohMod) (hP : IsSoulePair P) :
    Function.Surjective (cokernelComparisonMap P hP) := by
  rintro ⟨y⟩
  exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- The unit `((-1) ^ (i - 1)) * ((i - 1)!)⁻¹` in `Rˣ` scaling `cMap` to `chMap` whenever
`((i - 1)! : R)` is invertible in `R`. -/
noncomputable def souleComparisonUnit {i : ℕ} (hu : IsUnit ((Nat.factorial (i - 1) : R))) : Rˣ :=
  (Units.mkOfMulEqOne ((-1 : R) ^ (i - 1)) ((-1 : R) ^ (i - 1))
    (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])) * hu.unit⁻¹

/-- Coercion of `souleComparisonUnit hu` satisfies `((i - 1)! : R) * souleComparisonUnit hu =
(-1) ^ (i - 1)`. -/
theorem mul_coe_souleComparisonUnit {i : ℕ} (hu : IsUnit ((Nat.factorial (i - 1) : R))) :
    ((Nat.factorial (i - 1) : R)) * (souleComparisonUnit hu : R) = (-1 : R) ^ (i - 1) := by
  unfold souleComparisonUnit
  rw [Units.val_mul]
  have hval : ((Units.mkOfMulEqOne ((-1 : R) ^ (i - 1)) ((-1 : R) ^ (i - 1))
      (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]) : Rˣ) : R) = (-1 : R) ^ (i - 1) := rfl
  rw [hval, mul_left_comm, IsUnit.mul_val_inv hu, mul_one]

/-- When `((P.weight - 1)! : R)` is a unit in `R`, `P.chMap` is the unit scalar multiple
`(souleComparisonUnit hu : R) • P.cMap`. -/
theorem chMap_eq_comparisonUnit_smul {P : ChernPair R KMod CohMod} (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) :
    P.chMap = (souleComparisonUnit hu : R) • P.cMap := by
  ext x
  simp only [LinearMap.smul_apply]
  have h1 : (↑hu.unit⁻¹ : R) • (((Nat.factorial (P.weight - 1) : R)) • P.chMap x) =
      P.chMap x := by
    rw [← mul_smul, IsUnit.val_inv_mul hu, one_smul]
  rw [← h1, hP.fact_smul_chMap x, ← mul_smul]
  congr 1
  unfold souleComparisonUnit
  rw [Units.val_mul, mul_comm]
  rfl

/-- General unit-scalar kernel coincidence: if `((P.weight - 1)! : R)` is a unit in `R`, then
`ker P.chMap = ker P.cMap`. -/
theorem ker_chMap_eq_ker_cMap_isUnit {P : ChernPair R KMod CohMod} (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) :
    LinearMap.ker P.chMap = LinearMap.ker P.cMap := by
  refine le_antisymm (ker_chMap_le_ker_cMap hP) ?_
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [chMap_eq_comparisonUnit_smul hP hu, LinearMap.smul_apply, hx, smul_zero]

/-- General unit-scalar image coincidence: if `((P.weight - 1)! : R)` is a unit in `R`, then
`range P.chMap = range P.cMap`. -/
theorem range_chMap_eq_range_isUnit {P : ChernPair R KMod CohMod} (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) :
    LinearMap.range P.chMap = LinearMap.range P.cMap := by
  refine le_antisymm ?_ (range_cMap_le_range_chMap hP)
  rintro y ⟨x, rfl⟩
  refine ⟨(souleComparisonUnit hu : R) • x, ?_⟩
  rw [map_smul, chMap_eq_comparisonUnit_smul hP hu, LinearMap.smul_apply]

/-- Canonical `R`-linear isomorphism between cokernels `(CohMod ⧸ range chMap)` and
`(CohMod ⧸ range cMap)` whenever `((P.weight - 1)! : R)` is a unit in `R`. -/
noncomputable def cokernelEquivOfIsUnit (P : ChernPair R KMod CohMod) (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) :
    (CohMod ⧸ LinearMap.range P.chMap) ≃ₗ[R] (CohMod ⧸ LinearMap.range P.cMap) :=
  Submodule.quotEquivOfEq (LinearMap.range P.chMap) (LinearMap.range P.cMap)
    (range_chMap_eq_range_isUnit hP hu)

/-- `cokernelEquivOfIsUnit` acts as the identity on representatives `Submodule.Quotient.mk y`. -/
@[scoped simp]
theorem cokernelEquivOfIsUnit_mk (P : ChernPair R KMod CohMod) (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) (y : CohMod) :
    cokernelEquivOfIsUnit P hP hu (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

/-- Inverse action of `cokernelEquivOfIsUnit` on `Submodule.Quotient.mk y`. -/
@[scoped simp]
theorem cokernelEquivOfIsUnit_symm_mk (P : ChernPair R KMod CohMod) (hP : IsSoulePair P)
    (hu : IsUnit ((Nat.factorial (P.weight - 1) : R))) (y : CohMod) :
    (cokernelEquivOfIsUnit P hP hu).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
  rfl

/-- The submodule of `ker P.cMap` consisting of elements also lying in `ker P.chMap`, whose
quotient `(ker P.cMap) ⧸ kerDiscrepancySubmodule P` measures `ker c_{i,k} / ker ch_{i,k}`. -/
def kerDiscrepancySubmodule (P : ChernPair R KMod CohMod) : Submodule R (LinearMap.ker P.cMap) :=
  (LinearMap.ker P.chMap).comap (LinearMap.ker P.cMap).subtype

/-- Membership characterization for `kerDiscrepancySubmodule P`. -/
@[scoped simp]
theorem mem_kerDiscrepancy_iff (P : ChernPair R KMod CohMod) (x : LinearMap.ker P.cMap) :
    x ∈ kerDiscrepancySubmodule P ↔ (x : KMod) ∈ LinearMap.ker P.chMap := Iff.rfl

/-- General prime-power annihilation identity over any commutative ring `R` in which
`factorialPrimeFreePart l P.weight` maps to a unit: `(l : R) ^ v_l((i - 1)!) • P.chMap`
is a scalar multiple of `P.cMap`. -/
theorem pow_padicVal_smul_chMap_eq {P : ChernPair R KMod CohMod} (hP : IsSoulePair P) (l : ℕ)
    (hu : IsUnit ((factorialPrimeFreePart l P.weight : R))) (x : KMod) :
    ((l : R) ^ padicValNat l (Nat.factorial (P.weight - 1))) • P.chMap x =
      ((↑hu.unit⁻¹ : R) * ((-1 : R) ^ (P.weight - 1))) • P.cMap x := by
  have hfac : ((factorialPrimeFreePart l P.weight : R)) *
      ((l : R) ^ padicValNat l (Nat.factorial (P.weight - 1))) =
      (Nat.factorial (P.weight - 1) : R) := by
    have hnat := congrArg (Nat.cast (R := R)) (factorialPrimeFreePart_mul_pow l P.weight)
    simpa only [Nat.cast_mul, Nat.cast_pow] using hnat
  calc
    ((l : R) ^ padicValNat l (Nat.factorial (P.weight - 1))) • P.chMap x
        = ((↑hu.unit⁻¹ : R) * (factorialPrimeFreePart l P.weight : R)) •
            (((l : R) ^ padicValNat l (Nat.factorial (P.weight - 1))) • P.chMap x) := by
          rw [IsUnit.val_inv_mul hu, one_smul]
    _ = (↑hu.unit⁻¹ : R) •
          (((factorialPrimeFreePart l P.weight : R) *
            ((l : R) ^ padicValNat l (Nat.factorial (P.weight - 1)))) • P.chMap x) := by
          rw [mul_smul, mul_smul]
    _ = (↑hu.unit⁻¹ : R) • (((Nat.factorial (P.weight - 1) : R)) • P.chMap x) := by
          rw [hfac]
    _ = ((↑hu.unit⁻¹ : R) * ((-1 : R) ^ (P.weight - 1))) • P.cMap x := by
          rw [hP.fact_smul_chMap x, mul_smul]

end CommRingRelations

/-! ### 4. Integral `ℤ_[l]` and Finite-Level `ZMod (l ^ r)` Equivalence (`i ≤ l`) -/

section LargePrimeEquivalence

variable {l : ℕ} [Fact (Nat.Prime l)] {KMod CohMod : Type*} [AddCommGroup KMod]
  [AddCommGroup CohMod]

section PadicIntLargePrime

variable [Module ℤ_[l] KMod] [Module ℤ_[l] CohMod]

/-- Over `ℤ_[l]`, if `P` is a Soulé pair with `P.weight ≤ l`, then `P.chMap` and `P.cMap`
differ by a unit scalar in `(ℤ_[l])ˣ`. -/
theorem exists_unit_padicInt_chMap_eq
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P) (hil : P.weight ≤ l) :
    ∃ u : (ℤ_[l])ˣ, P.chMap = (u : ℤ_[l]) • P.cMap ∧ P.cMap = (↑u⁻¹ : ℤ_[l]) • P.chMap := by
  have hu := isUnit_padicInt_fact_pred hP.1 hil
  refine ⟨souleComparisonUnit hu, chMap_eq_comparisonUnit_smul hP hu, ?_⟩
  ext x
  rw [chMap_eq_comparisonUnit_smul hP hu, LinearMap.smul_apply, LinearMap.smul_apply,
    ← mul_smul, Units.inv_mul, one_smul]

/-- **Integral `ℤ_[l]` kernel coincidence (`i ≤ l`)**: for any `ℤ_[l]`-Soulé pair `P` with
`P.weight ≤ l`, `ker P.chMap = ker P.cMap`. -/
theorem ker_chMap_eq_ker_cMap_padicInt {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    (hil : P.weight ≤ l) : LinearMap.ker P.chMap = LinearMap.ker P.cMap :=
  ker_chMap_eq_ker_cMap_isUnit hP (isUnit_padicInt_fact_pred hP.1 hil)

/-- **Integral `ℤ_[l]` image coincidence (`i ≤ l`)**: for any `ℤ_[l]`-Soulé pair `P` with
`P.weight ≤ l`, `range P.chMap = range P.cMap`. -/
theorem range_chMap_eq_padicInt {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    (hil : P.weight ≤ l) : LinearMap.range P.chMap = LinearMap.range P.cMap :=
  range_chMap_eq_range_isUnit hP (isUnit_padicInt_fact_pred hP.1 hil)

/-- **Integral `ℤ_[l]` cokernel isomorphism (`i ≤ l`)**: canonical `ℤ_[l]`-linear isomorphism
`(CohMod ⧸ range P.chMap) ≃ₗ[ℤ_[l]] (CohMod ⧸ range P.cMap)` when `P.weight ≤ l`. -/
noncomputable def padicIntCokernelEquiv (P : ChernPair ℤ_[l] KMod CohMod) (hP : IsSoulePair P)
    (hil : P.weight ≤ l) : (CohMod ⧸ LinearMap.range P.chMap) ≃ₗ[ℤ_[l]]
      (CohMod ⧸ LinearMap.range P.cMap) :=
  cokernelEquivOfIsUnit P hP (isUnit_padicInt_fact_pred hP.1 hil)

/-- Evaluation of `padicIntCokernelEquiv` on quotient classes. -/
@[scoped simp]
theorem padicIntCokernelEquiv_mk (P : ChernPair ℤ_[l] KMod CohMod) (hP : IsSoulePair P)
    (hil : P.weight ≤ l) (y : CohMod) :
    padicIntCokernelEquiv P hP hil (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

/-- Inverse evaluation of `padicIntCokernelEquiv` on quotient classes, coinciding with
`cokernelComparisonMap P hP`. -/
theorem padicIntCokernelEquiv_symm_eq (P : ChernPair ℤ_[l] KMod CohMod)
    (hP : IsSoulePair P) (hil : P.weight ≤ l) :
    (padicIntCokernelEquiv P hP hil).symm.toLinearMap = cokernelComparisonMap P hP :=
  Submodule.linearMap_qext _ rfl

end PadicIntLargePrime

section ZModPowLargePrime

variable {r : ℕ} [Module (ZMod (l ^ r)) KMod] [Module (ZMod (l ^ r)) CohMod]

/-- **Finite-level `ZMod (l ^ r)` kernel and image coincidence (`i ≤ l`)**: at every torsion
level `r : ℕ`, `ker P.chMap = ker P.cMap` and `range P.chMap = range P.cMap`. -/
theorem ker_and_range_eq_zmod_pow {P : ChernPair (ZMod (l ^ r)) KMod CohMod} (hP : IsSoulePair P)
    (hil : P.weight ≤ l) : LinearMap.ker P.chMap = LinearMap.ker P.cMap ∧
      LinearMap.range P.chMap = LinearMap.range P.cMap :=
  ⟨ker_chMap_eq_ker_cMap_isUnit hP (isUnit_zmod_pow_fact_pred hP.1 hil r),
    range_chMap_eq_range_isUnit hP (isUnit_zmod_pow_fact_pred hP.1 hil r)⟩

/-- **Finite-level `ZMod (l ^ r)` cokernel isomorphism (`i ≤ l`)**: canonical
`ZMod (l ^ r)`-linear equivalence `(CohMod ⧸ range P.chMap) ≃ₗ[ZMod (l ^ r)]
(CohMod ⧸ range P.cMap)`. -/
noncomputable def zmodPowCokernelEquiv (P : ChernPair (ZMod (l ^ r)) KMod CohMod)
    (hP : IsSoulePair P) (hil : P.weight ≤ l) :
    (CohMod ⧸ LinearMap.range P.chMap) ≃ₗ[ZMod (l ^ r)] (CohMod ⧸ LinearMap.range P.cMap) :=
  cokernelEquivOfIsUnit P hP (isUnit_zmod_pow_fact_pred hP.1 hil r)

/-- Evaluation of `zmodPowCokernelEquiv` on quotient classes. -/
@[scoped simp]
theorem zmodPowCokernelEquiv_mk (P : ChernPair (ZMod (l ^ r)) KMod CohMod) (hP : IsSoulePair P)
    (hil : P.weight ≤ l) (y : CohMod) :
    zmodPowCokernelEquiv P hP hil (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

end ZModPowLargePrime

end LargePrimeEquivalence

/-! ### 5. Small-Prime Bounded `l ^ v`-Torsion and Universal `ℚ_[l]` Coincidence -/

section SmallPrimeTorsion

variable {l : ℕ} [Fact (Nat.Prime l)] {KMod CohMod : Type*}
  [AddCommGroup KMod] [Module ℤ_[l] KMod] [AddCommGroup CohMod] [Module ℤ_[l] CohMod]

/-- **Exact `l ^ v_l((i - 1)!)` kernel annihilation over `ℤ_[l]`**: for any `ℤ_[l]`-Soulé pair
`P` and any `x ∈ ker P.cMap`, `((l : ℤ_[l]) ^ v_l((P.weight - 1)!)) • x ∈ ker P.chMap`. -/
theorem pow_padicVal_smul_mem_ker
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    {x : KMod} (hx : x ∈ LinearMap.ker P.cMap) :
    ((l : ℤ_[l]) ^ padicValNat l (Nat.factorial (P.weight - 1))) • x ∈
      LinearMap.ker P.chMap := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [map_smul, pow_padicVal_smul_chMap_eq hP l
    (isUnit_padicInt_primeFreePart P.weight) x, hx, smul_zero]

/-- **Soulé bound `l ^ ⌊(i - 2)/(l - 1)⌋` kernel annihilation over `ℤ_[l]`**: for every prime `l`
and every `ℤ_[l]`-Soulé pair `P`, `((l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1)))` sends `ker P.cMap`
into `ker P.chMap`. -/
theorem pow_souleBound_smul_mem_ker
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    {x : KMod} (hx : x ∈ LinearMap.ker P.cMap) :
    ((l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1))) • x ∈ LinearMap.ker P.chMap := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (padicValNat_fact_pred_le_div (l := l) hP.1)
  rw [hd, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ ((l : ℤ_[l]) ^ d) (pow_padicVal_smul_mem_ker hP hx)

/-- **Uniform odd-prime `l ^ ⌊(i - 2)/2⌋` kernel annihilation over `ℤ_[l]`**: for every odd prime
`3 ≤ l` and `ℤ_[l]`-Soulé pair `P`, `((l : ℤ_[l]) ^ ((P.weight - 2) / 2))` sends `ker P.cMap`
into `ker P.chMap`. -/
theorem pow_halfBound_smul_mem_ker_odd (hl : 3 ≤ l)
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    {x : KMod} (hx : x ∈ LinearMap.ker P.cMap) :
    ((l : ℤ_[l]) ^ ((P.weight - 2) / 2)) • x ∈ LinearMap.ker P.chMap := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (padicValNat_fact_pred_le_half hl hP.1)
  rw [hd, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ ((l : ℤ_[l]) ^ d) (pow_padicVal_smul_mem_ker hP hx)

/-- Every class in `(ker P.cMap) ⧸ kerDiscrepancySubmodule P` over `ℤ_[l]` is annihilated by
`(l : ℤ_[l]) ^ v_l((P.weight - 1)!)` and by `(l : ℤ_[l]) ^ souleValBound l P.weight`. -/
theorem pow_smul_kerDiscrepancy_zero
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    (q : (LinearMap.ker P.cMap) ⧸ kerDiscrepancySubmodule P) :
    ((l : ℤ_[l]) ^ padicValNat l (Nat.factorial (P.weight - 1))) • q = 0 ∧
      ((l : ℤ_[l]) ^ souleValBound l P.weight) • q = 0 := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  constructor
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_kerDiscrepancy_iff, Submodule.coe_smul]
    exact pow_padicVal_smul_mem_ker hP x.2
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_kerDiscrepancy_iff, Submodule.coe_smul, souleValBound_def]
    exact pow_souleBound_smul_mem_ker hP x.2

/-- **Bounded `l ^ v` image and cokernel annihilation over `ℤ_[l]`**: for every
`y ∈ range P.chMap`, both `(l : ℤ_[l]) ^ v_l((P.weight - 1)!) • y` and
`(l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1)) • y` belong to `range P.cMap`. -/
theorem pow_smul_mem_range_cMap
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    {y : CohMod} (hy : y ∈ LinearMap.range P.chMap) :
    ((l : ℤ_[l]) ^ padicValNat l (Nat.factorial (P.weight - 1))) • y ∈
        LinearMap.range P.cMap ∧
      ((l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1))) • y ∈ LinearMap.range P.cMap := by
  rcases hy with ⟨x, rfl⟩
  have hu := isUnit_padicInt_primeFreePart (l := l) P.weight
  have hv : ((l : ℤ_[l]) ^ padicValNat l (Nat.factorial (P.weight - 1))) • P.chMap x ∈
      LinearMap.range P.cMap := by
    rw [pow_padicVal_smul_chMap_eq hP l hu x]
    exact ⟨((↑hu.unit⁻¹ : ℤ_[l]) * ((-1 : ℤ_[l]) ^ (P.weight - 1))) • x, map_smul _ _ _⟩
  refine ⟨hv, ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (padicValNat_fact_pred_le_div (l := l) hP.1)
  rw [hd, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem (LinearMap.range P.cMap) ((l : ℤ_[l]) ^ d) hv

/-- Every element in `ker (cokernelComparisonMap P hP)` over `ℤ_[l]` is annihilated by
`(l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1))`. -/
theorem pow_souleBound_smul_ker_coker
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P)
    {z : CohMod ⧸ LinearMap.range P.cMap}
    (hz : z ∈ LinearMap.ker (cokernelComparisonMap P hP)) :
    ((l : ℤ_[l]) ^ ((P.weight - 2) / (l - 1))) • z = 0 := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨y, rfl⟩
  rw [LinearMap.mem_ker, cokernelComparisonMap_mk, Submodule.Quotient.mk_eq_zero] at hz
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact (pow_smul_mem_range_cMap hP hz).2

/-- **Torsion-free integral kernel coincidence for all primes**: if `CohMod` is a torsion-free
`ℤ_[l]`-module (`[Module.IsTorsionFree ℤ_[l] CohMod]`), then `ker P.chMap = ker P.cMap` holds
for ALL primes `l` and ALL weights `2 ≤ P.weight` (even when `l < P.weight`). -/
theorem ker_eq_of_isTorsionFree [Module.IsTorsionFree ℤ_[l] CohMod]
    {P : ChernPair ℤ_[l] KMod CohMod} (hP : IsSoulePair P) :
    LinearMap.ker P.chMap = LinearMap.ker P.cMap := by
  refine le_antisymm (ker_chMap_le_ker_cMap hP) ?_
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hsmul : ((Nat.factorial (P.weight - 1) : ℤ_[l])) • P.chMap x = 0 := by
    rw [hP.fact_smul_chMap x, hx, smul_zero]
  have hne : ((Nat.factorial (P.weight - 1) : ℤ_[l])) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (P.weight - 1))
  rcases smul_eq_zero.mp hsmul with h0 | hch0
  · exact False.elim (hne h0)
  · exact hch0

end SmallPrimeTorsion

/-- Finite-level small-prime torsion control over `ZMod (l ^ r)`: `(l : ZMod (l ^ r)) ^ v`
sends `ker P.cMap` into `ker P.chMap` and `range P.chMap` into `range P.cMap`. -/
theorem pow_padicVal_smul_zmod_pow {l r : ℕ} [Fact (Nat.Prime l)]
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    {P : ChernPair (ZMod (l ^ r)) KMod CohMod} (hP : IsSoulePair P) :
    (∀ x ∈ LinearMap.ker P.cMap,
        ((l : ZMod (l ^ r)) ^ padicValNat l (Nat.factorial (P.weight - 1))) • x ∈
          LinearMap.ker P.chMap) ∧
      (∀ y ∈ LinearMap.range P.chMap,
        ((l : ZMod (l ^ r)) ^ padicValNat l (Nat.factorial (P.weight - 1))) • y ∈
          LinearMap.range P.cMap) := by
  have hu := isUnit_zmod_pow_primeFreePart (l := l) P.weight r
  constructor
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [map_smul, pow_padicVal_smul_chMap_eq hP l hu x, hx, smul_zero]
  · rintro y ⟨x, rfl⟩
    rw [pow_padicVal_smul_chMap_eq hP l hu x]
    exact ⟨((↑hu.unit⁻¹ : ZMod (l ^ r)) * ((-1 : ZMod (l ^ r)) ^ (P.weight - 1))) • x,
      map_smul _ _ _⟩

section RationalFieldCoincidence

variable {Ql KQl CohQl : Type*} [Field Ql] [CharZero Ql]
  [AddCommGroup KQl] [Module Ql KQl] [AddCommGroup CohQl] [Module Ql CohQl]

/-- Over any field `Ql` of characteristic zero (`[Field Ql] [CharZero Ql]`), `(i - 1)!` is
non-zero and hence a unit in `Ql` for every Borel–Soulé weight `2 ≤ i`. -/
theorem isUnit_field_factorial_pred {i : ℕ} (hi : 2 ≤ i) :
    IsUnit ((Nat.factorial (i - 1) : Ql)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i - 1 = m + 1 := ⟨i - 2, by omega⟩
  rw [hm]
  exact Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))

/-- Explicit division formula over any characteristic-zero field `[Field Ql] [CharZero Ql]`:
`P.chMap = (((-1 : Ql) ^ (P.weight - 1)) / ((P.weight - 1)! : Ql)) • P.cMap`. -/
theorem chMap_eq_div_smul_field {P : ChernPair Ql KQl CohQl} (hP : IsSoulePair P) :
    P.chMap =
      (((-1 : Ql) ^ (P.weight - 1)) / (Nat.factorial (P.weight - 1) : Ql)) • P.cMap := by
  have hne : ((Nat.factorial (P.weight - 1) : Ql)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (P.weight - 1))
  ext x
  simp only [LinearMap.smul_apply, div_eq_inv_mul]
  rw [mul_smul, ← hP.fact_smul_chMap x, inv_smul_smul₀ hne]

/-- **Universal characteristic-zero rational coincidence**: over any field `Ql` with
`[CharZero Ql]`, every Soulé pair `P` has `ker P.chMap = ker P.cMap` and
`range P.chMap = range P.cMap` unconditionally in weight `2 ≤ P.weight`. -/
theorem ker_and_range_eq_field {P : ChernPair Ql KQl CohQl} (hP : IsSoulePair P) :
    LinearMap.ker P.chMap = LinearMap.ker P.cMap ∧
      LinearMap.range P.chMap = LinearMap.range P.cMap :=
  ⟨ker_chMap_eq_ker_cMap_isUnit hP (isUnit_field_factorial_pred hP.1),
    range_chMap_eq_range_isUnit hP (isUnit_field_factorial_pred hP.1)⟩

/-- Canonical `Ql`-linear isomorphism `(CohQl ⧸ range P.chMap) ≃ₗ[Ql] (CohQl ⧸ range P.cMap)`
over any characteristic-zero field `[Field Ql] [CharZero Ql]`. -/
noncomputable def rationalCokernelEquiv (P : ChernPair Ql KQl CohQl) (hP : IsSoulePair P) :
    (CohQl ⧸ LinearMap.range P.chMap) ≃ₗ[Ql] (CohQl ⧸ LinearMap.range P.cMap) :=
  cokernelEquivOfIsUnit P hP (isUnit_field_factorial_pred hP.1)

/-- Action of `rationalCokernelEquiv` on quotient classes. -/
@[scoped simp]
theorem rationalCokernelEquiv_mk (P : ChernPair Ql KQl CohQl) (hP : IsSoulePair P) (y : CohQl) :
    rationalCokernelEquiv P hP (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

end RationalFieldCoincidence

section PadicFieldCoincidence

variable {l : ℕ} [Fact (Nat.Prime l)] {KQl CohQl : Type*}
  [AddCommGroup KQl] [Module ℚ_[l] KQl] [AddCommGroup CohQl] [Module ℚ_[l] CohQl]

/-- Over `ℚ_[l]` (`Padic l`), `(i - 1)!` is a unit for every prime `l` (including all odd primes
`3 ≤ l`) and every Borel–Soulé weight `2 ≤ i`. -/
theorem isUnit_padic_factorial_pred {i : ℕ} (hi : 2 ≤ i) :
    IsUnit ((Nat.factorial (i - 1) : ℚ_[l])) :=
  isUnit_field_factorial_pred hi

/-- **Exact `ℚ_[l]` kernel and image coincidence across ALL odd primes `3 ≤ l` and weights
`2 ≤ i`**: `ker P.chMap = ker P.cMap` and `range P.chMap = range P.cMap`. -/
theorem ker_and_range_eq_padic_odd (hl : 3 ≤ l) {P : ChernPair ℚ_[l] KQl CohQl}
    (hP : IsSoulePair P) : LinearMap.ker P.chMap = LinearMap.ker P.cMap ∧
      LinearMap.range P.chMap = LinearMap.range P.cMap ∧ 3 ≤ l :=
  ⟨(ker_and_range_eq_field hP).1, (ker_and_range_eq_field hP).2, hl⟩

/-- **Canonical `ℚ_[l]` cokernel `LinearEquiv` across all primes `l` and weights `2 ≤ i`**:
`(CohQl ⧸ range P.chMap) ≃ₗ[ℚ_[l]] (CohQl ⧸ range P.cMap)`. -/
noncomputable def padicCokernelEquiv (P : ChernPair ℚ_[l] KQl CohQl) (hP : IsSoulePair P) :
    (CohQl ⧸ LinearMap.range P.chMap) ≃ₗ[ℚ_[l]] (CohQl ⧸ LinearMap.range P.cMap) :=
  rationalCokernelEquiv P hP

/-- Action of `padicCokernelEquiv` on quotient classes. -/
@[scoped simp]
theorem padicCokernelEquiv_mk (P : ChernPair ℚ_[l] KQl CohQl) (hP : IsSoulePair P) (y : CohQl) :
    padicCokernelEquiv P hP (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

end PadicFieldCoincidence

/-- Carrier packaging an integral `R`-module Chern pair (`intPair`), its rationalized `Ql`-space
Chern pair (`ratPair`), and the canonical `R`-linear base-change maps `toRatK` and `toRatCoh`. -/
structure RationalizedChernPair (R Ql KInt CohInt KRat CohRat : Type*)
    [CommRing R] [Field Ql] [Algebra R Ql]
    [AddCommGroup KInt] [Module R KInt] [AddCommGroup CohInt] [Module R CohInt]
    [AddCommGroup KRat] [Module Ql KRat] [Module R KRat] [IsScalarTower R Ql KRat]
    [AddCommGroup CohRat] [Module Ql CohRat] [Module R CohRat]
    [IsScalarTower R Ql CohRat] where
  /-- Integral Chern pair `(c_{i,k}^{\mathrm{int}}, ch_{i,k}^{\mathrm{int}})` over `R`. -/
  intPair : ChernPair R KInt CohInt
  /-- Rationalized Chern pair `(c_{i,k}^{Ql}, ch_{i,k}^{Ql})` over `Ql`. -/
  ratPair : ChernPair Ql KRat CohRat
  /-- Rationalizing `R`-linear map on `K`-groups `KInt →ₗ[R] KRat`. -/
  toRatK : KInt →ₗ[R] KRat
  /-- Rationalizing `R`-linear map on cohomology `CohInt →ₗ[R] CohRat`. -/
  toRatCoh : CohInt →ₗ[R] CohRat

section RationalizedComparison

variable {R Ql KInt CohInt KRat CohRat : Type*}
  [CommRing R] [Field Ql] [Algebra R Ql]
  [AddCommGroup KInt] [Module R KInt] [AddCommGroup CohInt] [Module R CohInt]
  [AddCommGroup KRat] [Module Ql KRat] [Module R KRat] [IsScalarTower R Ql KRat]
  [AddCommGroup CohRat] [Module Ql CohRat] [Module R CohRat] [IsScalarTower R Ql CohRat]

/-- Compatibility predicate for `RationalizedChernPair`: both `intPair` and `ratPair` are Soulé
pairs of equal weight, and `toRatK`, `toRatCoh` intertwine both `cMap` and `chMap`. -/
def IsCompatibleRationalization (D : RationalizedChernPair R Ql KInt CohInt KRat CohRat) : Prop :=
  IsSoulePair D.intPair ∧ IsSoulePair D.ratPair ∧ D.ratPair.weight = D.intPair.weight ∧
    (∀ x : KInt, D.ratPair.cMap (D.toRatK x) = D.toRatCoh (D.intPair.cMap x)) ∧
    (∀ x : KInt, D.ratPair.chMap (D.toRatK x) = D.toRatCoh (D.intPair.chMap x))

/-- Under `[CharZero Ql]`, every element of the integral Chern-class kernel `ker D.intPair.cMap`
maps into the rational Chern-character kernel `ker D.ratPair.chMap`, even at small primes where
`(i - 1)!` is not integrally invertible. -/
theorem toRatK_mem_ker_rat_chMap [CharZero Ql]
    {D : RationalizedChernPair R Ql KInt CohInt KRat CohRat}
    (hD : IsCompatibleRationalization D) {x : KInt} (hx : x ∈ LinearMap.ker D.intPair.cMap) :
    D.toRatK x ∈ LinearMap.ker D.ratPair.chMap := by
  rw [(ker_and_range_eq_field hD.2.1).1, LinearMap.mem_ker, hD.2.2.2.1 x]
  rw [LinearMap.mem_ker] at hx
  rw [hx, map_zero]

/-- If `[CharZero Ql]` and the cohomology rationalization map `D.toRatCoh` is injective, then
the integral kernels `ker D.intPair.chMap` and `ker D.intPair.cMap` coincide unconditionally. -/
theorem ker_intPair_eq_of_injective [CharZero Ql]
    {D : RationalizedChernPair R Ql KInt CohInt KRat CohRat}
    (hD : IsCompatibleRationalization D) (hinj : Function.Injective D.toRatCoh) :
    LinearMap.ker D.intPair.chMap = LinearMap.ker D.intPair.cMap := by
  refine le_antisymm (ker_chMap_le_ker_cMap hD.1) ?_
  intro x hx
  have hrat : D.toRatK x ∈ LinearMap.ker D.ratPair.chMap := toRatK_mem_ker_rat_chMap hD hx
  rw [LinearMap.mem_ker, hD.2.2.2.2 x] at hrat
  rw [LinearMap.mem_ker]
  exact hinj (by rw [hrat, map_zero])

end RationalizedComparison

/-! ### 6. Sharpness Counterexamples (`l = 3 < i = 4`) and Multi-Component Ground Producers -/

/-- Scoped `Fact (Nat.Prime 3)` instance for concrete `3`-adic ground constructions. -/
scoped instance instFactThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Scoped `Fact (Nat.Prime 5)` instance for concrete `5`-adic ground constructions. -/
scoped instance instFactFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **Sharpness of `i ≤ l` over `ℤ_[3]`**: at `l = 3 < i = 4`, `(4 - 1)! = 6` is NOT a unit
in `ℤ_[3]`. -/
theorem not_isUnit_padicInt_fact_three : ¬ IsUnit ((Nat.factorial (4 - 1) : ℤ_[3])) := by
  rw [isUnit_padicInt_fact_pred_iff (l := 3) (i := 4) (by norm_num)]
  norm_num

/-- **Sharpness of `i ≤ l` over `ZMod 3`**: at `l = 3 < i = 4`, `(4 - 1)! = 6` is NOT a unit
in `ZMod 3`. -/
theorem not_isUnit_zmod_three_fact : ¬ IsUnit ((Nat.factorial (4 - 1) : ZMod 3)) := by
  have hpow : ¬ IsUnit ((Nat.factorial (4 - 1) : ZMod (3 ^ 1))) := by
    rw [isUnit_zmod_pow_fact_pred_iff (l := 3) (i := 4) (r := 1) (by norm_num) (by norm_num)]
    norm_num
  simpa only [pow_one] using hpow

/-- **Sharpness of `i ≤ l` over `ZMod 9`**: at `l = 3 < i = 4`, `(4 - 1)! = 6` is NOT a unit
in `ZMod 9`. -/
theorem not_isUnit_zmod_nine_fact : ¬ IsUnit ((Nat.factorial (4 - 1) : ZMod 9)) := by
  have hpow : ¬ IsUnit ((Nat.factorial (4 - 1) : ZMod (3 ^ 2))) := by
    rw [isUnit_zmod_pow_fact_pred_iff (l := 3) (i := 4) (r := 2) (by norm_num) (by norm_num)]
    norm_num
  norm_num at hpow
  exact hpow

/-- On `ZMod 3`, ANY Soulé pair `P` of weight `4` satisfies `P.cMap = 0`, because `3! = 6 = 0`
in `ZMod 3` while `(-1) ^ 3 = -1` is invertible. -/
theorem cMap_eq_zero_zmod_three_four
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod 3) KMod]
    [AddCommGroup CohMod] [Module (ZMod 3) CohMod]
    {P : ChernPair (ZMod 3) KMod CohMod} (hP : IsSoulePair P) (hw : P.weight = 4) :
    P.cMap = 0 := by
  rw [hP.cMap_eq_smul_chMap, hw]
  have hfac0 : ((Nat.factorial (4 - 1) : ZMod 3)) = 0 := by
    change ((6 : ℕ) : ZMod 3) = 0
    rw [ZMod.natCast_eq_zero_iff]
    norm_num
  rw [hfac0, mul_zero, zero_smul]

/-- Coupled non-scalar 2D `R`-linear endomorphism `(x, y) ↦ (a * x + b * y, c * x + d * y)`
on `R × R`, used to construct non-degenerate multi-component higher Chern pairs. -/
def planeMap (R : Type*) [CommRing R] (a b c d : R) : (R × R) →ₗ[R] (R × R) :=
  (a • LinearMap.fst R R R + b • LinearMap.snd R R R).prod
    (c • LinearMap.fst R R R + d • LinearMap.snd R R R)

/-- Pointwise evaluation of `planeMap R a b c d` at `(x, y) : R × R`. -/
@[scoped simp]
theorem planeMap_apply {R : Type*} [CommRing R] (a b c d x y : R) :
    planeMap R a b c d (x, y) = (a * x + b * y, c * x + d * y) := rfl

private theorem isSoulePair_planeMap (R : Type*) [CommRing R] (i : ℕ) (hi : 2 ≤ i)
    (a b c d a' b' c' d' : R)
    (ha : (Nat.factorial (i - 1) : R) * a = (-1 : R) ^ (i - 1) * a')
    (hb : (Nat.factorial (i - 1) : R) * b = (-1 : R) ^ (i - 1) * b')
    (hc : (Nat.factorial (i - 1) : R) * c = (-1 : R) ^ (i - 1) * c')
    (hd : (Nat.factorial (i - 1) : R) * d = (-1 : R) ^ (i - 1) * d') :
    IsSoulePair
      ({ weight := i
         cMap := planeMap R a' b' c' d'
         chMap := planeMap R a b c d } : ChernPair R (R × R) (R × R)) := by
  refine ⟨hi, LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_⟩
  · simp only [LinearMap.smul_apply, planeMap_apply, Prod.smul_mk, smul_eq_mul]
    linear_combination x * ha + y * hb
  · simp only [LinearMap.smul_apply, planeMap_apply, Prod.smul_mk, smul_eq_mul]
    linear_combination x * hc + y * hd

private theorem not_mem_range_planeMap {R : Type*} [CommRing R] (h1 : (1 : R) ≠ 0)
    (a b k : R) :
    ((0 : R), (1 : R)) ∉ LinearMap.range (planeMap R a b (k * a) (k * b)) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  have ha : a * x + b * y = 0 := congrArg Prod.fst hxy
  have hb : k * a * x + k * b * y = 1 := congrArg Prod.snd hxy
  have h10 : (1 : R) = 0 := by linear_combination -hb + k * ha
  exact h1 h10

/-- Closed ground `ChernPair` on `ZMod 3 × ZMod 3` at `(l, i) = (3, 4)` demonstrating failure of
integral kernel/image coincidence when `l < i`: `cMap = 0` while `chMap(x, y) = (x + 2y, 2x + y)`
is non-zero with non-trivial kernel and cokernel. -/
def modThreeSharpPair : ChernPair (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) where
  weight := 4
  cMap := 0
  chMap := planeMap (ZMod 3) 1 2 2 1

/-- Verification of `modThreeSharpPair`: it satisfies `IsSoulePair`, has non-trivial `chMap`
kernel and cokernel, yet `ker chMap ≠ ker cMap` and `range chMap ≠ range cMap`. -/
theorem modThreeSharpPair_ker_range_ne :
    IsSoulePair modThreeSharpPair ∧
      LinearMap.ker modThreeSharpPair.chMap ≠ LinearMap.ker modThreeSharpPair.cMap ∧
      LinearMap.range modThreeSharpPair.chMap ≠ LinearMap.range modThreeSharpPair.cMap := by
  have hfac0 : ((Nat.factorial (4 - 1) : ZMod 3)) = 0 := by
    change ((6 : ℕ) : ZMod 3) = 0
    rw [ZMod.natCast_eq_zero_iff]
    norm_num
  refine ⟨⟨by norm_num [modThreeSharpPair], LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩, ?_, ?_⟩
  · simp [modThreeSharpPair, hfac0]
  · intro hker
    have hmem : ((1 : ZMod 3), (0 : ZMod 3)) ∈ LinearMap.ker modThreeSharpPair.cMap := by
      simp [modThreeSharpPair]
    rw [← hker, LinearMap.mem_ker] at hmem
    have heval : modThreeSharpPair.chMap (1, 0) = (1, 2) := by
      simp [modThreeSharpPair]
    rw [heval] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro hrange
    have hmem : ((1 : ZMod 3), (2 : ZMod 3)) ∈ LinearMap.range modThreeSharpPair.chMap :=
      ⟨(1, 0), by simp [modThreeSharpPair]⟩
    rw [hrange] at hmem
    rcases hmem with ⟨z, hz⟩
    have hz0 : modThreeSharpPair.cMap z = 0 := rfl
    rw [hz0] at hz
    exact one_ne_zero (congrArg Prod.fst hz).symm

/-- Closed ground `ChernPair` on `ZMod 9 × ZMod 9` at `(l, i) = (3, 4)` with BOTH `cMap ≠ 0` and
`chMap ≠ 0`: `chMap(x, y) = (x + 2y, 2x + 4y)` and `cMap(x, y) = (3x + 6y, 6x + 3y)`. -/
def torsionPairThreeFour : ChernPair (ZMod 9) (ZMod 9 × ZMod 9) (ZMod 9 × ZMod 9) where
  weight := 4
  cMap := planeMap (ZMod 9) 3 6 6 3
  chMap := planeMap (ZMod 9) 1 2 2 4

/-- `torsionPairThreeFour` is a genuine Soulé pair of weight `4` with non-zero `cMap` and
non-trivial kernel and cokernel. -/
theorem isSoule_torsionPairThreeFour :
    IsSoulePair torsionPairThreeFour ∧
      torsionPairThreeFour.weight = 4 ∧
      torsionPairThreeFour.cMap (1, 0) ≠ 0 ∧
      ((0 : ZMod 9), (1 : ZMod 9)) ∉ LinearMap.range torsionPairThreeFour.chMap := by
  have h9 : (9 : ZMod 9) = 0 := by simpa using (ZMod.natCast_self 9)
  have h6 : ((Nat.factorial (4 - 1) : ZMod 9)) = 6 := by
    change ((6 : ℕ) : ZMod 9) = 6
    norm_num
  have hS : IsSoulePair torsionPairThreeFour :=
    isSoulePair_planeMap (ZMod 9) 4 (by norm_num) 1 2 2 4 3 6 6 3
      (by
        rw [h6]
        linear_combination h9)
      (by
        rw [h6]
        linear_combination 2 * h9)
      (by
        rw [h6]
        linear_combination 2 * h9)
      (by
        rw [h6]
        linear_combination 3 * h9)
  refine ⟨hS, rfl, ?_, ?_⟩
  · intro h0
    have hzero : (3 : ZMod 9) = 0 := by
      simpa [torsionPairThreeFour] using congrArg Prod.fst h0
    have hdvd : (9 : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 9).mp hzero
    omega
  · have hmap : torsionPairThreeFour.chMap = planeMap (ZMod 9) 1 2 (2 * 1) (2 * 2) := by
      unfold torsionPairThreeFour
      norm_num
    have h19 : (1 : ZMod 9) ≠ 0 := by
      intro hc
      have hdvd : (9 : ℕ) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 9).mp hc
      omega
    rw [hmap]
    exact not_mem_range_planeMap h19 1 2 2

/-- Exact `3^1`-torsion discrepancy on `torsionPairThreeFour`: `(1, 1) ∈ ker cMap` and
`(1, 1) ∉ ker chMap`, while `3 • (1, 1) ∈ ker chMap`, showing `v_3(3!) = 1` is sharp. -/
theorem torsionPairThreeFour_sharp :
    ((1 : ZMod 9), (1 : ZMod 9)) ∈ LinearMap.ker torsionPairThreeFour.cMap ∧
      ((1 : ZMod 9), (1 : ZMod 9)) ∉ LinearMap.ker torsionPairThreeFour.chMap ∧
      (3 : ZMod 9) • ((1 : ZMod 9), (1 : ZMod 9)) ∈ LinearMap.ker torsionPairThreeFour.chMap := by
  have h9 : (9 : ZMod 9) = 0 := by simpa using (ZMod.natCast_self 9)
  have hmem : ((1 : ZMod 9), (1 : ZMod 9)) ∈ LinearMap.ker torsionPairThreeFour.cMap := by
    rw [LinearMap.mem_ker]
    ext
    · simp only [torsionPairThreeFour, planeMap_apply, Prod.fst_zero]
      linear_combination h9
    · simp only [torsionPairThreeFour, planeMap_apply, Prod.snd_zero]
      linear_combination h9
  refine ⟨hmem, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    intro h0
    have h12 : (1 : ZMod 9) + 2 = 0 := by
      simpa [torsionPairThreeFour] using congrArg Prod.fst h0
    have h3 : ((3 : ℕ) : ZMod 9) = 0 := by
      have hcast : ((3 : ℕ) : ZMod 9) = (1 : ZMod 9) + 2 := by norm_num
      rw [hcast]
      exact h12
    have hdvd : (9 : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 9).mp h3
    omega
  · have hann := (pow_padicVal_smul_zmod_pow (l := 3) (r := 2)
      isSoule_torsionPairThreeFour.1).1 (1, 1) hmem
    have hval : padicValNat 3 (Nat.factorial (torsionPairThreeFour.weight - 1)) = 1 :=
      padicValNat_fact_pred_eq_bound (l := 3) (i := 4) (s := 1) (by norm_num)
    rw [hval, pow_one] at hann
    exact hann

/-- Closed integral large-prime ground `ChernPair` on `ℤ_[5] × ℤ_[5]` at `(l, i) = (5, 3)`:
`2! = 2` is a `5`-adic unit, `chMap(x, y) = (x + 2y, 3x + 6y)`, and
`cMap(x, y) = (2x + 4y, 6x + 12y)`. -/
noncomputable def largePrimePairFiveThree :
    ChernPair ℤ_[5] (ℤ_[5] × ℤ_[5]) (ℤ_[5] × ℤ_[5]) where
  weight := 3
  cMap := planeMap ℤ_[5] 2 4 6 12
  chMap := planeMap ℤ_[5] 1 2 3 6

/-- Verification of `largePrimePairFiveThree`: Soulé relation, non-trivial kernel `(-2, 1)`,
non-trivial cokernel `(0, 1) ∉ range`, and exact `ℤ_[5]` kernel coincidence. -/
theorem largePrimePairFiveThree_spec :
    IsSoulePair largePrimePairFiveThree ∧
      ((-2 : ℤ_[5]), (1 : ℤ_[5])) ∈ LinearMap.ker largePrimePairFiveThree.chMap ∧
      ((0 : ℤ_[5]), (1 : ℤ_[5])) ∉ LinearMap.range largePrimePairFiveThree.chMap ∧
      LinearMap.ker largePrimePairFiveThree.chMap =
        LinearMap.ker largePrimePairFiveThree.cMap := by
  have hS : IsSoulePair largePrimePairFiveThree :=
    isSoulePair_planeMap ℤ_[5] 3 (by norm_num) 1 2 3 6 2 4 6 12
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  refine ⟨hS, ?_, ?_, ker_chMap_eq_ker_cMap_padicInt hS (by norm_num [largePrimePairFiveThree])⟩
  · rw [LinearMap.mem_ker]
    ext
    · simp only [largePrimePairFiveThree, planeMap_apply, Prod.fst_zero]
      norm_num
    · simp only [largePrimePairFiveThree, planeMap_apply, Prod.snd_zero]
      norm_num
  · have hmap : largePrimePairFiveThree.chMap = planeMap ℤ_[5] 1 2 (3 * 1) (3 * 2) := by
      unfold largePrimePairFiveThree
      norm_num
    rw [hmap]
    exact not_mem_range_planeMap one_ne_zero 1 2 3

/-- Closed finite-level large-prime ground `ChernPair` on `ZMod 25 × ZMod 25` at
`(l, r, i) = (5, 2, 3)`. -/
def modPowPairFiveThree : ChernPair (ZMod 25) (ZMod 25 × ZMod 25) (ZMod 25 × ZMod 25) where
  weight := 3
  cMap := planeMap (ZMod 25) 2 4 6 12
  chMap := planeMap (ZMod 25) 1 2 3 6

/-- Verification of `modPowPairFiveThree`: `IsSoulePair`, non-trivial kernel and cokernel, and
exact kernel/image equality over `ZMod (5 ^ 2)`. -/
theorem modPowPairFiveThree_spec :
    IsSoulePair modPowPairFiveThree ∧
      LinearMap.ker modPowPairFiveThree.chMap = LinearMap.ker modPowPairFiveThree.cMap ∧
      LinearMap.range modPowPairFiveThree.chMap = LinearMap.range modPowPairFiveThree.cMap ∧
      ((0 : ZMod 25), (1 : ZMod 25)) ∉ LinearMap.range modPowPairFiveThree.chMap := by
  have hS : IsSoulePair modPowPairFiveThree :=
    isSoulePair_planeMap (ZMod 25) 3 (by norm_num) 1 2 3 6 2 4 6 12
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  have hu : IsUnit ((Nat.factorial (modPowPairFiveThree.weight - 1) : ZMod 25)) :=
    isUnit_zmod_pow_fact_pred (l := 5) (i := 3) (by norm_num) (by norm_num) 2
  refine ⟨hS, ker_chMap_eq_ker_cMap_isUnit hS hu, range_chMap_eq_range_isUnit hS hu, ?_⟩
  have hmap : modPowPairFiveThree.chMap = planeMap (ZMod 25) 1 2 (3 * 1) (3 * 2) := by
    unfold modPowPairFiveThree
    norm_num
  have h125 : (1 : ZMod 25) ≠ 0 := by
    intro hc
    have hdvd : (25 : ℕ) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 25).mp hc
    omega
  rw [hmap]
  exact not_mem_range_planeMap h125 1 2 3

/-- Closed small-prime ground `ChernPair` on `ℤ_[3] × ℤ_[3]` at `(l, i) = (3, 4)` where
`v_3(3!) = 1 = (4 - 2) / (3 - 1)` achieves the Soulé bound on the nose. -/
noncomputable def smallPrimePairThreeFour :
    ChernPair ℤ_[3] (ℤ_[3] × ℤ_[3]) (ℤ_[3] × ℤ_[3]) where
  weight := 4
  cMap := planeMap ℤ_[3] (-6) (-12) (-12) (-24)
  chMap := planeMap ℤ_[3] 1 2 2 4

/-- Verification of `smallPrimePairThreeFour`: `IsSoulePair`, exact prime-power valuation
`v_3(3!) = 1 = souleValBound 3 4`, non-trivial kernel `(-2, 1)`, and non-trivial cokernel. -/
theorem smallPrimePairThreeFour_spec :
    IsSoulePair smallPrimePairThreeFour ∧
      padicValNat 3 (Nat.factorial (smallPrimePairThreeFour.weight - 1)) = 1 ∧
      souleValBound 3 smallPrimePairThreeFour.weight = 1 ∧
      ((0 : ℤ_[3]), (1 : ℤ_[3])) ∉ LinearMap.range smallPrimePairThreeFour.chMap := by
  have hS : IsSoulePair smallPrimePairThreeFour :=
    isSoulePair_planeMap ℤ_[3] 4 (by norm_num) 1 2 2 4 (-6) (-12) (-12) (-24)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  have hval : padicValNat 3 (Nat.factorial (smallPrimePairThreeFour.weight - 1)) = 1 := by
    have hp := padicValNat_fact_pred_eq_bound (l := 3) (i := 4) (s := 1) (by norm_num)
    simpa [smallPrimePairThreeFour, souleValBound] using hp
  refine ⟨hS, hval, by norm_num [smallPrimePairThreeFour, souleValBound], ?_⟩
  have hmap : smallPrimePairThreeFour.chMap = planeMap ℤ_[3] 1 2 (2 * 1) (2 * 2) := by
    unfold smallPrimePairThreeFour
    norm_num
  rw [hmap]
  exact not_mem_range_planeMap one_ne_zero 1 2 2

/-- Closed small-prime ground `ChernPair` on `ℤ_[3] × ℤ_[3]` at `(l, i) = (3, 10)` where
`i - 1 = 9 = 3 ^ 2` and `v_3(9!) = 4 = (10 - 2) / (3 - 1)` achieves Soulé's bound on the nose. -/
noncomputable def smallPrimePairThreeTen :
    ChernPair ℤ_[3] (ℤ_[3] × ℤ_[3]) (ℤ_[3] × ℤ_[3]) where
  weight := 10
  cMap := planeMap ℤ_[3] (-1088640) 362880 (-2177280) 725760
  chMap := planeMap ℤ_[3] 3 (-1) 6 (-2)

/-- Verification of `smallPrimePairThreeTen`: `IsSoulePair`, exact prime-power valuation
`v_3(9!) = 4 = souleValBound 3 10`, non-trivial kernel `(1, 3)`, and non-trivial cokernel. -/
theorem smallPrimePairThreeTen_spec :
    IsSoulePair smallPrimePairThreeTen ∧
      padicValNat 3 (Nat.factorial (smallPrimePairThreeTen.weight - 1)) = 4 ∧
      ((1 : ℤ_[3]), (3 : ℤ_[3])) ∈ LinearMap.ker smallPrimePairThreeTen.chMap ∧
      ((0 : ℤ_[3]), (1 : ℤ_[3])) ∉ LinearMap.range smallPrimePairThreeTen.chMap := by
  have hS : IsSoulePair smallPrimePairThreeTen :=
    isSoulePair_planeMap ℤ_[3] 10 (by norm_num) 3 (-1) 6 (-2) (-1088640) 362880 (-2177280) 725760
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  have hval : padicValNat 3 (Nat.factorial (smallPrimePairThreeTen.weight - 1)) = 4 := by
    have hp := padicValNat_fact_pred_eq_bound (l := 3) (i := 10) (s := 2) (by norm_num)
    simpa [smallPrimePairThreeTen, souleValBound] using hp
  refine ⟨hS, hval, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    ext
    · simp only [smallPrimePairThreeTen, planeMap_apply, Prod.fst_zero]
      norm_num
    · simp only [smallPrimePairThreeTen, planeMap_apply, Prod.snd_zero]
      norm_num
  · have hmap : smallPrimePairThreeTen.chMap = planeMap ℤ_[3] 3 (-1) (2 * 3) (2 * (-1)) := by
      unfold smallPrimePairThreeTen
      norm_num
    rw [hmap]
    exact not_mem_range_planeMap one_ne_zero 3 (-1) 2

/-- Closed rational `ℚ_[3]`-vector space `ChernPair` at `(l, i) = (3, 4)`. -/
noncomputable def ratPairThreeFour : ChernPair ℚ_[3] (ℚ_[3] × ℚ_[3]) (ℚ_[3] × ℚ_[3]) where
  weight := 4
  cMap := planeMap ℚ_[3] (-6) (-12) (-12) (-24)
  chMap := planeMap ℚ_[3] 1 2 2 4

/-- Closed rational `ℚ_[3]`-vector space `ChernPair` at `(l, i) = (3, 10)`. -/
noncomputable def ratPairThreeTen : ChernPair ℚ_[3] (ℚ_[3] × ℚ_[3]) (ℚ_[3] × ℚ_[3]) where
  weight := 10
  cMap := planeMap ℚ_[3] (-1088640) 362880 (-2177280) 725760
  chMap := planeMap ℚ_[3] 3 (-1) 6 (-2)

/-- First closed ground producer for `RationalizedChernPair` at `(l, i) = (3, 4)` connecting
`smallPrimePairThreeFour` on `ℤ_[3] × ℤ_[3]` to `ratPairThreeFour` on `ℚ_[3] × ℚ_[3]`. -/
noncomputable def ratComparisonThreeFour :
    RationalizedChernPair ℤ_[3] ℚ_[3]
      (ℤ_[3] × ℤ_[3]) (ℤ_[3] × ℤ_[3])
      (ℚ_[3] × ℚ_[3]) (ℚ_[3] × ℚ_[3]) where
  intPair := smallPrimePairThreeFour
  ratPair := ratPairThreeFour
  toRatK := LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3])
  toRatCoh := LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3])

/-- Second closed ground producer for `RationalizedChernPair` at `(l, i) = (3, 10)` connecting
`smallPrimePairThreeTen` on `ℤ_[3] × ℤ_[3]` to `ratPairThreeTen` on `ℚ_[3] × ℚ_[3]`. -/
noncomputable def ratComparisonThreeTen :
    RationalizedChernPair ℤ_[3] ℚ_[3]
      (ℤ_[3] × ℤ_[3]) (ℤ_[3] × ℤ_[3])
      (ℚ_[3] × ℚ_[3]) (ℚ_[3] × ℚ_[3]) where
  intPair := smallPrimePairThreeTen
  ratPair := ratPairThreeTen
  toRatK := LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3])
  toRatCoh := LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3])

private theorem padicInt_planeMap_intCast (a b c d : ℤ) (p : ℤ_[3] × ℤ_[3]) :
    planeMap ℚ_[3] (a : ℚ_[3]) (b : ℚ_[3]) (c : ℚ_[3]) (d : ℚ_[3])
        (LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3]) p) =
      LinearMap.prodMap (Algebra.linearMap ℤ_[3] ℚ_[3]) (Algebra.linearMap ℤ_[3] ℚ_[3])
        (planeMap ℤ_[3] (a : ℤ_[3]) (b : ℤ_[3]) (c : ℤ_[3]) (d : ℤ_[3]) p) := by
  rcases p with ⟨x, y⟩
  ext
  · simp only [LinearMap.prodMap_apply, Algebra.linearMap_apply, PadicInt.algebraMap_apply,
      planeMap_apply]
    push_cast
    ring
  · simp only [LinearMap.prodMap_apply, Algebra.linearMap_apply, PadicInt.algebraMap_apply,
      planeMap_apply]
    push_cast
    ring

/-- Closed verification of `ratComparisonThreeFour` and `ratPairThreeFour`: compatible
rationalization, exact rational kernel/image coincidence, and integral torsion-free coincidence. -/
theorem ratComparisonThreeFour_spec :
    IsCompatibleRationalization ratComparisonThreeFour ∧
      LinearMap.ker ratPairThreeFour.chMap = LinearMap.ker ratPairThreeFour.cMap ∧
      LinearMap.range ratPairThreeFour.chMap = LinearMap.range ratPairThreeFour.cMap ∧
      LinearMap.ker ratComparisonThreeFour.intPair.chMap =
        LinearMap.ker ratComparisonThreeFour.intPair.cMap := by
  have hRat : IsSoulePair ratPairThreeFour :=
    isSoulePair_planeMap ℚ_[3] 4 (by norm_num) 1 2 2 4 (-6) (-12) (-12) (-24)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  have hComp : IsCompatibleRationalization ratComparisonThreeFour := by
    refine ⟨smallPrimePairThreeFour_spec.1, hRat, rfl, ?_, ?_⟩
    · intro p
      simpa [ratComparisonThreeFour, smallPrimePairThreeFour, ratPairThreeFour] using
        padicInt_planeMap_intCast (-6) (-12) (-12) (-24) p
    · intro p
      simpa [ratComparisonThreeFour, smallPrimePairThreeFour, ratPairThreeFour] using
        padicInt_planeMap_intCast 1 2 2 4 p
  have hinj : Function.Injective ratComparisonThreeFour.toRatCoh := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    exact Prod.ext (PadicInt.coe_inj.mp (congrArg Prod.fst h))
      (PadicInt.coe_inj.mp (congrArg Prod.snd h))
  exact ⟨hComp, (ker_and_range_eq_field hRat).1, (ker_and_range_eq_field hRat).2,
    ker_intPair_eq_of_injective hComp hinj⟩

/-- Closed verification of `ratComparisonThreeTen` and `ratPairThreeTen`: compatible
rationalization, exact rational kernel/image coincidence, and non-trivial rational cokernel. -/
theorem ratComparisonThreeTen_spec :
    IsCompatibleRationalization ratComparisonThreeTen ∧
      LinearMap.ker ratPairThreeTen.chMap = LinearMap.ker ratPairThreeTen.cMap ∧
      LinearMap.range ratPairThreeTen.chMap = LinearMap.range ratPairThreeTen.cMap ∧
      ((0 : ℚ_[3]), (1 : ℚ_[3])) ∉ LinearMap.range ratPairThreeTen.chMap := by
  have hRat : IsSoulePair ratPairThreeTen :=
    isSoulePair_planeMap ℚ_[3] 10 (by norm_num) 3 (-1) 6 (-2) (-1088640) 362880 (-2177280) 725760
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  have hComp : IsCompatibleRationalization ratComparisonThreeTen := by
    refine ⟨smallPrimePairThreeTen_spec.1, hRat, rfl, ?_, ?_⟩
    · intro p
      simpa [ratComparisonThreeTen, smallPrimePairThreeTen, ratPairThreeTen] using
        padicInt_planeMap_intCast (-1088640) 362880 (-2177280) 725760 p
    · intro p
      simpa [ratComparisonThreeTen, smallPrimePairThreeTen, ratPairThreeTen] using
        padicInt_planeMap_intCast 3 (-1) 6 (-2) p
  refine ⟨hComp, (ker_and_range_eq_field hRat).1, (ker_and_range_eq_field hRat).2, ?_⟩
  have hmap : ratPairThreeTen.chMap = planeMap ℚ_[3] 3 (-1) (2 * 3) (2 * (-1)) := by
    unfold ratPairThreeTen
    norm_num
  rw [hmap]
  exact not_mem_range_planeMap one_ne_zero 3 (-1) 2

/-- Direct compatibility certificate for `ratComparisonThreeFour`. -/
theorem isCompatible_threeFour : IsCompatibleRationalization ratComparisonThreeFour :=
  ratComparisonThreeFour_spec.1

end AlgebraicGeometry.EtaleCohomology.FactorialDenominatorBound
