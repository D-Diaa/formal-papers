module

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic

import PaperLib.NumberTheory.NumberField.TotallyPositiveUnits
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Dyadic S-Unit Equations and Quadratic Unit Square Criteria

Reusable algebraic number theory tools for the dyadic $S$-unit equation $\lambda + \mu = 1$
($\lambda, \mu \in \mathcal{O}_{K, S}^\times$) and $\alpha + \beta = \gamma^2$ over $K$:

1. **Dyadic primes, $S$-unit solutions, and additive $v$-adic order**:
   `NumberField.dyadicPrimes`, `NumberField.unitEquationSolutions`, `NumberField.ordVal` matching
   `idealVal v x` on nonzero algebraic integers, $S_3$-action, and integral reduction.
2. **Totally ramified prime criteria**:
   When a prime $q \ge 5$ with $\gcd([K:\mathbb{Q}], q - 1) = 1$ is totally ramified in $K$,
   there is no unit sum $u_1 + u_2 = 1$ in $\mathcal{O}_K^\times$, and every dyadic $S$-unit
   solution satisfies $\max(|v_0(\lambda)|, |v_0(\mu)|) < 2 e(v_0 \mid 2)$ when `2` has a unique
   prime $v_0$ above it (with equality $1$ and $v_0(\lambda\mu) \equiv v_0(2) \pmod 3$ if inert).
3. **Real quadratic fields $\mathbb{Q}(\sqrt{d})$ with prime $d \equiv 5 \pmod 8$**:
   Odd narrow and ordinary class numbers, inert `2`, sharp bound $\max(|v_0(\lambda)|,
   |v_0(\mu)|) \le 2$ for all $d \equiv 5 \pmod 8$, and exact solutions for $d > 5$.
4. **Dyadic-Hilbert unit square and quadratic unit equation criteria**:
   When $h^+(K)$ is odd, units congruent to a square modulo $4\mathcal{O}_K$ are squares, reducing
   $\alpha + \beta = \gamma^2$ to $\alpha' + 1 = (\gamma')^2$ when `2` has a unique principal
   prime above it.

## Main declarations

- `NumberField.dyadicPrimes`, `NumberField.unitEquationSolutions`, `NumberField.ordVal`
- `NumberField.exists_integral_unitEquationSolution_of_unique_dyadicPrime`
- `NumberField.no_unit_sum_one_of_totally_ramified`, `NumberField.odd_degree_dyadicUnitBound`
- `NumberField.exists_odd_narrowClassNumber_of_prime_mod_eight_eq_five`,
  `NumberField.dyadicPrimes_eq_singleton_of_prime_mod_eight_eq_five`,
  `NumberField.has_unitEquation_solutions_of_prime_mod_eight_eq_five`
- `NumberField.isSquare_of_sq_sub_mem_span_four_of_odd_narrowClassNumber`,
  `NumberField.eq_one_of_ordVal_eq_one_of_add_eq_sq`,
  `NumberField.unramified_quadratic_unitEquation_criterion`
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors AdicCompletionExtension

namespace NumberField

/-! ### Part 1: Dyadic primes, additive order, and S-unit equation symmetries -/

section DyadicPrimesAndOrdVal

/-- The set of height-one prime ideals of `𝓞 K` lying over `2`. -/
def dyadicPrimes (K : Type*) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | v ∈ primesOverNat K 2}

/-- Unfolding lemma for `NumberField.dyadicPrimes`. -/
theorem dyadicPrimes_def (K : Type*) [Field K] [NumberField K] :
    dyadicPrimes K = {v | v ∈ primesOverNat K 2} := by unfold dyadicPrimes; rfl

section
variable {K : Type*} [Field K] [NumberField K]

@[simp, grind =]
theorem mem_dyadicPrimes_iff {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ dyadicPrimes K ↔ v ∈ primesOverNat K 2 := by rw [dyadicPrimes_def]; rfl

/-- A height-one prime `v` of `𝓞 K` is dyadic iff `v.valuation K 2 < 1`. -/
theorem mem_dyadicPrimes_iff_valuation_lt_one {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ dyadicPrimes K ↔ v.valuation K 2 < 1 := by
  rw [mem_dyadicPrimes_iff, mem_primesOverNat_iff]
  have h2c : (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := (map_ofNat _ 2).symm
  refine ⟨fun hv ↦ h2c ▸ (v.valuation_lt_one_iff_mem (2 : 𝓞 K)).mpr (by
    have h2 : (2 : ℤ) ∈ v.asIdeal.under ℤ :=
      hv.over ▸ (Ideal.subset_span rfl : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)})
    simpa [Ideal.mem_comap] using h2), fun hlt ↦ ?_⟩
  have hmem : (2 : 𝓞 K) ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (2 : 𝓞 K)).mp (h2c ▸ hlt)
  have hmax : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsMaximal :=
    ((Ideal.span_singleton_prime (by decide)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)).isMaximal (by simp)
  exact ⟨hmax.eq_of_le (v.isPrime.comap _).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa [Ideal.mem_comap] using hmem)))⟩

private lemma two_valuation_eq_one_of_notMem_dyadicPrimes
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ dyadicPrimes K) : w.valuation K (2 : K) = 1 := by
  have hle : w.valuation K (2 : K) ≤ 1 := by
    rw [show (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) from (map_ofNat _ 2).symm,
      w.valuation_of_algebraMap]
    exact w.intValuation_le_one 2
  exact le_antisymm hle (not_lt.mp (mt mem_dyadicPrimes_iff_valuation_lt_one.mpr hw))

variable (K) in
/-- Every number field has at least one dyadic prime. -/
theorem nonempty_dyadicPrimes : (dyadicPrimes K).Nonempty := nonempty_primesOverNat K 2

variable (K) in
/-- Every number field has finitely many dyadic primes. -/
theorem finite_dyadicPrimes : (dyadicPrimes K).Finite := (primesOverNat K 2).finite_toSet

/-- The additive `v`-adic order `v(x)` of `x : K` at a height-one prime `v` of `𝓞 K`,
matching `idealVal v x` on nonzero algebraic integers and defaulting to `0` at `x = 0`. -/
noncomputable def ordVal (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  WithZero.recZeroCoe 0 (fun u ↦ -Multiplicative.toAdd u) (v.valuation K x)

/-- Unfolding lemma for `NumberField.ordVal`. -/
theorem ordVal_def (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    ordVal v x = WithZero.recZeroCoe 0 (fun u ↦ -Multiplicative.toAdd u) (v.valuation K x) := by
  unfold ordVal; rfl

@[simp, grind =]
theorem ordVal_zero (v : HeightOneSpectrum (𝓞 K)) : ordVal v (0 : K) = 0 := by
  rw [ordVal_def, map_zero]; rfl

@[simp, grind =]
theorem ordVal_one (v : HeightOneSpectrum (𝓞 K)) : ordVal v (1 : K) = 0 := by
  rw [ordVal_def, map_one, WithZero.recZeroCoe_one, toAdd_one, neg_zero]

/-- For nonzero `x : K`, `ordVal v x` equals `-toAdd (v.valuationOfNeZero (Units.mk0 x hx))`. -/
theorem ordVal_of_ne_zero (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    ordVal v x = -Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 x hx)) := by
  rw [ordVal_def, show v.valuation K x = v.valuationOfNeZero (Units.mk0 x hx) by simp]; rfl

private lemma valuation_eq_exp_neg_ordVal (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-ordVal v x) := by
  rw [ordVal_of_ne_zero v hx, neg_neg]
  exact (v.valuationOfNeZero_eq (Units.mk0 x hx)).symm

private lemma valuation_le_exp_neg_iff (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (n : ℤ) : v.valuation K x ≤ WithZero.exp (-n) ↔ n ≤ ordVal v x := by
  rw [valuation_eq_exp_neg_ordVal v hx, WithZero.exp_le_exp]; omega

/-- On nonzero algebraic integers `x : 𝓞 K`, `ordVal v (x : K)` equals `idealVal v x`. -/
theorem ordVal_coe_ringOfIntegers (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) :
    ordVal v (x : K) = (idealVal v x : ℤ) := by
  have hle : ∀ n : ℕ, (n : ℤ) ≤ ordVal v (x : K) ↔ n ≤ idealVal v x := fun n ↦ by
    rw [← mem_pow_iff_le_idealVal v hx n, ← v.intValuation_le_pow_iff_mem (R := 𝓞 K) x n,
      ← v.valuation_of_algebraMap (K := K) x,
      valuation_le_exp_neg_iff v (RingOfIntegers.coe_ne_zero_iff.mpr hx)]
  have h1 : (idealVal v x : ℤ) ≤ ordVal v (x : K) := (hle (idealVal v x)).mpr le_rfl
  by_contra hne; have := (hle (idealVal v x + 1)).mp (by omega); omega

/-- Every algebraic integer has nonnegative `ordVal` at every height-one prime. -/
theorem ordVal_nonneg_of_ringOfIntegers (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    0 ≤ ordVal v (x : K) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [ordVal_coe_ringOfIntegers v hx]; exact Int.natCast_nonneg _

@[simp, grind =]
theorem ordVal_neg (v : HeightOneSpectrum (𝓞 K)) (x : K) : ordVal v (-x) = ordVal v x := by
  rw [ordVal_def, ordVal_def, Valuation.map_neg]

/-- `ordVal` is additive on products of nonzero elements of `K`. -/
theorem ordVal_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordVal v (x * y) = ordVal v x + ordVal v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [ordVal_of_ne_zero v hxy, ordVal_of_ne_zero v hx, ordVal_of_ne_zero v hy]
  have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
  rw [hu, map_mul, toAdd_mul]; ring

@[simp, grind =]
theorem ordVal_inv (v : HeightOneSpectrum (𝓞 K)) (x : K) : ordVal v x⁻¹ = -ordVal v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := ordVal_mul v hx (inv_ne_zero hx); rw [mul_inv_cancel₀ hx, ordVal_one] at h; omega

/-- `ordVal` turns division of nonzero elements into subtraction. -/
theorem ordVal_div (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordVal v (x / y) = ordVal v x - ordVal v y := by
  rw [div_eq_mul_inv, ordVal_mul v hx (inv_ne_zero hy), ordVal_inv]; ring

/-- `ordVal` scales linearly under natural powers. -/
theorem ordVal_pow (v : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℕ) :
    ordVal v (x ^ n) = n * ordVal v x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [pow_succ, ordVal_mul v (pow_ne_zero k hx) hx, ih]; push_cast; ring

/-- `ordVal` scales linearly under integer powers of nonzero elements. -/
theorem ordVal_zpow (v : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℤ) :
    ordVal v (x ^ n) = n * ordVal v x := by
  cases n with
  | ofNat m => simp [ordVal_pow]
  | negSucc m => rw [zpow_negSucc, ordVal_inv, ordVal_pow, Int.negSucc_eq]; push_cast; ring

/-- Ultrametric inequality for `ordVal` on nonzero sums. -/
theorem ordVal_add_ge_min (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ordVal v x) (ordVal v y) ≤ ordVal v (x + y) := by
  rw [← valuation_le_exp_neg_iff v hxy]
  refine ((v.valuation K).map_add_le_max' x y).trans (max_le ?_ ?_)
  · change v.valuation K x ≤ _
    rw [valuation_eq_exp_neg_ordVal v hx, WithZero.exp_le_exp]; omega
  · change v.valuation K y ≤ _
    rw [valuation_eq_exp_neg_ordVal v hy, WithZero.exp_le_exp]; omega

/-- Strict ultrametric equality: when `ordVal v x ≠ ordVal v y`, `ordVal v (x + y)` equals
`min (ordVal v x) (ordVal v y)`. -/
theorem ordVal_add_eq_min_of_ne (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : ordVal v x ≠ ordVal v y) :
    ordVal v (x + y) = min (ordVal v x) (ordVal v y) := by
  have hlt_val : v.valuation K x ≠ v.valuation K y := fun h ↦ by
    rw [valuation_eq_exp_neg_ordVal v hx, valuation_eq_exp_neg_ordVal v hy] at h
    exact hne (by have := WithZero.exp_injective h; omega)
  have hmax := (v.valuation K).map_add_of_distinct_val hlt_val
  have hxy : x + y ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hmax
    rcases le_total (v.valuation K x) (v.valuation K y) with h | h
    · rw [max_eq_right h] at hmax; exact hy ((v.valuation K).zero_iff.mp hmax.symm)
    · rw [max_eq_left h] at hmax; exact hx ((v.valuation K).zero_iff.mp hmax.symm)
  rw [valuation_eq_exp_neg_ordVal v hxy, valuation_eq_exp_neg_ordVal v hx,
    valuation_eq_exp_neg_ordVal v hy] at hmax
  rcases le_total (ordVal v x) (ordVal v y) with hle | hle
  · rw [max_eq_left (WithZero.exp_le_exp.mpr (by omega))] at hmax
    have := WithZero.exp_injective hmax; omega
  · rw [max_eq_right (WithZero.exp_le_exp.mpr (by omega))] at hmax
    have := WithZero.exp_injective hmax; omega

/-- At any height-one prime `v`, `ordVal v 2` equals `ramificationIdxNat K 2 v`. -/
theorem ordVal_two_eq_ramificationIdxNat (v : HeightOneSpectrum (𝓞 K)) :
    ordVal v (2 : K) = (ramificationIdxNat K 2 v : ℤ) := by
  have h2cast : (2 : K) = (((2 : ℕ) : 𝓞 K) : K) := (map_ofNat (algebraMap (𝓞 K) K) 2).symm
  rw [h2cast, ordVal_coe_ringOfIntegers v (Nat.cast_ne_zero.mpr (by decide)),
    idealVal_natCast_eq_ramificationIdxNat]

/-- Any `S`-unit has `ordVal v u = 0` at every height-one prime `v ∉ S`. -/
theorem ordVal_eq_zero_of_notMem_unit {S : Set (HeightOneSpectrum (𝓞 K))} (u : S.unit K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : ordVal v ((u : Kˣ) : K) = 0 := by
  have hu : v.valuation K ((u : Kˣ) : K) = 1 := Set.unit_valuation_eq_one S K u hv
  rw [valuation_eq_exp_neg_ordVal v (u : Kˣ).ne_zero, ← WithZero.exp_zero] at hu
  have := WithZero.exp_injective hu; omega

/-- An element of `K` with nonnegative `ordVal` at all height-one primes lies in `𝓞 K`. -/
theorem exists_ringOfIntegers_of_forall_ordVal_nonneg {x : K}
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ ordVal v x) : ∃ a : 𝓞 K, (a : K) = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, rfl⟩
  · have hmem : x ∈ ((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K) := fun v _ ↦ by
      rw [valuation_eq_exp_neg_ordVal v hx0, ← WithZero.exp_zero, WithZero.exp_le_exp]
      exact neg_nonpos.mpr (hx v)
    rwa [IsDedekindDomain.integer_empty] at hmem

/-- A nonzero element of `K` with `ordVal = 0` at all height-one primes is an integer unit. -/
theorem exists_unit_ringOfIntegers_of_forall_ordVal_eq_zero {x : K} (hx0 : x ≠ 0)
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), ordVal v x = 0) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x := by
  have hu : Units.mk0 x hx0 ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [Set.mem_unit_iff]; intro v _
    rw [Units.val_mk0, valuation_eq_exp_neg_ordVal v hx0, hx v, neg_zero, WithZero.exp_zero]
  exact (Set.mem_unit_empty_iff K).mp hu

/-- Divisibility by `2 ^ m` in `𝓞 K` in terms of `ordVal` at all dyadic primes. -/
theorem two_pow_dvd_iff_forall_dyadicPrimes {a : 𝓞 K} (ha : a ≠ 0) (m : ℕ) :
    ((2 ^ m : ℕ) : 𝓞 K) ∣ a ↔
      ∀ v ∈ dyadicPrimes K, (m : ℤ) * (ramificationIdxNat K 2 v : ℤ) ≤ ordVal v (a : K) := by
  have hI2m : Ideal.span ({((2 ^ m : ℕ) : 𝓞 K)} : Set (𝓞 K)) ≠ 0 := by simp
  have hIa : Ideal.span ({a} : Set (𝓞 K)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI2m hIa,
    Multiset.le_iff_count]
  have hcast : ((2 ^ m : ℕ) : 𝓞 K) = ((2 : ℕ) : 𝓞 K) ^ m := by norm_cast
  refine ⟨fun h v _ ↦ ?_, fun h P ↦ ?_⟩
  · have hcnt := h v.asIdeal
    rw [← idealVal_def, ← idealVal_def, hcast, idealVal_pow,
      idealVal_natCast_eq_ramificationIdxNat] at hcnt
    rw [ordVal_coe_ringOfIntegers v ha]; exact_mod_cast hcnt
  · by_cases hP :
        P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((2 ^ m : ℕ) : 𝓞 K)})
    · have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      let v : HeightOneSpectrum (𝓞 K) :=
        ⟨P, Ideal.isPrime_of_prime hPp, by simpa [Ideal.zero_eq_bot] using hPp.ne_zero⟩
      change (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {((2 ^ m : ℕ) : 𝓞 K)})).count v.asIdeal ≤
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).count v.asIdeal
      rw [← idealVal_def, ← idealVal_def, hcast, idealVal_pow,
        idealVal_natCast_eq_ramificationIdxNat]
      by_cases hv : v ∈ dyadicPrimes K
      · exact_mod_cast (ordVal_coe_ringOfIntegers v ha ▸ h v hv)
      · rw [ramificationIdxNat_of_notMem (by simpa [mem_dyadicPrimes_iff] using hv), mul_zero]
        exact Nat.zero_le _
    · rw [Multiset.count_eq_zero.mpr hP]; exact Nat.zero_le _

end

/-- The set of solutions `(λ, μ)` in `K × K` to the `S`-unit equation `λ + μ = 1`. -/
def unitEquationSolutions (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : Set (K × K) :=
  {p | ∃ lam1 μ1 : S.unit K, ((lam1 : Kˣ) : K) = p.1 ∧ ((μ1 : Kˣ) : K) = p.2 ∧ p.1 + p.2 = 1}

/-- Unfolding lemma for `NumberField.unitEquationSolutions`. -/
theorem unitEquationSolutions_def (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : unitEquationSolutions K S =
      {p | ∃ lam1 μ1 : S.unit K,
        ((lam1 : Kˣ) : K) = p.1 ∧ ((μ1 : Kˣ) : K) = p.2 ∧ p.1 + p.2 = 1} := by
  unfold unitEquationSolutions; rfl

section
variable {K : Type*} [Field K] [NumberField K]

@[simp, grind =]
theorem mem_unitEquationSolutions_iff {S : Set (HeightOneSpectrum (𝓞 K))} {p : K × K} :
    p ∈ unitEquationSolutions K S ↔ ∃ lam1 μ1 : S.unit K,
      ((lam1 : Kˣ) : K) = p.1 ∧ ((μ1 : Kˣ) : K) = p.2 ∧ p.1 + p.2 = 1 := by
  rw [unitEquationSolutions_def]; rfl

/-- Symmetry `(λ, μ) ↦ (μ, λ)` preserves `unitEquationSolutions K S`. -/
theorem unitEquationSolutions_swap {S : Set (HeightOneSpectrum (𝓞 K))} {x y : K}
    (h : (x, y) ∈ unitEquationSolutions K S) : (y, x) ∈ unitEquationSolutions K S := by
  rcases mem_unitEquationSolutions_iff.mp h with ⟨lam1, μ1, h1, h2, hsum⟩
  exact mem_unitEquationSolutions_iff.mpr ⟨μ1, lam1, h2, h1, add_comm x y ▸ hsum⟩

/-- Inversion-shift `(λ, μ) ↦ (1 / λ, -μ / λ)` preserves `unitEquationSolutions K S`. -/
theorem unitEquationSolutions_invTransform {S : Set (HeightOneSpectrum (𝓞 K))} {x y : K}
    (h : (x, y) ∈ unitEquationSolutions K S) :
    (1 / x, -y / x) ∈ unitEquationSolutions K S := by
  rcases mem_unitEquationSolutions_iff.mp h with ⟨lam1, μ1, h1, h2, hsum⟩
  dsimp only at h1 h2 hsum
  have hneg1 : (-1 : Kˣ) ∈ S.unit K := by rw [Set.mem_unit_iff]; intro _ _; simp
  refine mem_unitEquationSolutions_iff.mpr ⟨lam1⁻¹, ⟨-1, hneg1⟩ * μ1 * lam1⁻¹,
    by simp [h1, one_div], by simp [h1, h2, div_eq_mul_inv, mul_comm, mul_left_comm], ?_⟩
  have hx : x ≠ 0 := by rw [← h1]; exact (lam1 : Kˣ).ne_zero
  field_simp; linear_combination -hsum

private lemma ordVal_pair_cases_of_add_eq_one (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hsum : x + y = 1) :
    (0 ≤ ordVal v x ∧ ordVal v y = 0) ∨ (ordVal v x = 0 ∧ 0 ≤ ordVal v y) ∨
      (ordVal v x = ordVal v y ∧ ordVal v x < 0) := by
  by_cases ha : ordVal v x < 0
  · refine Or.inr (Or.inr ⟨by_contra fun hne ↦ ?_, ha⟩)
    have h0 := ordVal_add_eq_min_of_ne v hx hy hne; rw [hsum, ordVal_one] at h0; omega
  · by_cases hb : ordVal v y < 0
    · have h0 := ordVal_add_eq_min_of_ne v hx hy (by omega : ordVal v x ≠ ordVal v y)
      rw [hsum, ordVal_one] at h0; omega
    · by_cases ha_pos : 0 < ordVal v x
      · refine Or.inl ⟨by omega, by_contra fun hb_ne ↦ ?_⟩
        have hge := ordVal_add_ge_min v hx hy (hsum ▸ one_ne_zero); rw [hsum, ordVal_one] at hge
        omega
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- The `S_3`-orbit of `(x, y) ∈ unitEquationSolutions K S` consists of 6 solutions, all sharing
the same `max |ordVal v ·| |ordVal v ·|` and the same `ordVal v (· * ·) [ZMOD 3]`. -/
theorem unitEquationSolutions_s3_orbit {S : Set (HeightOneSpectrum (𝓞 K))}
    (v : HeightOneSpectrum (𝓞 K)) {x y : K} (h : (x, y) ∈ unitEquationSolutions K S) :
    ∀ p ∈ ({(x, y), (y, x), (1 / x, -y / x), (-y / x, 1 / x),
        (1 / y, -x / y), (-x / y, 1 / y)} : Set (K × K)),
      p ∈ unitEquationSolutions K S ∧
      max |ordVal v p.1| |ordVal v p.2| = max |ordVal v x| |ordVal v y| ∧
      ordVal v (p.1 * p.2) ≡ ordVal v (x * y) [ZMOD 3] := by
  rcases mem_unitEquationSolutions_iff.mp h with ⟨lam1, μ1, h1, h2, hsum⟩
  dsimp only at h1 h2 hsum
  have hx : x ≠ 0 := by rw [← h1]; exact (lam1 : Kˣ).ne_zero
  have hy : y ≠ 0 := by rw [← h2]; exact (μ1 : Kˣ).ne_zero
  have hinv : ∀ {a b : K} (ha : a ≠ 0) (hb : b ≠ 0), a + b = 1 →
      max |ordVal v (1 / a)| |ordVal v (-b / a)| = max |ordVal v a| |ordVal v b| ∧
      ordVal v ((1 / a) * (-b / a)) ≡ ordVal v (a * b) [ZMOD 3] := fun {a b} ha hb hab ↦ by
    have h1a : ordVal v (1 / a) = -ordVal v a := by simp [one_div]
    have hba : ordVal v (-b / a) = ordVal v b - ordVal v a := by
      rw [div_eq_mul_inv, ordVal_mul v (neg_ne_zero.mpr hb) (inv_ne_zero ha), ordVal_neg,
        ordVal_inv, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [h1a, hba]
      rcases ordVal_pair_cases_of_add_eq_one v ha hb hab with ⟨-, h0⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        simp [h0]
    · rw [ordVal_mul v (div_ne_zero one_ne_zero ha) (div_ne_zero (neg_ne_zero.mpr hb) ha),
        ordVal_mul v ha hb, h1a, hba, Int.ModEq,
        show -ordVal v a + (ordVal v b - ordVal v a) =
          (ordVal v a + ordVal v b) + 3 * (-ordVal v a) by ring, Int.add_mul_emod_self_left]
  have h12 := hinv hx hy hsum; have h21 := hinv hy hx (add_comm x y ▸ hsum)
  intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h, rfl, Int.ModEq.refl _⟩
  · exact ⟨unitEquationSolutions_swap h, max_comm _ _, by rw [mul_comm]⟩
  · exact ⟨unitEquationSolutions_invTransform h, h12.1, h12.2⟩
  · exact ⟨unitEquationSolutions_swap (unitEquationSolutions_invTransform h),
      (max_comm _ _).trans h12.1, by rw [mul_comm]; exact h12.2⟩
  · exact ⟨unitEquationSolutions_invTransform (unitEquationSolutions_swap h),
      by rw [h21.1, max_comm], h21.2.trans (by rw [mul_comm])⟩
  · exact ⟨unitEquationSolutions_swap
      (unitEquationSolutions_invTransform (unitEquationSolutions_swap h)),
      by rw [max_comm, h21.1, max_comm], by rw [mul_comm]; exact h21.2.trans (by rw [mul_comm])⟩

private lemma exists_s3_orbit_integral_of_unique_dyadicPrime
    {v₀ : HeightOneSpectrum (𝓞 K)} (hdyad : dyadicPrimes K = {v₀})
    {x y : K} (h : (x, y) ∈ unitEquationSolutions K (dyadicPrimes K)) :
    ∃ p ∈ ({(x, y), (y, x), (1 / x, -y / x)} : Set (K × K)),
      ∃ (a : 𝓞 K) (u : (𝓞 K)ˣ), (a : K) = p.1 ∧ ((u : 𝓞 K) : K) = p.2 ∧
        ((a : K), ((u : 𝓞 K) : K)) ∈ unitEquationSolutions K (dyadicPrimes K) ∧
        0 ≤ ordVal v₀ (a : K) ∧ ordVal v₀ ((u : 𝓞 K) : K) = 0 ∧
        max |ordVal v₀ (a : K)| |ordVal v₀ ((u : 𝓞 K) : K)| = max |ordVal v₀ x| |ordVal v₀ y| ∧
        ordVal v₀ (x * y) ≡ ordVal v₀ ((a : K) * ((u : 𝓞 K) : K)) [ZMOD 3] := by
  classical
  rcases mem_unitEquationSolutions_iff.mp h with ⟨lam1, μ1, h1, h2, hsum⟩
  dsimp only at h1 h2 hsum
  have hx : x ≠ 0 := by rw [← h1]; exact (lam1 : Kˣ).ne_zero
  have hy : y ≠ 0 := by rw [← h2]; exact (μ1 : Kˣ).ne_zero
  obtain ⟨⟨x', y'⟩, hp_mem, hx'0, hy'0⟩ :
      ∃ p ∈ ({(x, y), (y, x), (1 / x, -y / x)} : Set (K × K)),
        0 ≤ ordVal v₀ p.1 ∧ ordVal v₀ p.2 = 0 := by
    rcases ordVal_pair_cases_of_add_eq_one v₀ hx hy hsum with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | ⟨heq, _⟩
    · exact ⟨(x, y), by simp, hx0, hy0⟩
    · exact ⟨(y, x), by simp, hy0, hx0⟩
    · refine ⟨(1 / x, -y / x), by simp, by simp only [one_div, ordVal_inv]; omega, ?_⟩
      dsimp only; rw [div_eq_mul_inv, ordVal_mul v₀ (neg_ne_zero.mpr hy) (inv_ne_zero hx),
        ordVal_neg, ordVal_inv, heq, add_neg_cancel]
  obtain ⟨hp_sol, hmax, hmod⟩ := unitEquationSolutions_s3_orbit v₀ h _
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem ⊢; tauto)
  rcases mem_unitEquationSolutions_iff.mp hp_sol with ⟨lam2, μ2, hx'eq, hy'eq, _⟩
  dsimp only at hx'eq hy'eq
  obtain ⟨a, ha⟩ := exists_ringOfIntegers_of_forall_ordVal_nonneg fun w ↦ if hw : w = v₀ then
    hw ▸ hx'0 else by rw [← hx'eq, ordVal_eq_zero_of_notMem_unit lam2 (by rw [hdyad]; exact hw)]
  obtain ⟨u, hu⟩ := exists_unit_ringOfIntegers_of_forall_ordVal_eq_zero
    (by rw [← hy'eq]; exact (μ2 : Kˣ).ne_zero) fun w ↦ if hw : w = v₀ then hw ▸ hy'0
      else by rw [← hy'eq, ordVal_eq_zero_of_notMem_unit μ2 (by rw [hdyad]; exact hw)]
  exact ⟨(x', y'), hp_mem, a, u, ha, hu, by simpa [ha, hu] using hp_sol,
    by simpa [ha] using hx'0, by simpa [hu] using hy'0, by simpa [ha, hu] using hmax,
    by simpa [ha, hu] using hmod.symm⟩

/-- **Integral reduction** (`dyadicPrimes K = {v₀}`): every solution `(λ, μ)` to the dyadic
`S`-unit equation admits an `S_3`-orbit representative `(λ', μ')` with `λ' ∈ 𝓞 K`, `μ' ∈ (𝓞 K)ˣ`,
`0 ≤ ordVal v₀ λ'`, `ordVal v₀ μ' = 0`, the same `max |ordVal v₀ ·| |ordVal v₀ ·|`, and
`ordVal v₀ (λ * μ) ≡ ordVal v₀ (λ' * μ') [ZMOD 3]`. -/
theorem exists_integral_unitEquationSolution_of_unique_dyadicPrime
    {v₀ : HeightOneSpectrum (𝓞 K)} (hdyad : dyadicPrimes K = {v₀})
    {x y : K} (h : (x, y) ∈ unitEquationSolutions K (dyadicPrimes K)) :
    ∃ (a : 𝓞 K) (u : (𝓞 K)ˣ),
      ((a : K), ((u : 𝓞 K) : K)) ∈ unitEquationSolutions K (dyadicPrimes K) ∧
      0 ≤ ordVal v₀ (a : K) ∧ ordVal v₀ ((u : 𝓞 K) : K) = 0 ∧
      max |ordVal v₀ (a : K)| |ordVal v₀ ((u : 𝓞 K) : K)| = max |ordVal v₀ x| |ordVal v₀ y| ∧
      ordVal v₀ (x * y) ≡ ordVal v₀ ((a : K) * ((u : 𝓞 K) : K)) [ZMOD 3] := by
  obtain ⟨_, -, a, u, -, -, hres⟩ := exists_s3_orbit_integral_of_unique_dyadicPrime hdyad h
  exact ⟨a, u, hres⟩

end
end DyadicPrimesAndOrdVal

/-! ### Part 2: Totally ramified prime criteria -/
section TotallyRamifiedCriteria
variable {K : Type*} [Field K] [NumberField K]

private lemma det_smul_id_add_nilpotent (d : ℕ) {F : Type*} [Field F]
    (c : F) (N : Module.End F (Fin d → F)) (hN : IsNilpotent N) :
    LinearMap.det (c • (LinearMap.id : Module.End F (Fin d → F)) + N) = c ^ d := by
  have hev := congrArg (Polynomial.eval c)
    (show (-N).charpoly = Polynomial.X ^ d by
      rw [IsNilpotent.charpoly_eq_X_pow_finrank hN.neg, Module.finrank_fin_fun])
  rwa [LinearMap.eval_charpoly, Polynomial.eval_X_pow, Algebra.algebraMap_eq_smul_one,
    Module.End.one_eq_id, sub_neg_eq_add] at hev

omit [NumberField K] in
private lemma ringHom_intCast_matrix_det (n : ℕ)
    (e : Module.Basis (Fin n) ℤ (𝓞 K)) (x : 𝓞 K) (m : ℕ) :
    ((Algebra.norm ℤ x : ℤ) : ZMod m) =
      ((RingHom.mapMatrix (Int.castRingHom (ZMod m))).comp
        ((LinearMap.toMatrixAlgEquiv e).toRingHom.comp
          (Algebra.lmul ℤ (𝓞 K)).toRingHom) x).det := by
  have hnorm : Algebra.norm ℤ x =
      (LinearMap.toMatrixAlgEquiv e (Algebra.lmul ℤ (𝓞 K) x)).det := by
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix e]; rfl
  rw [hnorm, Int.cast_det]; rfl

private lemma primesOverNat_eq_singleton_of_mul_eq_finrank {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p)
    (hmul : ramificationIdxNat K p v * inertiaDegNat K p v = Module.finrank ℚ K) :
    primesOverNat K p = {v} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat K p
  rw [← Finset.add_sum_erase _ _ hv, hmul] at hsum
  ext w; simp only [Finset.mem_singleton]
  refine ⟨fun hw ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hv⟩
  have hpos := Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
  have hle' := Finset.single_le_sum (fun u _ ↦ Nat.zero_le
    (ramificationIdxNat K p u * inertiaDegNat K p u)) (Finset.mem_erase.mpr ⟨hne, hw⟩)
  omega

private noncomputable def residueModPrimeHom {q : ℕ} (hq : q.Prime)
    {𝔮 : HeightOneSpectrum (𝓞 K)} (h𝔮 : 𝔮 ∈ primesOverNat K q)
    (hf1 : inertiaDegNat K q 𝔮 = 1) : 𝓞 K →+* ZMod q :=
  let _ : Fact q.Prime := ⟨hq⟩
  have hcard : Nat.card (𝓞 K ⧸ 𝔮.asIdeal) = q := by
    simpa [hf1, pow_one] using natCard_quotient_pow_eq_pow_inertiaDegNat h𝔮 1
  let _ : Finite (𝓞 K ⧸ 𝔮.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
  let _ : Fintype (𝓞 K ⧸ 𝔮.asIdeal) := Fintype.ofFinite _
  let e : ZMod q ≃+* 𝓞 K ⧸ 𝔮.asIdeal :=
    ZMod.ringEquivOfPrime (𝓞 K ⧸ 𝔮.asIdeal) hq (by rw [← Nat.card_eq_fintype_card, hcard])
  e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔮.asIdeal)

private lemma residueModPrimeHom_eq_zero_iff {q : ℕ} (hq : q.Prime)
    {𝔮 : HeightOneSpectrum (𝓞 K)} (h𝔮 : 𝔮 ∈ primesOverNat K q)
    (hf1 : inertiaDegNat K q 𝔮 = 1) (x : 𝓞 K) :
    residueModPrimeHom hq h𝔮 hf1 x = 0 ↔ x ∈ 𝔮.asIdeal := by
  simp [residueModPrimeHom, Ideal.Quotient.eq_zero_iff_mem]

private lemma inertiaDeg_eq_one_and_primesOverNat_eq_singleton_of_ramificationIdx_eq_finrank
    {q : ℕ} (hq : q.Prime) {𝔮 : HeightOneSpectrum (𝓞 K)}
    (h𝔮 : 𝔮 ∈ primesOverNat K q) (hram : ramificationIdxNat K q 𝔮 = Module.finrank ℚ K) :
    inertiaDegNat K q 𝔮 = 1 ∧ primesOverNat K q = {𝔮} ∧
      Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) = 𝔮.asIdeal ^ Module.finrank ℚ K := by
  have : Fact q.Prime := ⟨hq⟩
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat K q
  set n := Module.finrank ℚ K
  have hle : ramificationIdxNat K q 𝔮 * inertiaDegNat K q 𝔮 ≤ n :=
    (Finset.single_le_sum (f := fun u ↦ ramificationIdxNat K q u * inertiaDegNat K q u)
      (fun _ _ ↦ Nat.zero_le _) h𝔮).trans hsum.le
  rw [hram] at hle
  have hf1 : inertiaDegNat K q 𝔮 = 1 := by
    have : 0 < n := Module.finrank_pos
    have := inertiaDegNat_pos h𝔮
    nlinarith
  have huniq := primesOverNat_eq_singleton_of_mul_eq_finrank hq h𝔮 (by rw [hram, hf1, mul_one])
  have hIq : Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hq.ne_zero
  have hIpow : 𝔮.asIdeal ^ n ≠ 0 :=
    pow_ne_zero n (by rw [ne_eq, Ideal.zero_eq_bot]; exact 𝔮.ne_bot)
  refine ⟨hf1, huniq, associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      hIq hIpow).mpr ?_)⟩
  have h𝔮irr : Irreducible 𝔮.asIdeal := (Ideal.prime_of_isPrime 𝔮.ne_bot 𝔮.isPrime).irreducible
  ext P
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible h𝔮irr, normalize_eq,
    Multiset.nsmul_singleton, Multiset.count_replicate]
  by_cases hP : P = 𝔮.asIdeal
  · subst hP; rw [← idealVal_def, idealVal_natCast_eq_ramificationIdxNat, hram]; simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hP)]; by_contra hcnt
    have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt))
    let w : HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hPp, by rw [← Ideal.zero_eq_bot]; exact hPp.ne_zero⟩
    have hw_cnt : idealVal w (q : 𝓞 K) ≠ 0 := by simpa [idealVal_def, w] using hcnt
    rw [idealVal_natCast_eq_ramificationIdxNat] at hw_cnt
    have hw_mem : w ∈ primesOverNat K q :=
      by_contra fun hnot ↦ hw_cnt (ramificationIdxNat_of_notMem hnot)
    exact hP (congrArg HeightOneSpectrum.asIdeal (by simpa [huniq] using hw_mem))

private lemma exists_ringHom_zmod_and_pow_eq_norm {q : ℕ} (hq : q.Prime)
    {𝔮 : HeightOneSpectrum (𝓞 K)} (h𝔮 : 𝔮 ∈ primesOverNat K q)
    (hram : ramificationIdxNat K q 𝔮 = Module.finrank ℚ K) :
    ∃ π : 𝓞 K →+* ZMod q,
      (∀ x : 𝓞 K, π x = 0 ↔ x ∈ 𝔮.asIdeal) ∧
      (∀ x : 𝓞 K, π x ^ Module.finrank ℚ K = (Algebra.norm ℤ x : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hf1, -, hspan⟩ :=
    inertiaDeg_eq_one_and_primesOverNat_eq_singleton_of_ramificationIdx_eq_finrank hq h𝔮 hram
  let π := residueModPrimeHom hq h𝔮 hf1
  refine ⟨π, residueModPrimeHom_eq_zero_iff hq h𝔮 hf1, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ZMod q) = π x := ⟨(π x).val, by simp⟩
  have hxc : x - (c : 𝓞 K) ∈ 𝔮.asIdeal := by
    rw [← residueModPrimeHom_eq_zero_iff hq h𝔮 hf1, map_sub, map_intCast, hc, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
    (hspan ▸ Ideal.pow_mem_pow hxc (Module.finrank ℚ K))
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (NumberField.RingOfIntegers.rank K)
  let Φ : 𝓞 K →+* Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) (ZMod q) :=
    (RingHom.mapMatrix (Int.castRingHom (ZMod q))).comp
      ((LinearMap.toMatrixAlgEquiv b).toRingHom.comp (Algebra.lmul ℤ (𝓞 K)).toRingHom)
  have hΦ_int (z : ℤ) : Φ (z : 𝓞 K) = (z : ZMod q) • (1 : Matrix _ _ (ZMod q)) := by
    rw [show (z : 𝓞 K) = z • (1 : 𝓞 K) by simp, map_zsmul, map_one,
      ← Int.cast_smul_eq_zsmul (ZMod q)]
  have hNpow : (Φ x - (π x) • 1) ^ Module.finrank ℚ K = 0 := by
    rw [← hc, ← hΦ_int, ← map_sub, ← map_pow, hy, map_mul,
      show (q : 𝓞 K) = ((q : ℤ) : 𝓞 K) by norm_cast, hΦ_int, Int.cast_natCast,
      ZMod.natCast_self, zero_smul, zero_mul]
  have htoLin_pow : ∀ (A : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) (ZMod q))
      (k : ℕ), Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k := fun A k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ]; rfl
  have hdet := det_smul_id_add_nilpotent (Module.finrank ℚ K) (π x)
    (Matrix.toLin' (Φ x - (π x) • 1)) ⟨_, by rw [← htoLin_pow, hNpow, map_zero]⟩
  rw [show (π x) • LinearMap.id + Matrix.toLin' (Φ x - (π x) • 1) = Matrix.toLin' (Φ x) by
      rw [map_sub, map_smul, Matrix.toLin'_one, add_sub_cancel],
    LinearMap.det_toLin'] at hdet
  rw [ringHom_intCast_matrix_det (Module.finrank ℚ K) b x q]; exact hdet.symm

/-- **No unit sum `u₁ + u₂ = 1` under a totally ramified prime `q ≥ 5`**:
if `n = Module.finrank ℚ K`, `q ≥ 5` is prime with `Nat.Coprime n (q - 1)`, and
`𝔮 ∈ primesOverNat K q` satisfies `ramificationIdxNat K q 𝔮 = n`, then there do not exist
`u₁ u₂ : (𝓞 K)ˣ` with `(u₁ : 𝓞 K) + (u₂ : 𝓞 K) = 1`. -/
theorem no_unit_sum_one_of_totally_ramified {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (Module.finrank ℚ K) (q - 1))
    {𝔮 : HeightOneSpectrum (𝓞 K)} (h𝔮 : 𝔮 ∈ primesOverNat K q)
    (hram : ramificationIdxNat K q 𝔮 = Module.finrank ℚ K) :
    ¬ ∃ u₁ u₂ : (𝓞 K)ˣ, (u₁ : 𝓞 K) + (u₂ : 𝓞 K) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨π, -, hnorm⟩ := exists_ringHom_zmod_and_pow_eq_norm hq h𝔮 hram
  rintro ⟨u₁, u₂, hu⟩
  have hsq_eq_one : ∀ u : (𝓞 K)ˣ, π (u : 𝓞 K) = 1 ∨ π (u : 𝓞 K) = -1 := fun u ↦ by
    have hpow_n : π (u : 𝓞 K) ^ (2 * Module.finrank ℚ K) = 1 := by
      rw [mul_comm, pow_mul, hnorm]
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K))) with h1 | h1 <;>
        simp [h1]
    obtain ⟨k, hk⟩ : Even (q - 1) := Nat.Odd.sub_odd (hq.odd_of_ne_two (by omega)) odd_one
    rw [← two_mul] at hk
    have hcop_k : Nat.Coprime (Module.finrank ℚ K) k :=
      (hk ▸ hcop).coprime_dvd_right (dvd_mul_left k 2)
    exact sq_eq_one_iff.mp (by
      rw [← show Nat.gcd (2 * Module.finrank ℚ K) (q - 1) = 2 by
        rw [hk, Nat.gcd_mul_left, hcop_k, mul_one]]
      exact pow_gcd_eq_one.mpr ⟨hpow_n, ZMod.pow_card_sub_one_eq_one (u.isUnit.map π).ne_zero⟩)
  have hsum : π (u₁ : 𝓞 K) + π (u₂ : 𝓞 K) = 1 := by simpa using congrArg π hu
  rcases hsq_eq_one u₁ with h1 | h1 <;> rcases hsq_eq_one u₂ with h2 | h2 <;> rw [h1, h2] at hsum
  · exact one_ne_zero (by linear_combination hsum : (1 : ZMod q) = 0)
  · exact zero_ne_one (by rwa [add_neg_cancel] at hsum)
  · exact zero_ne_one (by rwa [neg_add_cancel] at hsum)
  · have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp
      (by linear_combination -hsum : ((3 : ℕ) : ZMod q) = 0))
    omega

/-- **Dyadic `S`-unit bound under a totally ramified odd-coprime prime `q ≥ 5`**:
suppose `q ≥ 5` is prime with `Nat.Coprime (Module.finrank ℚ K) (q - 1)`, `𝔮 ∈ primesOverNat K q`
has `ramificationIdxNat K q 𝔮 = Module.finrank ℚ K`, and `dyadicPrimes K = {v₀}`. Then:
(a) every `(λ, μ) ∈ unitEquationSolutions K (dyadicPrimes K)` satisfies
    `max |ordVal v₀ λ| |ordVal v₀ μ| < 2 * (ramificationIdxNat K 2 v₀ : ℤ)`;
(b) if `ramificationIdxNat K 2 v₀ = 1` (so `v₀` is inert), then
    `max |ordVal v₀ λ| |ordVal v₀ μ| = 1` and `ordVal v₀ (λ * μ) ≡ ordVal v₀ (2 : K) [ZMOD 3]`. -/
theorem odd_degree_dyadicUnitBound {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (Module.finrank ℚ K) (q - 1))
    {𝔮 : HeightOneSpectrum (𝓞 K)} (h𝔮 : 𝔮 ∈ primesOverNat K q)
    (hram : ramificationIdxNat K q 𝔮 = Module.finrank ℚ K)
    {v₀ : HeightOneSpectrum (𝓞 K)} (hdyad : dyadicPrimes K = {v₀}) :
    (∀ p ∈ unitEquationSolutions K (dyadicPrimes K),
      max |ordVal v₀ p.1| |ordVal v₀ p.2| < 2 * (ramificationIdxNat K 2 v₀ : ℤ)) ∧
    (ramificationIdxNat K 2 v₀ = 1 →
      ∀ p ∈ unitEquationSolutions K (dyadicPrimes K),
        max |ordVal v₀ p.1| |ordVal v₀ p.2| = 1 ∧
        ordVal v₀ (p.1 * p.2) ≡ ordVal v₀ (2 : K) [ZMOD 3]) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hpart_a : ∀ p ∈ unitEquationSolutions K (dyadicPrimes K),
      max |ordVal v₀ p.1| |ordVal v₀ p.2| < 2 * (ramificationIdxNat K 2 v₀ : ℤ) := fun p hp ↦ by
    obtain ⟨a, u, hsol, ha0, hu0, hmax, -⟩ :=
      exists_integral_unitEquationSolution_of_unique_dyadicPrime hdyad hp
    rw [← hmax, hu0, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg ha0]
    by_contra hge; push Not at hge
    rcases mem_unitEquationSolutions_iff.mp hsol with ⟨lam1, -, hlam, -, hsumK⟩
    dsimp only at hlam hsumK
    have ha_ne : a ≠ 0 := fun h0 ↦ (lam1 : Kˣ).ne_zero (by rw [hlam, h0]; simp)
    have hasum : a + (u : 𝓞 K) = 1 := RingOfIntegers.coe_injective (by simpa using hsumK)
    obtain ⟨b, hb⟩ : ((2 ^ 2 : ℕ) : 𝓞 K) ∣ a := by
      rw [two_pow_dvd_iff_forall_dyadicPrimes ha_ne 2]
      rintro v hv; rw [hdyad, Set.mem_singleton_iff] at hv; subst hv; exact hge
    have hu_eq : (u : 𝓞 K) = 1 - ((4 : ℤ) : 𝓞 K) * b := by
      rw [show ((4 : ℤ) : 𝓞 K) = ((2 ^ 2 : ℕ) : 𝓞 K) by norm_num, ← hb]; linear_combination hasum
    have hnorm4 : (Algebra.norm ℤ (u : 𝓞 K) : ZMod 4) = 1 := by
      let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) (NumberField.RingOfIntegers.rank K)
      rw [ringHom_intCast_matrix_det (Module.finrank ℚ K) e (u : 𝓞 K) 4, hu_eq, map_sub,
        map_one, map_mul, show ((4 : ℤ) : 𝓞 K) = (4 : ℤ) • (1 : 𝓞 K) by simp, map_zsmul,
        map_one, ← Int.cast_smul_eq_zsmul (ZMod 4), show ((4 : ℤ) : ZMod 4) = 0 from rfl,
        zero_smul, zero_mul, sub_zero, Matrix.det_one]
    have hnorm1 : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K))) with h1 | hm1
      · exact h1
      · rw [hm1] at hnorm4; exact absurd hnorm4 (by decide)
    obtain ⟨π, hπ_zero, hπ_norm⟩ := exists_ringHom_zmod_and_pow_eq_norm hq h𝔮 hram
    have hπu1 : π (u : 𝓞 K) = 1 := by
      have hg := pow_gcd_eq_one.mpr ⟨by rw [hπ_norm, hnorm1, Int.cast_one],
        ZMod.pow_card_sub_one_eq_one (u.isUnit.map π).ne_zero⟩
      rwa [hcop, pow_one] at hg
    have ha_mem : a ∈ 𝔮.asIdeal := by
      rw [← hπ_zero, show a = 1 - (u : 𝓞 K) by linear_combination hasum, map_sub, map_one,
        hπu1, sub_self]
    have h𝔮_not : 𝔮 ∉ dyadicPrimes K := fun hmem ↦ by
      rw [hdyad, Set.mem_singleton_iff] at hmem
      have h2 : 𝔮 ∈ primesOverNat K 2 :=
        mem_dyadicPrimes_iff.mp (hmem ▸ hdyad ▸ Set.mem_singleton v₀)
      have h2q : (2 : ℤ) ∈ Ideal.span ({(q : ℤ)} : Set ℤ) := by
        rw [(mem_primesOverNat_iff.mp h𝔮).over, ← (mem_primesOverNat_iff.mp h2).over]
        exact Ideal.subset_span rfl
      exact absurd (Int.le_of_dvd (by decide) (Ideal.mem_span_singleton.mp h2q)) (by omega)
    have ha_ord0 : ordVal 𝔮 (a : K) = 0 := hlam ▸ ordVal_eq_zero_of_notMem_unit lam1 h𝔮_not
    rw [ordVal_coe_ringOfIntegers 𝔮 ha_ne] at ha_ord0
    have h1_le : 1 ≤ idealVal 𝔮 a :=
      (mem_pow_iff_le_idealVal 𝔮 ha_ne 1).mp (by simpa using ha_mem)
    omega
  refine ⟨hpart_a, fun he1 p hp ↦ ?_⟩
  obtain ⟨a, u, hsol, ha0, hu0, hmax, hmod⟩ :=
    exists_integral_unitEquationSolution_of_unique_dyadicPrime hdyad hp
  have hlt := hpart_a p hp; rw [he1, Nat.cast_one, mul_one] at hlt
  rw [← hmax, hu0, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg ha0] at hlt ⊢
  rcases mem_unitEquationSolutions_iff.mp hsol with ⟨lam1, -, hlam, -, hsumK⟩
  dsimp only at hlam hsumK
  have ha1 : ordVal v₀ (a : K) = 1 := by_contra fun hne1 ↦ by
    obtain ⟨u₁, hu₁⟩ := exists_unit_ringOfIntegers_of_forall_ordVal_eq_zero
      (hlam ▸ (lam1 : Kˣ).ne_zero) fun w ↦
      if hw : w = v₀ then hw ▸ (by omega : ordVal v₀ (a : K) = 0)
      else hlam ▸ ordVal_eq_zero_of_notMem_unit lam1 (by rw [hdyad]; exact hw)
    exact no_unit_sum_one_of_totally_ramified hq hq5 hcop h𝔮 hram
      ⟨u₁, u, RingOfIntegers.coe_injective (by simpa [hu₁] using hsumK)⟩
  refine ⟨ha1, ?_⟩
  rw [ordVal_two_eq_ramificationIdxNat, he1, Nat.cast_one]
  exact hmod.trans (by
    rw [ordVal_mul v₀ (hlam ▸ (lam1 : Kˣ).ne_zero) (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero),
      ha1, hu0, add_zero])

end TotallyRamifiedCriteria

/-! ### Part 3: Real quadratic fields `ℚ(√d)` with prime `d ≡ 5 (mod 8)` -/

section RealQuadraticModEightEqFive

private lemma exists_eq_int_add_int_mul_halfGen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) (z : 𝓞 K) :
    ∃ x y : ℤ, z = (x : 𝓞 K) + (y : 𝓞 K) * halfGen hmin hd4 := by
  have hz : z ∈ Algebra.adjoin ℤ {halfGen hmin hd4} := by
    rw [adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4]; trivial
  set ω := halfGen hmin hd4
  have hω2 : ω ^ 2 = ω - (((1 - d) / 4 : ℤ) : 𝓞 K) := by
    have ha := minpoly.aeval ℤ ω
    rw [minpoly_halfGen hmin hd4] at ha
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at ha
    rw [eq_intCast] at ha; linear_combination ha
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ rfl; exact ⟨0, 1, by simp⟩
  · intro r; exact ⟨r, 0, by simp⟩
  · rintro _ _ _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    refine ⟨x₁ * x₂ - y₁ * y₂ * ((1 - d) / 4), x₁ * y₂ + y₁ * x₂ + y₁ * y₂, ?_⟩
    push_cast; linear_combination (y₁ : 𝓞 K) * (y₂ : 𝓞 K) * hω2

private lemma norm_int_add_mul_halfGen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) (x y : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 K) + (y : 𝓞 K) * halfGen hmin hd4) =
      x ^ 2 + x * y + ((1 - d) / 4) * y ^ 2 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have hcoe : (((x : 𝓞 K) + (y : 𝓞 K) * halfGen hmin hd4 : 𝓞 K) : K) =
      algebraMap ℚ K ((x : ℚ) + (y : ℚ) / 2) + algebraMap ℚ K ((y : ℚ) / 2) * (θ : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap, coe_halfGen, eq_ratCast, eq_ratCast]
    push_cast; ring
  rw [hcoe, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K,
    trace_gen_eq_zero hmin, Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq
      (gen_notMem_range hmin) (coe_gen_sq_ratCast hmin)]
  have h4q : (4 : ℚ) * (((1 - d) / 4 : ℤ) : ℚ) = 1 - (d : ℚ) := by
    exact_mod_cast (by omega : 4 * ((1 - d) / 4) = 1 - d)
  push_cast; linear_combination -(1 / 4 : ℚ) * (y : ℚ) ^ 2 * h4q

private lemma two_dvd_of_four_dvd_mul_sq {d y : ℤ} (hd4 : d % 4 = 1)
    (h4 : (4 : ℤ) ∣ d * y ^ 2) : (2 : ℤ) ∣ y := by
  by_contra hnot
  rcases h4 with ⟨k, hk⟩
  rw [show d = 4 * (d / 4) + 1 by omega, show y = 2 * (y / 2) + 1 by omega] at hk
  have : 4 * k - 4 * ((d / 4) * (2 * (y / 2) + 1) ^ 2 + (y / 2) ^ 2 + (y / 2)) = 1 := by
    linear_combination -hk
  omega

private lemma zmod2_sq_sub_self (z : ZMod 2) : z ^ 2 - z = 0 := by revert z; decide

private lemma zmod8_no_five_mul_sq (r s : ZMod 8) (hs : s = 1 ∨ s = -1) : 5 * r ^ 2 ≠ s := by
  rcases hs with rfl | rfl <;> revert r <;> decide

/-- **Odd narrow and ordinary class number for `ℚ(√d)` with prime `d ≡ 5 (mod 8)`**:
when `d > 0` is a prime congruent to `5` modulo `8`, `K = ℚ(√d)` has exactly one ramified prime,
so its narrow `2`-rank vanishes and both `Nat.card (NarrowClassGroup K)` and
`NumberField.classNumber K` are odd. -/
theorem exists_odd_narrowClassNumber_of_prime_mod_eight_eq_five
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_prime : d.natAbs.Prime) (hd_pos : 0 < d) (hd_mod : d % 8 = 5) :
    Odd (Nat.card (NarrowClassGroup K)) ∧ Odd (NumberField.classNumber K) := by
  have hsf : Squarefree d := (Int.prime_iff_natAbs_prime.mpr hd_prime).squarefree
  have hodd_p : Odd d.natAbs := Nat.odd_iff.mpr (by omega)
  have hD := TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hd_prime hodd_p
  have hrad : TauCeti.Multiquadratic.primeDiscriminantRadicand
      (TauCeti.Multiquadratic.oddPrimeDiscriminant d.natAbs) = d := by
    rw [TauCeti.Multiquadratic.primeDiscriminantRadicand_oddPrimeDiscriminant hodd_p,
      TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one (by omega),
      Int.natAbs_of_nonneg hd_pos.le]
  have hram := TauCeti.Multiquadratic.ramifiedPrimes_eq_singleton hD
    (hmin.trans (by rw [hrad])) hgen
  have hcard1 : Nat.card {C : NarrowClassGroup K // C ^ 2 = 1} = 1 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
      TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf,
      hram, Set.ncard_singleton, Nat.sub_self, pow_zero]
  have hodd_narrow : Odd (Nat.card (NarrowClassGroup K)) := by
    by_contra hnot
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨C, hC⟩ := exists_prime_orderOf_dvd_card' (G := NarrowClassGroup K) 2
      (Nat.not_odd_iff_even.mp hnot).two_dvd
    have hC1 : C = 1 := congrArg Subtype.val (@Subsingleton.elim _
      (Nat.card_eq_one_iff_unique.mp hcard1).1
      ⟨C, by rw [← hC, pow_orderOf_eq_one]⟩ ⟨1, one_pow 2⟩)
    rw [hC1, orderOf_one] at hC; norm_num at hC
  refine ⟨hodd_narrow, ?_⟩
  have hdiv : NumberField.classNumber K ∣ Nat.card (NarrowClassGroup K) := by
    rw [NarrowClassGroup.card_eq_card_classGroup_mul_card_ker, NumberField.classNumber,
      Nat.card_eq_fintype_card]; exact dvd_mul_right _ _
  rcases hdiv with ⟨m, hm⟩; exact (Nat.odd_mul.mp (hm ▸ hodd_narrow)).1

/-- **Inertness of `2` for `d ≡ 5 (mod 8)`**: in `K = ℚ(√d)` with `d ≡ 5 (mod 8)`, there is a
unique dyadic prime `v₀` of `𝓞 K`, with `ramificationIdxNat K 2 v₀ = 1` and
`inertiaDegNat K 2 v₀ = 2`. -/
theorem dyadicPrimes_eq_singleton_of_prime_mod_eight_eq_five
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_mod : d % 8 = 5) :
    ∃ v₀ : HeightOneSpectrum (𝓞 K),
      dyadicPrimes K = {v₀} ∧ ramificationIdxNat K 2 v₀ = 1 ∧ inertiaDegNat K 2 v₀ = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v₀, hv₀⟩ := nonempty_dyadicPrimes K
  have hv₀_p : v₀ ∈ primesOverNat K 2 := mem_dyadicPrimes_iff.mp hv₀
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat K 2
  rw [finrank_rat_eq_two hmin hgen] at hsum
  have hf_ne1 : inertiaDegNat K 2 v₀ ≠ 1 := fun hf1 ↦ by
    let π := residueModPrimeHom Nat.prime_two hv₀_p hf1
    have hd4 : d % 4 = 1 := by omega
    have hω_aeval := minpoly.aeval ℤ (halfGen hmin hd4)
    rw [minpoly_halfGen hmin hd4] at hω_aeval
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hω_aeval
    rw [eq_intCast] at hω_aeval
    have hπ := congrArg π hω_aeval
    rw [map_add, map_sub, map_pow, map_intCast, map_zero] at hπ
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 - d) / 4 = 2 * k + 1 := ⟨(1 - d) / 8, by omega⟩
    have hc1 : (((1 - d) / 4 : ℤ) : ZMod 2) = 1 := by
      rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
    rw [zmod2_sq_sub_self (π _), zero_add, hc1] at hπ; exact one_ne_zero hπ
  have hepos : 0 < ramificationIdxNat K 2 v₀ := ramificationIdxNat_pos hv₀_p
  have hle : ramificationIdxNat K 2 v₀ * inertiaDegNat K 2 v₀ ≤ 2 :=
    (Finset.single_le_sum (f := fun u ↦ ramificationIdxNat K 2 u * inertiaDegNat K 2 u)
      (fun _ _ ↦ Nat.zero_le _) hv₀_p).trans hsum.le
  have hf2 : inertiaDegNat K 2 v₀ = 2 := by
    have : inertiaDegNat K 2 v₀ ≤ 2 :=
      le_trans (by simpa using Nat.mul_le_mul_right (inertiaDegNat K 2 v₀) hepos) hle
    have := inertiaDegNat_pos hv₀_p; omega
  have he1 : ramificationIdxNat K 2 v₀ = 1 := by nlinarith
  have huniq := primesOverNat_eq_singleton_of_mul_eq_finrank Nat.prime_two hv₀_p
    (by rw [finrank_rat_eq_two hmin hgen, he1, hf2])
  refine ⟨v₀, ?_, he1, hf2⟩
  ext w; rw [mem_dyadicPrimes_iff, huniq, Finset.mem_singleton, Set.mem_singleton_iff]

private lemma integral_dyadic_unitEquation_coords
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd_mod : d % 8 = 5)
    {v₀ : HeightOneSpectrum (𝓞 K)} (hdyad : dyadicPrimes K = {v₀})
    (he1 : ramificationIdxNat K 2 v₀ = 1) {a : 𝓞 K} {u : (𝓞 K)ˣ}
    (hsol : ((a : K), ((u : 𝓞 K) : K)) ∈ unitEquationSolutions K (dyadicPrimes K))
    (ha0 : 0 ≤ ordVal v₀ (a : K)) :
    ordVal v₀ (a : K) ≤ 2 ∧ (5 < d → a = 2 ∧ u = -1) := by
  rcases mem_unitEquationSolutions_iff.mp hsol with ⟨lam1, -, hlam, -, hsumK⟩
  dsimp only at hlam hsumK
  have ha_ne : a ≠ 0 := fun h0 ↦ (lam1 : Kˣ).ne_zero (by rw [hlam, h0]; simp)
  have hasum : a + (u : 𝓞 K) = 1 := RingOfIntegers.coe_injective (by simpa using hsumK)
  set k : ℕ := (ordVal v₀ (a : K)).natAbs
  have hk_eq : (k : ℤ) = ordVal v₀ (a : K) := Int.natAbs_of_nonneg ha0
  obtain ⟨b, hb⟩ : ((2 ^ k : ℕ) : 𝓞 K) ∣ a := by
    rw [two_pow_dvd_iff_forall_dyadicPrimes ha_ne k]
    rintro v hv; rw [hdyad, Set.mem_singleton_iff] at hv; subst hv
    rw [he1, Nat.cast_one, mul_one, hk_eq]
  have hb_ne : b ≠ 0 := fun h0 ↦ ha_ne (by rw [hb, h0, mul_zero])
  obtain ⟨u₁, hu₁⟩ := exists_unit_ringOfIntegers_of_forall_ordVal_eq_zero
    (RingOfIntegers.coe_ne_zero_iff.mpr hb_ne) fun w ↦ by
    have haK : (a : K) = (2 : K) ^ k * (b : K) := by rw [hb]; push_cast; rfl
    have hord := congrArg (ordVal w) haK
    rw [ordVal_mul w (pow_ne_zero k two_ne_zero) (RingOfIntegers.coe_ne_zero_iff.mpr hb_ne),
      ordVal_pow, ordVal_two_eq_ramificationIdxNat] at hord
    by_cases hw : w = v₀
    · subst hw; rw [he1, Nat.cast_one, mul_one] at hord; linarith [hk_eq]
    · have ha0w : ordVal w (a : K) = 0 :=
        hlam ▸ ordVal_eq_zero_of_notMem_unit lam1 (by rw [hdyad]; exact hw)
      rw [ramificationIdxNat_of_notMem (by rw [← mem_dyadicPrimes_iff, hdyad]; exact hw),
        Nat.cast_zero, mul_zero, zero_add, ha0w] at hord; exact hord.symm
  have hbu₁ : b = (u₁ : 𝓞 K) := RingOfIntegers.coe_injective hu₁.symm
  have hd4 : d % 4 = 1 := by omega
  obtain ⟨x₀, y₀, hx0y0⟩ := exists_eq_int_add_int_mul_halfGen hmin hgen hsf hd4 (u₁ : 𝓞 K)
  set ω := halfGen hmin hd4
  set s₁ : ℤ := Algebra.norm ℤ (u₁ : 𝓞 K); set s₂ : ℤ := Algebra.norm ℤ (u : 𝓞 K)
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := Int.isUnit_iff.mp (u₁.isUnit.map (Algebra.norm ℤ (S := 𝓞 K)))
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K)))
  have hs₁_eq : s₁ = x₀ ^ 2 + x₀ * y₀ + ((1 - d) / 4) * y₀ ^ 2 := by
    dsimp only [s₁]; rw [hx0y0]; exact norm_int_add_mul_halfGen hmin hgen hd4 x₀ y₀
  set A : ℤ := 2 * x₀ + y₀
  have hPell : A ^ 2 - d * y₀ ^ 2 = 4 * s₁ := by
    have h4 : 4 * ((1 - d) / 4) = 1 - d := by omega
    rw [hs₁_eq]; linear_combination -y₀ ^ 2 * h4
  have hu_repr : (u : 𝓞 K) =
      ((1 - (2 : ℤ) ^ k * x₀ : ℤ) : 𝓞 K) + ((-(2 : ℤ) ^ k * y₀ : ℤ) : 𝓞 K) * ω := by
    have ha2 : a = ((2 ^ k : ℕ) : 𝓞 K) * ((x₀ : 𝓞 K) + (y₀ : 𝓞 K) * ω) := by rw [hb, hbu₁, hx0y0]
    push_cast at ha2 ⊢; linear_combination hasum - ha2
  have hs₂_eq : s₂ = 1 - (2 : ℤ) ^ k * A + (2 : ℤ) ^ (2 * k) * s₁ := by
    rw [show s₂ = Algebra.norm ℤ (u : 𝓞 K) from rfl, hu_repr,
      norm_int_add_mul_halfGen hmin hgen hd4, hs₁_eq, two_mul, pow_add]; ring
  have hk_le : k ≤ 2 := by
    by_contra hk3; push Not at hk3
    have h8dvd : (8 : ℤ) ∣ (2 : ℤ) ^ k :=
      ⟨(2 : ℤ) ^ (k - 3), by rw [← show 3 + (k - 3) = k by omega, pow_add]; norm_num⟩
    rcases hs₂ with hs2_1 | hs2_m1
    · rw [hs2_1] at hs₂_eq
      have hA : A = (2 : ℤ) ^ k * s₁ := mul_left_cancel₀ (by positivity)
        (by rw [← mul_assoc, ← pow_add, ← two_mul]; linear_combination hs₂_eq :
          (2 : ℤ) ^ k * A = (2 : ℤ) ^ k * ((2 : ℤ) ^ k * s₁))
      have hs1sq : s₁ ^ 2 = 1 := by rcases hs₁ with h | h <;> rw [h] <;> norm_num
      have hdy : d * y₀ ^ 2 = (2 : ℤ) ^ (2 * k) - 4 * s₁ := by
        rw [hA] at hPell; linear_combination -hPell + (2 : ℤ) ^ (2 * k) * hs1sq
      have hpow4 : (4 : ℤ) * (2 : ℤ) ^ (2 * k - 2) = (2 : ℤ) ^ (2 * k) := by
        rw [← show 2 + (2 * k - 2) = 2 * k by omega, pow_add]; norm_num
      obtain ⟨z, hz_eq⟩ := two_dvd_of_four_dvd_mul_sq hd4
        (by rw [hdy, ← hpow4]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))
      rw [hz_eq] at hdy
      have hdz : d * z ^ 2 = (2 : ℤ) ^ (2 * k - 2) - s₁ :=
        mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hdy - hpow4)
      obtain ⟨m, hm⟩ : (8 : ℤ) ∣ (2 : ℤ) ^ (2 * k - 2) :=
        ⟨(2 : ℤ) ^ (2 * k - 5), by
          rw [← show 3 + (2 * k - 5) = 2 * k - 2 by omega, pow_add]; norm_num⟩
      have hdz8 := congrArg (Int.cast (R := ZMod 8)) hdz
      have hd8 : (d : ZMod 8) = 5 := by
        rw [show d = 8 * (d / 8) + 5 by omega]; push_cast; simp [show (8 : ZMod 8) = 0 from rfl]
      have hpow8 : (((2 : ℤ) ^ (2 * k - 2) : ℤ) : ZMod 8) = 0 := by
        rw [hm, Int.cast_mul, show ((8 : ℤ) : ZMod 8) = 0 from rfl, zero_mul]
      rw [Int.cast_mul, Int.cast_pow, hd8, Int.cast_sub, hpow8, zero_sub] at hdz8
      rcases hs₁ with h1 | h1 <;> rw [h1] at hdz8
      · exact zmod8_no_five_mul_sq _ _ (Or.inr rfl) (by simpa using hdz8)
      · exact zmod8_no_five_mul_sq _ _ (Or.inl rfl) (by simpa using hdz8)
    · have h2eq : (2 : ℤ) = (2 : ℤ) ^ k * (A - (2 : ℤ) ^ k * s₁) := by
        rw [mul_sub, ← mul_assoc, ← pow_add, ← two_mul]; linarith [hs₂_eq, hs2_m1]
      have hdvd : (8 : ℤ) ∣ 2 := by rw [h2eq]; exact dvd_mul_of_dvd_left h8dvd _
      have := Int.le_of_dvd (by decide) hdvd; omega
  refine ⟨by omega, fun hd5 ↦ ?_⟩
  have hdz_gt : ∀ z : ℤ, d * z ^ 2 ≤ 8 → z = 0 := fun z hz ↦ by_contra fun hz0 ↦ by
    have h1 : 1 ≤ z ^ 2 := by rcases (by omega : z ≤ -1 ∨ 1 ≤ z) with h | h <;> nlinarith
    have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ d); omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk0 | hk1 | hk2
  · exfalso; simp only [hk0, pow_zero, mul_zero, one_mul] at hs₂_eq
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;>
    { rw [h1] at hs₂_eq hPell; rw [h2] at hs₂_eq; rw [hdz_gt y₀ (by nlinarith)] at hPell
      have hA : A = 1 ∨ A = 3 ∨ A = -1 := by omega
      rcases hA with hA | hA | hA <;> rw [hA] at hPell <;> norm_num at hPell }
  · rw [hk1, pow_one, mul_one] at hs₂_eq
    have hy0 : y₀ = 0 := by
      rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;>
      { rw [h1] at hs₂_eq hPell; rw [h2] at hs₂_eq; exact hdz_gt y₀ (by nlinarith) }
    rw [hy0] at hPell
    rcases hs₁ with h1 | h1
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by linear_combination hPell + 4 * h1 : A ^ 2 = (2 : ℤ) ^ 2) with hA | hA
      · have hx0 : x₀ = 1 := by omega
        have ha_eq : a = 2 := by
          have hu1_eq : (u₁ : 𝓞 K) = 1 := by rw [hx0y0, hx0, hy0]; simp
          rw [hb, hbu₁, hu1_eq, hk1]; norm_num
        exact ⟨ha_eq, Units.ext (by
          rw [Units.val_neg, Units.val_one]; linear_combination hasum - ha_eq)⟩
      · rcases hs₂ with h2 | h2 <;> omega
    · rw [h1] at hPell; nlinarith
  · exfalso; rw [hk2] at hs₂_eq; norm_num at hs₂_eq
    have hs2_1 : s₂ = 1 := by rcases hs₂ with h2 | h2 <;> omega
    have hA : A = 4 * s₁ := by omega
    have hA2 : A ^ 2 = 16 := by rcases hs₁ with h1 | h1 <;> rw [h1] at hA <;> nlinarith
    obtain ⟨z, hz_eq⟩ := two_dvd_of_four_dvd_mul_sq (y := y₀) hd4
      ⟨4 - s₁, by linear_combination -hPell + hA2⟩
    have hz0 := hdz_gt z (by rw [hz_eq] at hPell; rcases hs₁ with h1 | h1 <;> nlinarith)
    rw [hz_eq, hz0] at hPell; rcases hs₁ with h1 | h1 <;> omega

private lemma unitEquationSolution_of_add_one_eq_sq
    {K : Type*} [Field K] [NumberField K]
    (α : (dyadicPrimes K).unit K) (γ : (dyadicPrimes K).integer K)
    (heq : ((α : Kˣ) : K) + 1 = (γ : K) ^ 2) :
    (((γ : K) + 1) / 2, (1 - (γ : K)) / 2) ∈ unitEquationSolutions K (dyadicPrimes K) ∧
      ((α : Kˣ) : K) = -4 * (((γ : K) + 1) / 2) * ((1 - (γ : K)) / 2) := by
  set lam : K := ((γ : K) + 1) / 2; set μ : K := (1 - (γ : K)) / 2
  have hprod : ((α : Kˣ) : K) = -4 * lam * μ := by
    rw [← add_sub_cancel_right ((α : Kˣ) : K) 1, heq]; ring
  have hα_ne : ((α : Kˣ) : K) ≠ 0 := (α : Kˣ).ne_zero
  have hlam_ne : lam ≠ 0 := fun h ↦ hα_ne (by rw [hprod, h, mul_zero, zero_mul])
  have hμ_ne : μ ≠ 0 := fun h ↦ hα_ne (by rw [hprod, h, mul_zero])
  have hle_lam : ∀ w ∉ dyadicPrimes K, w.valuation K lam ≤ 1 := fun w hw ↦ by
    rw [show lam = ((γ : K) + 1) / 2 from rfl, map_div₀,
      two_valuation_eq_one_of_notMem_dyadicPrimes hw, div_one]
    exact ((w.valuation K).map_add_le_max' (γ : K) 1).trans
      (max_le (Set.integer_valuation_le_one (dyadicPrimes K) K γ hw) (by simp))
  have hle_μ : ∀ w ∉ dyadicPrimes K, w.valuation K μ ≤ 1 := fun w hw ↦ by
    rw [show μ = (1 - (γ : K)) / 2 from rfl, map_div₀,
      two_valuation_eq_one_of_notMem_dyadicPrimes hw, div_one, sub_eq_add_neg]
    exact ((w.valuation K).map_add_le_max' 1 (-(γ : K))).trans
      (max_le (by simp) (by simpa using Set.integer_valuation_le_one (dyadicPrimes K) K γ hw))
  have hprod_val : ∀ w ∉ dyadicPrimes K, w.valuation K lam * w.valuation K μ = 1 := fun w hw ↦ by
    have h4v : w.valuation K (-4 : K) = 1 := by
      rw [Valuation.map_neg, show (4 : K) = (2 : K) ^ 2 by norm_num, map_pow,
        two_valuation_eq_one_of_notMem_dyadicPrimes hw, one_pow]
    have hmul := congrArg (w.valuation K) hprod
    rw [mul_assoc, map_mul, map_mul, Set.unit_valuation_eq_one (dyadicPrimes K) K α hw,
      h4v, one_mul] at hmul; exact hmul.symm
  have hmem_unit : ∀ {a b : K} (ha : a ≠ 0), (∀ w ∉ dyadicPrimes K, w.valuation K a ≤ 1) →
      (∀ w ∉ dyadicPrimes K, w.valuation K b ≤ 1) →
      (∀ w ∉ dyadicPrimes K, w.valuation K a * w.valuation K b = 1) →
      Units.mk0 a ha ∈ (dyadicPrimes K).unit K := fun {a b} ha h1 h2 hp ↦
    (Set.mem_unit_iff (dyadicPrimes K) K).mpr fun w hw ↦ le_antisymm (h1 w hw)
      (by
        have hm := mul_le_mul' (le_refl (w.valuation K a)) (h2 w hw)
        rwa [mul_one, hp w hw] at hm)
  exact ⟨mem_unitEquationSolutions_iff.mpr
    ⟨⟨Units.mk0 lam hlam_ne, hmem_unit hlam_ne hle_lam hle_μ hprod_val⟩,
     ⟨Units.mk0 μ hμ_ne, hmem_unit hμ_ne hle_μ hle_lam
        (fun w hw ↦ by rw [mul_comm]; exact hprod_val w hw)⟩, rfl, rfl, by
      dsimp only [lam, μ]; ring⟩, hprod⟩

/-- **Dyadic `S`-unit bounds and exact solutions for `ℚ(√d)` with prime `d ≡ 5 (mod 8)`**:
suppose `dyadicPrimes K = {v₀}`. Then:
(a) for every prime `d ≡ 5 (mod 8)` (including `d = 5`), every solution `(λ, μ)` to the dyadic
    `S`-unit equation satisfies `max |ordVal v₀ λ| |ordVal v₀ μ| ≤ 2`, and every
    `α ∈ (dyadicPrimes K).unit K`, `γ ∈ (dyadicPrimes K).integer K` with `α + 1 = γ ^ 2`
    satisfies `|ordVal v₀ α| ≤ 6`;
(b) when `5 < d`, `unitEquationSolutions K (dyadicPrimes K) = {(-1, 2), (2, -1), (1/2, 1/2)}`,
    hence every `α + 1 = γ ^ 2` satisfies `α ∈ {-1, 8}`, `|ordVal v₀ α| ≤ 3`, and
    `(3 : ℤ) ∣ ordVal v₀ α`. -/
theorem has_unitEquation_solutions_of_prime_mod_eight_eq_five
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_prime : d.natAbs.Prime) (hd_mod : d % 8 = 5)
    {v₀ : HeightOneSpectrum (𝓞 K)} (hdyad : dyadicPrimes K = {v₀}) :
    ((∀ p ∈ unitEquationSolutions K (dyadicPrimes K),
        max |ordVal v₀ p.1| |ordVal v₀ p.2| ≤ 2) ∧
      (∀ (α : (dyadicPrimes K).unit K) (γ : (dyadicPrimes K).integer K),
        ((α : Kˣ) : K) + 1 = (γ : K) ^ 2 → |ordVal v₀ ((α : Kˣ) : K)| ≤ 6)) ∧
    (5 < d →
      unitEquationSolutions K (dyadicPrimes K) =
        {(-1, 2), (2, -1), ((1 / 2 : K), (1 / 2 : K))} ∧
      (∀ (α : (dyadicPrimes K).unit K) (γ : (dyadicPrimes K).integer K),
        ((α : Kˣ) : K) + 1 = (γ : K) ^ 2 →
          (((α : Kˣ) : K) = -1 ∨ ((α : Kˣ) : K) = 8) ∧
          |ordVal v₀ ((α : Kˣ) : K)| ≤ 3 ∧ (3 : ℤ) ∣ ordVal v₀ ((α : Kˣ) : K))) := by
  have hsf : Squarefree d := (Int.prime_iff_natAbs_prime.mpr hd_prime).squarefree
  obtain ⟨v₁, hv1_dyad, he1, -⟩ :=
    dyadicPrimes_eq_singleton_of_prime_mod_eight_eq_five hmin hgen hd_mod
  have hv0_eq : v₀ = v₁ := Set.singleton_eq_singleton_iff.mp (hdyad.symm.trans hv1_dyad)
  subst hv0_eq
  have hpart_a_sol : ∀ p ∈ unitEquationSolutions K (dyadicPrimes K),
      max |ordVal v₀ p.1| |ordVal v₀ p.2| ≤ 2 := fun p hp ↦ by
    obtain ⟨a, u, hsol, ha0, hu0, hmax, -⟩ :=
      exists_integral_unitEquationSolution_of_unique_dyadicPrime hdyad hp
    rw [← hmax, hu0, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg ha0]
    exact (integral_dyadic_unitEquation_coords hmin hgen hsf hd_mod hdyad he1 hsol ha0).1
  have hpart_a_sq : ∀ (α : (dyadicPrimes K).unit K) (γ : (dyadicPrimes K).integer K),
      ((α : Kˣ) : K) + 1 = (γ : K) ^ 2 → |ordVal v₀ ((α : Kˣ) : K)| ≤ 6 := fun α γ heq ↦ by
    obtain ⟨hsol, hprod⟩ := unitEquationSolution_of_add_one_eq_sq α γ heq
    have hle := hpart_a_sol _ hsol
    have h1 := abs_le.mp (le_trans (le_max_left _ _) hle)
    have h2 := abs_le.mp (le_trans (le_max_right _ _) hle)
    dsimp only at h1 h2
    have hα_ne : ((α : Kˣ) : K) ≠ 0 := (α : Kˣ).ne_zero
    have hlam_ne : ((γ : K) + 1) / 2 ≠ 0 := fun h0 ↦ hα_ne (by rw [hprod, h0, mul_zero, zero_mul])
    have hμ_ne : (1 - (γ : K)) / 2 ≠ 0 := fun h0 ↦ hα_ne (by rw [hprod, h0, mul_zero])
    have hord_α : ordVal v₀ ((α : Kˣ) : K) =
        2 + ordVal v₀ (((γ : K) + 1) / 2) + ordVal v₀ ((1 - (γ : K)) / 2) := by
      rw [hprod, ordVal_mul v₀ (mul_ne_zero (by norm_num) hlam_ne) hμ_ne,
        ordVal_mul v₀ (by norm_num) hlam_ne, show (-4 : K) = -((2 : K) ^ 2) by norm_num,
        ordVal_neg, ordVal_pow, ordVal_two_eq_ramificationIdxNat, he1]; norm_num
    rw [hord_α]; exact abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨⟨hpart_a_sol, hpart_a_sq⟩, fun hd5 ↦ ?_⟩
  have hsol_eq : unitEquationSolutions K (dyadicPrimes K) =
      {(-1, 2), (2, -1), ((1 / 2 : K), (1 / 2 : K))} := by
    ext ⟨x, y⟩; constructor
    · intro h
      obtain ⟨⟨x', y'⟩, hp_mem, a, u, ha, hu, hp_sol, ha0, -, -, -⟩ :=
        exists_s3_orbit_integral_of_unique_dyadicPrime hdyad h
      obtain ⟨ha2, hu_m1⟩ :=
        (integral_dyadic_unitEquation_coords hmin hgen hsf hd_mod hdyad he1 hp_sol ha0).2 hd5
      dsimp only at ha hu
      have hx'2 : x' = 2 := by rw [← ha, ha2]; rfl
      have hy'm1 : y' = -1 := by rw [← hu, hu_m1]; push_cast; rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp_mem ⊢
      rcases hp_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1x, h2x⟩
      · right; left; exact ⟨hx'2, hy'm1⟩
      · left; exact ⟨hy'm1, hx'2⟩
      · right; right; rw [hx'2] at h1x; rw [hy'm1] at h2x
        have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h1x
        have hx_half : x = 1 / 2 := by
          rw [eq_div_iff (by norm_num), mul_comm]; exact (eq_div_iff hx0).mp h1x
        refine ⟨hx_half, ?_⟩
        rw [hx_half] at h2x; field_simp at h2x
        exact eq_div_of_mul_eq (by norm_num) (by linear_combination h2x)
    · intro h
      have h2m1 : ((2 : K), (-1 : K)) ∈ unitEquationSolutions K (dyadicPrimes K) :=
        mem_unitEquationSolutions_iff.mpr
          ⟨⟨Units.mk0 (2 : K) two_ne_zero, (Set.mem_unit_iff (dyadicPrimes K) K).mpr fun _ hw ↦
              two_valuation_eq_one_of_notMem_dyadicPrimes hw⟩,
            ⟨(-1 : Kˣ), by rw [Set.mem_unit_iff]; simp⟩, rfl, rfl, by norm_num⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact unitEquationSolutions_swap h2m1
      · exact h2m1
      · simpa [show -(-1 : K) / 2 = 1 / 2 by ring] using unitEquationSolutions_invTransform h2m1
  refine ⟨hsol_eq, fun α γ heq ↦ ?_⟩
  obtain ⟨hsol, hprod⟩ := unitEquationSolution_of_add_one_eq_sq α γ heq
  rw [hsol_eq] at hsol
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hsol
  have hα_val : ((α : Kˣ) : K) = -1 ∨ ((α : Kˣ) : K) = 8 := by
    rcases hsol with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [right; right; left] <;> (rw [hprod, h1, h2]; norm_num)
  have h8ord : ordVal v₀ (8 : K) = 3 := by
    rw [show (8 : K) = (2 : K) ^ 3 by norm_num, ordVal_pow, ordVal_two_eq_ramificationIdxNat, he1]
    norm_num
  refine ⟨hα_val, ?_, ?_⟩ <;> rcases hα_val with h | h <;> simp [h, h8ord]

end RealQuadraticModEightEqFive

/-! ### Part 4: Dyadic-Hilbert unit square and quadratic unit equation criteria -/
section DyadicHilbertSquareCriteria
open TauCeti.GlobalNumberFields NumberField.InfinitePlace ValuativeRel

private lemma valuation_integerUnit_eq_one_local {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u : K) = 1 :=
  Set.unit_valuation_eq_one ∅ K ⟨_, (Set.mem_unit_empty_iff K).mpr ⟨u, rfl⟩⟩ (Set.notMem_empty v)

private lemma hilbertSymbol_dyadic_unit_of_sq_sub_mem_span_four
    {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1)
    {u : (𝓞 K)ˣ} {γ d₀ : 𝓞 K} (hcong : γ ^ 2 - (u : 𝓞 K) = 4 * d₀)
    {y : (v.adicCompletion K)ˣ} (hy : Valued.v (y : v.adicCompletion K) = 1) :
    TauCeti.hilbertSymbol y
      (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) = 1 := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2mem : (2 : 𝓞 K) ∈ v.asIdeal := by
    rw [← v.valuation_lt_one_iff_mem (K := K)]; simpa [map_ofNat] using hv
  have hγ_notMem : γ ∉ v.asIdeal := fun hγ ↦ by
    have h4d : 4 * d₀ ∈ v.asIdeal := by
      rw [show (4 : 𝓞 K) = 2 * 2 by norm_num, mul_assoc]
      exact Ideal.mul_mem_right _ v.asIdeal h2mem
    have hu_mem : (u : 𝓞 K) ∈ v.asIdeal := by
      rw [show (u : 𝓞 K) = γ * γ - 4 * d₀ by linear_combination -hcong]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right γ v.asIdeal hγ) h4d
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hu_mem u.isUnit)
  let R := 𝒪[v.adicCompletion K]
  have hmem1 : ∀ z : v.adicCompletion K, Valued.v z = 1 → z ∈ R := fun z hz ↦ by
    change z ∈ 𝒪[v.adicCompletion K]
    rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
      mem_adicCompletionIntegers]; exact hz.le
  let yR : R := ⟨(y : v.adicCompletion K), hmem1 _ hy⟩
  have hyR_unit : IsUnit yR :=
    isUnit_iff_exists_inv.mpr ⟨⟨_, hmem1 _ (by simp [hy])⟩, Subtype.ext (Units.mul_inv y)⟩
  let toR (a : 𝓞 K) : R := ⟨_, v.algebraMap_mem_integer_adicCompletion a⟩
  have htoR_coe (a : 𝓞 K) :
      (toR a : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (a : K) :=
    (v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers a).symm
  let γR : R := toR γ
  have hγ_res : IsLocalRing.residue R γR ≠ 0 := by
    dsimp only [R, γR, toR]; rw [← v.residueFieldEquivAdicCompletion_apply_mk (K := K) γ]
    exact (RingEquiv.map_ne_zero_iff _).mpr (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
  have hγ_unit : IsUnit γR := by rwa [← IsLocalRing.residue_ne_zero_iff_isUnit]
  let gU := hγ_unit.unit
  let c : R := -((gU⁻¹ : Rˣ) : R) ^ 2 * toR d₀
  have hfin_k : Finite 𝓀[v.adicCompletion K] := Nat.finite_of_card_ne_zero (by
    rw [v.natCard_residueField_adicCompletion_eq_absNorm]
    exact (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot)).ne')
  let instFin : Fintype 𝓀[v.adicCompletion K] := Fintype.ofFinite _
  have hchar2 : ringChar 𝓀[v.adicCompletion K] = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp
        (v.ringChar_residueField_adicCompletion_dvd_iff (K := K).mpr (by simpa using h2mem)) with
        h1 | h2
    · rcases CharP.char_is_prime_or_zero 𝓀[v.adicCompletion K]
          (ringChar 𝓀[v.adicCompletion K]) with hp | h0
      · exact absurd (h1 ▸ hp) Nat.not_prime_one
      · exact absurd (h1.symm.trans h0) one_ne_zero
    · exact h2
  obtain ⟨rbar, hrbar⟩ := FiniteField.isSquare_of_char_two hchar2 (IsLocalRing.residue R yR)
  obtain ⟨s, hs⟩ := IsLocalRing.residue_surjective (R := R) rbar
  have hs_mem : s ^ 2 - yR ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hs, hrbar, pow_two, sub_self]
  have hs_unit : IsUnit (IsLocalRing.residue R s) := IsUnit.mk0 _ fun h0 ↦ by
    rw [h0] at hs
    have hy_res : IsLocalRing.residue R yR ≠ 0 := by rwa [IsLocalRing.residue_ne_zero_iff_isUnit]
    exact hy_res (by rw [hrbar, ← hs, mul_zero])
  let f : Polynomial R :=
    Polynomial.C (-c) * Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X +
      Polynomial.C (s ^ 2 - yR)
  have hf_deriv :
      IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (f.derivative.eval 0)) := by
    have hder : f.derivative.eval 0 = s := by
      dsimp only [f]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.derivative_X_pow]; simp
    change IsUnit (IsLocalRing.residue R (f.derivative.eval 0)); rwa [hder]
  obtain ⟨t, ht_root, -⟩ :=
    Polynomial.exists_isRoot_sub_mem f (by simpa [f] using hs_mem) hf_deriv
  have ht_eq : (yR : v.adicCompletion K) =
      (s : v.adicCompletion K) ^ 2 + (s : v.adicCompletion K) * (t : v.adicCompletion K) -
        (c : v.adicCompletion K) * (t : v.adicCompletion K) ^ 2 := by
    have h0 : -c * t ^ 2 + s * t + (s ^ 2 - yR) = 0 := by
      simpa [f, Polynomial.IsRoot] using ht_root
    have h0K : (-(c : v.adicCompletion K)) * (t : v.adicCompletion K) ^ 2 +
        (s : v.adicCompletion K) * (t : v.adicCompletion K) +
        ((s : v.adicCompletion K) ^ 2 - (yR : v.adicCompletion K)) = 0 := by
      exact_mod_cast congrArg Subtype.val h0
    linear_combination -h0K
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  have hu_eq : (v.unitAtFinitePlace uK : v.adicCompletion K) =
      ((gU : R) : v.adicCompletion K) ^ 2 * ((1 + 4 * c : R) : v.adicCompletion K) := by
    have huR_sub : toR (u : 𝓞 K) = (gU : R) ^ 2 * (1 + 4 * c) := by
      have hcongR : toR (u : 𝓞 K) = γR ^ 2 - 4 * toR d₀ := by
        refine Subtype.ext ?_
        have h0 : (u : 𝓞 K) = γ ^ 2 - 4 * d₀ := by linear_combination -hcong
        have h' := congrArg (algebraMap K (v.adicCompletion K))
          (by simpa using congrArg (algebraMap (𝓞 K) K) h0)
        simp only [map_sub, map_pow, map_mul, map_ofNat] at h'
        dsimp only [γR]; push_cast [htoR_coe]; exact h'
      have hsq : ((gU : R) * ((gU⁻¹ : Rˣ) : R)) ^ 2 = 1 := by rw [Units.mul_inv, one_pow]
      rw [hcongR, show γR = (gU : R) from rfl]; dsimp only [c]
      linear_combination 4 * toR d₀ * hsq
    rw [v.unitAtFinitePlace_apply]
    change algebraMap K (v.adicCompletion K) ((u : 𝓞 K) : K) = _
    rw [← htoR_coe (u : 𝓞 K), huR_sub]; push_cast; rfl
  have hunit_fac : v.unitAtFinitePlace uK =
      Units.mk0 ((1 + 4 * c : R) : v.adicCompletion K)
          (fun h0 ↦ (v.unitAtFinitePlace uK).ne_zero (by rw [hu_eq, h0, mul_zero])) *
        (Units.mk0 ((gU : R) : v.adicCompletion K) (fun h0 ↦
          (v.unitAtFinitePlace uK).ne_zero (by rw [hu_eq, h0, zero_pow two_ne_zero, zero_mul]))) ^
          2 := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [hu_eq, mul_comm]
  rw [hunit_fac, TauCeti.hilbertSymbol_mul_sq_right, TauCeti.hilbertSymbol_eq_one_iff]
  change ∃ X Y : v.adicCompletion K, 1 + 4 * (c : v.adicCompletion K) =
    X ^ 2 - (y : v.adicCompletion K) * Y ^ 2
  by_cases ht0 : (t : v.adicCompletion K) = 0
  · have hs0 : (s : v.adicCompletion K) ≠ 0 := fun h0 ↦ by simp [yR, ht0, h0] at ht_eq
    refine ⟨1 + 2 * (c : v.adicCompletion K),
      2 * (c : v.adicCompletion K) / (s : v.adicCompletion K), ?_⟩
    change _ = _ - (yR : v.adicCompletion K) * _; rw [ht_eq, ht0]; field_simp; ring
  · refine ⟨(2 * (s : v.adicCompletion K) + (t : v.adicCompletion K)) / (t : v.adicCompletion K),
      2 / (t : v.adicCompletion K), ?_⟩
    change _ = _ - (yR : v.adicCompletion K) * _; rw [ht_eq]; field_simp; ring

/-- **Dyadic-Hilbert unit square criterion**: if `Nat.card (NarrowClassGroup K)` is odd and a
unit `u : (𝓞 K)ˣ` satisfies `γ ^ 2 - (u : 𝓞 K) ∈ Ideal.span {(4 : 𝓞 K)}` for some `γ : 𝓞 K`,
then `u` is a square in `(𝓞 K)ˣ`. -/
theorem isSquare_of_sq_sub_mem_span_four_of_odd_narrowClassNumber
    {K : Type*} [Field K] [NumberField K]
    (hodd : Odd (Nat.card (NarrowClassGroup K)))
    {u : (𝓞 K)ˣ} {γ : 𝓞 K} (hcong : γ ^ 2 - (u : 𝓞 K) ∈ Ideal.span {(4 : 𝓞 K)}) :
    IsSquare u := by
  obtain ⟨d₀, hd₀⟩ := Ideal.mem_span_singleton.mp hcong
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  let φ := TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter uK
  have hprin : IdeleGroup.principalSubgroup (𝓞 K) K ≤ φ.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]; change φ (IdeleGroup.unitEmbedding (𝓞 K) K a) = 1
    rw [TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_unitEmbedding,
      TauCeti.hilbertSymbol_productFormula]
  let φbar : IdeleClassGroup (𝓞 K) K →* ℤˣ := QuotientGroup.lift _ φ hprin
  have hcong_idele : ideleCongruenceSubgroup (narrowModulus K) ≤ φ.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker]; change φ x = 1
    rw [TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_apply]
    have hinf : (∏ w : InfinitePlace K,
        TauCeti.hilbertSymbol (w.ideleInfiniteCoord x)
          (Units.map (algebraMap K w.Completion).toMonoidHom uK)) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        rcases w.isReal_or_isComplex with hw | hw
        · let e := Completion.ringEquivRealOfIsReal hw
          rw [← TauCeti.hilbertSymbol_units_map_ringEquiv e, TauCeti.hilbertSymbol_real_eq_one_iff]
          left; change 0 < e (w.ideleInfiniteCoord x); rw [Completion.ringEquivRealOfIsReal_apply]
          exact ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hx
            (w := ⟨w, hw⟩) (mem_narrowModulus_infinitePart ⟨w, hw⟩)
        · exact TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hw _ _
    have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        TauCeti.hilbertSymbol (v.ideleFiniteCoord x) (v.unitAtFinitePlace uK)) = 1 :=
      finprod_eq_one_of_forall_eq_one fun v ↦ by
        have h2le : v.valuation K 2 ≤ 1 := by
          rw [← map_ofNat (algebraMap (𝓞 K) K) 2]; exact v.valuation_le_one (K := K) (2 : 𝓞 K)
        have hv_one := ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx v
        rcases lt_or_eq_of_le h2le with hlt | heq
        · exact hilbertSymbol_dyadic_unit_of_sq_sub_mem_span_four hlt hd₀ hv_one
        · exact TauCeti.hilbertSymbol_eq_one_of_valued_eq_one heq hv_one
            (by rw [v.valued_unitAtFinitePlace, valuation_integerUnit_eq_one_local v u])
    rw [hinf, hfin, one_mul]
  have hray : (rayClassQuotient (narrowModulus K)).ker ≤ φbar.ker := by
    rw [ker_rayClassQuotient]; rintro c hc
    obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc; exact hcong_idele hx
  have hφ : φ = 1 := by
    ext x; let _ : Fintype (RayClassGroup (narrowModulus K)) := Fintype.ofFinite _
    have hcard : Fintype.card (RayClassGroup (narrowModulus K)) = Nat.card (NarrowClassGroup K) :=
      Nat.card_eq_fintype_card.symm.trans
        (Nat.card_congr (narrowEquivNarrowClassGroup (K := K)).toEquiv)
    have hpow : (φ x) ^ Nat.card (NarrowClassGroup K) = 1 := by
      have := hray (show (x : IdeleClassGroup (𝓞 K) K) ^ Nat.card (NarrowClassGroup K) ∈
        (rayClassQuotient (narrowModulus K)).ker by
          rw [MonoidHom.mem_ker, map_pow, ← hcard, pow_card_eq_one])
      rwa [MonoidHom.mem_ker, map_pow] at this
    obtain ⟨k, hk⟩ := hodd
    rw [← show (φ x) ^ (2 * k + 1) = φ x by
      rw [pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one], ← hk, hpow]; rfl
  have ⟨hfin_sq, hreal_pos⟩ :=
    (TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_eq_one_iff uK).mp hφ
  exact isSquare_integerUnit_of_isSquare_algebraMap
    (isSquare_of_forall_isSquare_local hfin_sq hreal_pos)

/-- **Valuation-`1` rigidity in `α + β = γ²`**: if `ordVal v₀ β = 1 ≤ ordVal v₀ α` and
`α + β = γ²`, then `ordVal v₀ α = 1` and `ordVal v₀ (α / β) = 0`. -/
theorem eq_one_of_ordVal_eq_one_of_add_eq_sq {K : Type*} [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : α + β = γ ^ 2) (hβ1 : ordVal v₀ β = 1) (hle : ordVal v₀ β ≤ ordVal v₀ α) :
    ordVal v₀ α = 1 ∧ ordVal v₀ (α / β) = 0 := by
  have hα1 : ordVal v₀ α = 1 := by
    by_contra hne
    have hmin := ordVal_add_eq_min_of_ne v₀ hα hβ (by omega)
    rw [heq, ordVal_pow] at hmin; omega
  exact ⟨hα1, by rw [ordVal_div v₀ hα hβ, hα1, hβ1, sub_self]⟩

/-- **Reduction from `α + β = γ²` to `α' + 1 = (γ')²`**: suppose `S = {v₀}` where `v₀` is the
unique dyadic prime of `K`, `v₀.asIdeal` is principal, and `Nat.card (NarrowClassGroup K)` is odd.
If every solution `(α', γ') ∈ S.unit K × S.integer K` to `α' + 1 = (γ')²` satisfies
`|ordVal v₀ α'| ≤ 6 * ramificationIdxNat K 2 v₀`, then every solution `(α, β, γ)` to
`α + β = γ²` with `α, β ∈ S.unit K` and `γ ∈ S.integer K` satisfies
`|ordVal v₀ (α / β)| ≤ 6 * ramificationIdxNat K 2 v₀`. -/
theorem unramified_quadratic_unitEquation_criterion
    {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {v₀ : HeightOneSpectrum (𝓞 K)}
    (hS : S = {v₀}) (hdyad : dyadicPrimes K = {v₀})
    (hprin : v₀.asIdeal.IsPrincipal) (hodd : Odd (Nat.card (NarrowClassGroup K)))
    (huniv : ∀ (α' : S.unit K) (γ' : S.integer K),
      ((α' : Kˣ) : K) + 1 = (γ' : K) ^ 2 →
        |ordVal v₀ ((α' : Kˣ) : K)| ≤ 6 * (ramificationIdxNat K 2 v₀ : ℤ))
    {α β : S.unit K} {γ : S.integer K}
    (heq : ((α : Kˣ) : K) + ((β : Kˣ) : K) = (γ : K) ^ 2) :
    |ordVal v₀ (((α : Kˣ) : K) / ((β : Kˣ) : K))| ≤ 6 * (ramificationIdxNat K 2 v₀ : ℤ) := by
  classical
  subst hS
  have hreduced : ∀ (α₀ β₀ : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).unit K)
      (γ₀ : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).integer K),
      ((α₀ : Kˣ) : K) + ((β₀ : Kˣ) : K) = (γ₀ : K) ^ 2 →
      ordVal v₀ ((β₀ : Kˣ) : K) ≤ ordVal v₀ ((α₀ : Kˣ) : K) →
      |ordVal v₀ (((α₀ : Kˣ) : K) / ((β₀ : Kˣ) : K))| ≤
        6 * (ramificationIdxNat K 2 v₀ : ℤ) := fun α₀ β₀ γ₀ heq₀ hle₀ ↦ by
    let π₀ : 𝓞 K := Submodule.IsPrincipal.generator v₀.asIdeal
    have hspan : Ideal.span ({π₀} : Set (𝓞 K)) = v₀.asIdeal := by
      rw [← Ideal.submodule_span_eq]; exact Submodule.IsPrincipal.span_singleton_generator _
    have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ v₀.ne_bot (by rw [← hspan, h0, Ideal.span_singleton_zero])
    have hπ₀K_ne : (π₀ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hπ₀_ne
    have hπ₀_ord : ∀ w : HeightOneSpectrum (𝓞 K),
        ordVal w (π₀ : K) = if w = v₀ then 1 else 0 := fun w ↦ by
      rw [ordVal_coe_ringOfIntegers w hπ₀_ne, idealVal_def, hspan,
        UniqueFactorizationMonoid.normalizedFactors_irreducible
          (Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime).irreducible,
        normalize_eq, Multiset.count_singleton]
      by_cases hw : w = v₀
      · subst hw; simp
      · have hw' : w.asIdeal ≠ v₀.asIdeal := fun h ↦ hw (HeightOneSpectrum.ext h); simp [hw, hw']
    have hπ₀_val : ∀ w ≠ v₀, w.valuation K (π₀ : K) = 1 := fun w hw ↦ by
      rw [valuation_eq_exp_neg_ordVal w hπ₀K_ne, hπ₀_ord w,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hw), neg_zero, WithZero.exp_zero]
    let πu : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).unit K :=
      ⟨Units.mk0 (π₀ : K) hπ₀K_ne, (Set.mem_unit_iff {v₀} K).mpr fun w hw ↦
        hπ₀_val w (fun h ↦ hw (h ▸ Set.mem_singleton v₀))⟩
    let m : ℤ := -(ordVal v₀ ((β₀ : Kˣ) : K) / 2)
    let α₁ := α₀ * πu ^ (2 * m); let β₁ := β₀ * πu ^ (2 * m)
    have hα₁_val : ((α₁ : Kˣ) : K) = ((α₀ : Kˣ) : K) * (π₀ : K) ^ (2 * m) := by simp [α₁, πu]
    have hβ₁_val : ((β₁ : Kˣ) : K) = ((β₀ : Kˣ) : K) * (π₀ : K) ^ (2 * m) := by simp [β₁, πu]
    let γ₁ : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).integer K :=
      ⟨(γ₀ : K) * (π₀ : K) ^ m, fun w hw ↦ by
        rw [map_mul, map_zpow₀, hπ₀_val w (fun h ↦ hw (h ▸ Set.mem_singleton v₀)),
          one_zpow, mul_one]
        exact Set.integer_valuation_le_one {v₀} K γ₀ hw⟩
    have heq₁ : ((α₁ : Kˣ) : K) + ((β₁ : Kˣ) : K) = (γ₁ : K) ^ 2 := by
      change _ = ((γ₀ : K) * (π₀ : K) ^ m) ^ 2
      rw [hα₁_val, hβ₁_val, mul_pow,
        show ((π₀ : K) ^ m) ^ 2 = (π₀ : K) ^ (2 * m) by
          rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm m 2], ← add_mul, heq₀]
    have hratio : ((α₁ : Kˣ) : K) / ((β₁ : Kˣ) : K) = ((α₀ : Kˣ) : K) / ((β₀ : Kˣ) : K) := by
      rw [hα₁_val, hβ₁_val, mul_div_mul_right _ _ (zpow_ne_zero _ hπ₀K_ne)]
    have hα₁_ord : ordVal v₀ ((α₁ : Kˣ) : K) = ordVal v₀ ((α₀ : Kˣ) : K) + 2 * m := by
      rw [hα₁_val, ordVal_mul v₀ (α₀ : Kˣ).ne_zero (zpow_ne_zero _ hπ₀K_ne), ordVal_zpow]
      simp [hπ₀_ord]
    have hβ₁_ord : ordVal v₀ ((β₁ : Kˣ) : K) = ordVal v₀ ((β₀ : Kˣ) : K) + 2 * m := by
      rw [hβ₁_val, ordVal_mul v₀ (β₀ : Kˣ).ne_zero (zpow_ne_zero _ hπ₀K_ne), ordVal_zpow]
      simp [hπ₀_ord]
    have hle₁ : ordVal v₀ ((β₁ : Kˣ) : K) ≤ ordVal v₀ ((α₁ : Kˣ) : K) := by omega
    have hβ₁_01 : ordVal v₀ ((β₁ : Kˣ) : K) = 0 ∨ ordVal v₀ ((β₁ : Kˣ) : K) = 1 := by
      have := Int.emod_add_mul_ediv (ordVal v₀ ((β₀ : Kˣ) : K)) 2
      have := Int.emod_nonneg (ordVal v₀ ((β₀ : Kˣ) : K)) (by decide : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (ordVal v₀ ((β₀ : Kˣ) : K)) (by decide : 0 < (2 : ℤ))
      dsimp only [m] at hβ₁_ord; omega
    rw [← hratio]
    rcases hβ₁_01 with hβ0 | hβ1
    · by_cases hlt : ordVal v₀ ((α₁ : Kˣ) : K) < 2 * (ramificationIdxNat K 2 v₀ : ℤ)
      · rw [ordVal_div v₀ (α₁ : Kˣ).ne_zero (β₁ : Kˣ).ne_zero, hβ0, sub_zero,
          abs_of_nonneg (by omega)]; omega
      · push Not at hlt
        obtain ⟨u, hu⟩ := exists_unit_ringOfIntegers_of_forall_ordVal_eq_zero
          (β₁ : Kˣ).ne_zero fun w ↦ if hw : w = v₀ then hw ▸ hβ0
            else ordVal_eq_zero_of_notMem_unit β₁ (by simp [hw])
        obtain ⟨a₁, ha₁⟩ := exists_ringOfIntegers_of_forall_ordVal_nonneg
            (x := ((α₁ : Kˣ) : K)) fun w ↦
          if hw : w = v₀ then by rw [hw]; omega
          else by rw [ordVal_eq_zero_of_notMem_unit α₁ (by simp [hw])]
        obtain ⟨g, hg⟩ :=
            exists_ringOfIntegers_of_forall_ordVal_nonneg (x := (γ₁ : K)) fun w ↦ by
          rcases eq_or_ne (γ₁ : K) 0 with h0 | hγ0
          · rw [h0, ordVal_zero]
          · by_cases hw : w = v₀
            · have hge := ordVal_add_ge_min v₀ (α₁ : Kˣ).ne_zero (β₁ : Kˣ).ne_zero
                (by rw [heq₁]; exact pow_ne_zero 2 hγ0)
              rw [heq₁, ordVal_pow] at hge; rw [hw]; omega
            · exact (valuation_le_exp_neg_iff w hγ0 0).mp (by
                simpa using Set.integer_valuation_le_one {v₀} K γ₁ (by simp [hw]))
        have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ (α₁ : Kˣ).ne_zero (by rw [← ha₁, h0]; simp)
        obtain ⟨d₀, hd₀⟩ : ((2 ^ 2 : ℕ) : 𝓞 K) ∣ a₁ := by
          rw [two_pow_dvd_iff_forall_dyadicPrimes ha₁_ne 2]
          intro v hv; rw [hdyad, Set.mem_singleton_iff] at hv; subst hv; rw [ha₁]; omega
        have hcong : g ^ 2 - (u : 𝓞 K) ∈ Ideal.span {(4 : 𝓞 K)} := by
          rw [Ideal.mem_span_singleton]
          refine ⟨d₀, RingOfIntegers.coe_injective ?_⟩
          have hK : (g : K) ^ 2 - ((u : 𝓞 K) : K) = (a₁ : K) := by
            rw [hg, hu, ha₁]; linear_combination -heq₁
          push_cast at hK ⊢; rw [hK, hd₀]; push_cast; ring
        obtain ⟨v, hv_sq⟩ := isSquare_of_sq_sub_mem_span_four_of_odd_narrowClassNumber hodd hcong
        let vS : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).unit K :=
          ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom v, (Set.mem_unit_iff {v₀} K).mpr
            fun w _ ↦ valuation_integerUnit_eq_one_local w v⟩
        let α' : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).unit K := α₁ * vS⁻¹ ^ 2
        let γ' : ({v₀} : Set (HeightOneSpectrum (𝓞 K))).integer K :=
          ⟨(γ₁ : K) / ((v : 𝓞 K) : K), fun w hw ↦ by
            rw [map_div₀, show ((v : 𝓞 K) : K) =
              (Units.map (algebraMap (𝓞 K) K).toMonoidHom v : K) from rfl,
              valuation_integerUnit_eq_one_local w v, div_one]
            exact Set.integer_valuation_le_one {v₀} K γ₁ hw⟩
        have hv_sqK : ((β₁ : Kˣ) : K) = ((v : 𝓞 K) : K) ^ 2 := by
          rw [← hu]; simpa [sq] using congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) hv_sq
        have hα'eq : ((α' : Kˣ) : K) = ((α₁ : Kˣ) : K) / ((β₁ : Kˣ) : K) := by
          simp only [α', vS, hv_sqK, inv_pow, Units.val_mul, Subgroup.coe_mul,
            Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.coe_map,
            Subgroup.coe_pow, InvMemClass.coe_inv]
          rw [show (algebraMap (𝓞 K) K).toMonoidHom (v : 𝓞 K) = ((v : 𝓞 K) : K) from rfl,
            div_eq_mul_inv]
        have heq' : ((α' : Kˣ) : K) + 1 = (γ' : K) ^ 2 := by
          rw [hα'eq]; change _ + 1 = ((γ₁ : K) / ((v : 𝓞 K) : K)) ^ 2
          rw [div_pow, eq_div_iff (pow_ne_zero 2 (RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero)),
            add_mul, one_mul, ← hv_sqK, div_mul_cancel₀ _ (β₁ : Kˣ).ne_zero]
          exact heq₁
        simpa [hα'eq] using huniv α' γ' heq'
    · obtain ⟨-, hdiv0⟩ := eq_one_of_ordVal_eq_one_of_add_eq_sq
        v₀ (α₁ : Kˣ).ne_zero (β₁ : Kˣ).ne_zero heq₁ hβ1 hle₁
      rw [hdiv0, abs_zero]; positivity
  rcases le_total (ordVal v₀ ((β : Kˣ) : K)) (ordVal v₀ ((α : Kˣ) : K)) with hle | hle
  · exact hreduced α β γ heq hle
  · have h' := hreduced β α γ (add_comm ((β : Kˣ) : K) ((α : Kˣ) : K) ▸ heq) hle
    rwa [show ((β : Kˣ) : K) / ((α : Kˣ) : K) = (((α : Kˣ) : K) / ((β : Kˣ) : K))⁻¹ by
      simp [inv_div], ordVal_inv, abs_neg] at h'

end DyadicHilbertSquareCriteria
end NumberField
