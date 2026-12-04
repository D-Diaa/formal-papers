module

public import PaperLib.Algebra.KTheory.RelativeSpecial.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.NumberTheory.NumberField.Units.Torsion

import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
import PaperLib.Algebra.KTheory.RelativeSpecial.MennickeInt
import PaperLib.RingTheory.UnimodularRow.KrullStableRank
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Ramification.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The Bass–Milnor–Serre Theorem for Totally Complex Number Fields and Gaussian Witnesses

For an algebraic number field `K` with ring of integers `𝓞 K` and an ideal `I : Ideal (𝓞 K)`, this
module develops the arithmetic invariant `bmsModulusOrder K I`, the `SL₂(𝓞 K, I)` power-residue
symbol map `bmsSymbolSL2 K I`, the canonical Bass–Milnor–Serre megatheorem for totally complex
number fields, its `@[megatheorem_corollary]` interfaces on `SK₁(𝓞 K)` and `SK₁(ℤ[i], 4ℤ[i])`, and
explicit unmarked calculations under standard Lean axioms over `ℚ(i)` and `ℚ`.

## Main definitions

* `PaperLib.Algebra.KTheory.idealFactorCount`, `PaperLib.Algebra.KTheory.primesAboveNat`:
  prime-ideal factor multiplicity and finite sets of primes of `𝓞 K` above a rational prime.
* `PaperLib.Algebra.KTheory.bmsLocalFloor`, `PaperLib.Algebra.KTheory.bmsMinFloor`,
  `PaperLib.Algebra.KTheory.bmsPrimeExponent`, `PaperLib.Algebra.KTheory.bmsModulusOrder`,
  `PaperLib.Algebra.KTheory.instNeZeroBmsModulusOrder`,
  `PaperLib.Algebra.KTheory.instHasEnoughRootsOfUnityBmsModulusOrder`: Bass–Milnor–Serre local
  valuation floors, clamped `p`-exponents `j_p(I)`, and modulus order `r(I)`.
* `PaperLib.Algebra.KTheory.bmsSymbolSL2`: `SL₂(𝓞 K, I)` power-residue symbol map into
  `μ_{r(I)}(𝓞 K)`.
* `PaperLib.Algebra.KTheory.gaussianIntRingEquiv`, `PaperLib.Algebra.KTheory.cyclotomicFourTheta`,
  `PaperLib.Algebra.KTheory.instIsTotallyComplexCyclotomicFour`,
  `PaperLib.Algebra.KTheory.instHasEnoughRootsOfUnityTwo`,
  `PaperLib.Algebra.KTheory.gaussianWitnessMatrix`,
  `PaperLib.Algebra.KTheory.gaussianIntWitnessRelativeSL`: Gaussian-integer and cyclotomic witness
  data.
* `PaperLib.Algebra.KTheory.RelativeSpecialK1.bmsEquiv`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.gaussianIntSpanFourEquiv`: canonical
  Bass–Milnor–Serre isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` and its specialization
  `SK₁(ℤ[i], 4ℤ[i]) ≃* μ₂(ℤ[i])`.

## Main results

* `PaperLib.Algebra.KTheory.idealFactorCount_def`,
  `PaperLib.Algebra.KTheory.idealFactorCount_bot`,
  `PaperLib.Algebra.KTheory.idealFactorCount_top`,
  `PaperLib.Algebra.KTheory.idealFactorCount_mul`,
  `PaperLib.Algebra.KTheory.idealFactorCount_pow`,
  `PaperLib.Algebra.KTheory.idealFactorCount_self_of_isMaximal`,
  `PaperLib.Algebra.KTheory.idealFactorCount_pow_self_of_isMaximal`,
  `PaperLib.Algebra.KTheory.idealFactorCount_eq_multiplicity`,
  `PaperLib.Algebra.KTheory.idealFactorCount_pos_iff_le`,
  `PaperLib.Algebra.KTheory.span_natCast_ne_bot`,
  `PaperLib.Algebra.KTheory.span_natCast_ne_top`,
  `PaperLib.Algebra.KTheory.primesAboveNat_def`,
  `PaperLib.Algebra.KTheory.isMaximal_of_mem_primesAboveNat`,
  `PaperLib.Algebra.KTheory.natCast_mem_of_mem_primesAboveNat`,
  `PaperLib.Algebra.KTheory.idealFactorCount_span_natCast_pos`,
  `PaperLib.Algebra.KTheory.mem_primesAboveNat_iff`,
  `PaperLib.Algebra.KTheory.primesAboveNat_nonempty`: valuation and prime-above-`p` infrastructure.
* `PaperLib.Algebra.KTheory.bmsLocalFloor_def`, `PaperLib.Algebra.KTheory.bmsMinFloor_def`,
  `PaperLib.Algebra.KTheory.bmsPrimeExponent_def`,
  `PaperLib.Algebra.KTheory.bmsPrimeExponent_of_prime_of_ne_bot`,
  `PaperLib.Algebra.KTheory.bmsPrimeExponent_le_factorization`,
  `PaperLib.Algebra.KTheory.abs_bmsPrimeExponent_sub_lt_of_ne`,
  `PaperLib.Algebra.KTheory.abs_bmsPrimeExponent_sub_le`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_def`, `PaperLib.Algebra.KTheory.bmsModulusOrder_bot`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_pos`,
  `PaperLib.Algebra.KTheory.factorization_bmsModulusOrder`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_dvd_torsionOrder`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_top`: nearest-integer and divisibility properties of
  `r(I)`.
* `PaperLib.Algebra.KTheory.isUnit_quotientMk_span_entry_of_mem_sl2`,
  `PaperLib.Algebra.KTheory.coprime_absNorm_bmsModulusOrder_of_mem_relativeSL`,
  `PaperLib.Algebra.KTheory.isCoprime_span_entry_mul_bmsModulusOrder_of_mem_relativeSL`,
  `PaperLib.Algebra.KTheory.bmsSymbolSL2_def`, `PaperLib.Algebra.KTheory.val_coe_bmsSymbolSL2`,
  `PaperLib.Algebra.KTheory.bmsSymbolSL2_one`: coprimality and evaluation properties of
  `bmsSymbolSL2`.
* `PaperLib.Algebra.KTheory.bmsModulusOrder_gaussian_span_two`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_gaussian_span_four`,
  `PaperLib.Algebra.KTheory.bmsModulusOrder_rat_span_eight`,
  `PaperLib.Algebra.KTheory.gaussianIntRingEquiv_apply`,
  `PaperLib.Algebra.KTheory.gaussianIntRingEquiv_symm_theta`,
  `PaperLib.Algebra.KTheory.minpoly_cyclotomicFourTheta`,
  `PaperLib.Algebra.KTheory.adjoin_cyclotomicFourTheta`,
  `PaperLib.Algebra.KTheory.powerResidueSymbolIdeal_one_add_four_theta_twelve`,
  `PaperLib.Algebra.KTheory.val_coe_bmsSymbolSL2_gaussianWitnessMatrix`,
  `PaperLib.Algebra.KTheory.bmsSymbolSL2_gaussianWitnessMatrix_ne_one`,
  `PaperLib.Algebra.KTheory.exists_bmsEquiv_cyclotomicFour_top`,
  `PaperLib.Algebra.KTheory.not_isTotallyComplex_rat_and_span_eight_ne_bot`,
  `PaperLib.Algebra.KTheory.not_exists_bmsEquiv_rat_span_eight`: unconditional computations and
  sharpness witnesses over `ℚ(i)` and `ℚ` under standard Lean axioms.
* `PaperLib.Algebra.KTheory.RelativeSpecialK1.bass_milnor_serre`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.bmsEquiv_mkSL_two`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.bmsEquiv_unique`,
  `PaperLib.Algebra.KTheory.SpecialK1.subsingleton_ringOfIntegers_of_isTotallyComplex`,
  `PaperLib.Algebra.KTheory.mkSL_gaussianIntWitnessRelativeSL_ne_one`,
  `PaperLib.Algebra.KTheory.nontrivial_relativeSpecialK1_gaussianInt_span_four`: the
  Bass–Milnor–Serre theorem and its `@[megatheorem_corollary]` consequences.

## References

* H. Bass, J. Milnor, and J.-P. Serre, "Solution of the congruence subgroup problem for
  $\mathrm{SL}_n$ ($n \ge 3$) and $\mathrm{Sp}_{2n}$ ($n \ge 2$)", *Publ. Math. IHÉS* **33** (1967),
  59–137, DOI `10.1007/BF02684586`, Theorems 3.6 and 4.1.
* J. Milnor, *Introduction to Algebraic $K$-Theory*, Annals of Mathematics Studies **72**,
  Princeton University Press, 1971, ISBN `978-0-691-08101-4`, DOI `10.1515/9781400881796`, §§12–16.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`, Chapter III.
-/

public section
noncomputable section

open Matrix Polynomial UniqueFactorizationMonoid TauCeti
open scoped NumberField

namespace PaperLib.Algebra.KTheory

/-! ## 1. Prime Ideals Above Rational Primes and Ideal Factor Valuation -/

section IdealFactorCount
variable {K : Type*} [Field K] [NumberField K]
/-- Multiplicity of an ideal `𝔭` in the prime-ideal factorization `normalizedFactors J` of an ideal
`J` of `𝓞 K`. For `J ≠ ⊥` and `𝔭` maximal, this equals the `𝔭`-adic valuation `ord_𝔭(J)`. -/
def idealFactorCount (J 𝔭 : Ideal (𝓞 K)) : ℕ :=
  @Multiset.count _ (Classical.decEq _) 𝔭 (normalizedFactors J)

/-- Explicit `Multiset.count` description of `idealFactorCount`. -/
theorem idealFactorCount_def (J 𝔭 : Ideal (𝓞 K)) :
    idealFactorCount J 𝔭 = @Multiset.count _ (Classical.decEq _) 𝔭 (normalizedFactors J) := by
  rfl

@[simp, grind =] theorem idealFactorCount_bot (𝔭 : Ideal (𝓞 K)) :
    idealFactorCount (⊥ : Ideal (𝓞 K)) 𝔭 = 0 := by
  classical
  change Multiset.count 𝔭 (normalizedFactors (⊥ : Ideal (𝓞 K))) = 0
  rw [← Ideal.zero_eq_bot, normalizedFactors_zero, Multiset.count_zero]

@[simp, grind =] theorem idealFactorCount_top (𝔭 : Ideal (𝓞 K)) :
    idealFactorCount (⊤ : Ideal (𝓞 K)) 𝔭 = 0 := by
  classical
  change Multiset.count 𝔭 (normalizedFactors (⊤ : Ideal (𝓞 K))) = 0
  rw [← Ideal.one_eq_top, normalizedFactors_one, Multiset.count_zero]

/-- Multiplicativity of `idealFactorCount` on nonzero ideals `I₁, I₂ : Ideal (𝓞 K)`. -/
theorem idealFactorCount_mul {I₁ I₂ : Ideal (𝓞 K)} (h₁ : I₁ ≠ ⊥) (h₂ : I₂ ≠ ⊥)
    (𝔭 : Ideal (𝓞 K)) :
    idealFactorCount (I₁ * I₂) 𝔭 = idealFactorCount I₁ 𝔭 + idealFactorCount I₂ 𝔭 := by
  classical
  change Multiset.count 𝔭 (normalizedFactors (I₁ * I₂)) =
    Multiset.count 𝔭 (normalizedFactors I₁) + Multiset.count 𝔭 (normalizedFactors I₂)
  rw [normalizedFactors_mul h₁ h₂, Multiset.count_add]

/-- Power rule `ord_𝔭(J^k) = k * ord_𝔭(J)` for `idealFactorCount`. -/
@[simp, grind =] theorem idealFactorCount_pow (J : Ideal (𝓞 K)) (k : ℕ) (𝔭 : Ideal (𝓞 K)) :
    idealFactorCount (J ^ k) 𝔭 = k * idealFactorCount J 𝔭 := by
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, idealFactorCount_top, zero_mul]
  | succ k ih =>
    obtain rfl | hJ := eq_or_ne J ⊥
    · rw [show (⊥ : Ideal (𝓞 K)) ^ (k + 1) = ⊥ by
        rw [← Ideal.zero_eq_bot, zero_pow k.succ_ne_zero], idealFactorCount_bot, mul_zero]
    · rw [pow_succ', idealFactorCount_mul hJ (pow_ne_zero k hJ), ih, Nat.succ_mul, add_comm]

@[simp, grind =] theorem idealFactorCount_self_of_isMaximal (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] :
    idealFactorCount 𝔭 𝔭 = 1 := by
  classical
  have h𝔭 := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (NumberField.RingOfIntegers.not_isField K)
  change Multiset.count 𝔭 (normalizedFactors 𝔭) = 1
  rw [normalizedFactors_irreducible (Ideal.prime_of_isPrime h𝔭 inferInstance).irreducible,
    normalize_eq, Multiset.count_singleton_self]

/-- On powers of a maximal ideal `𝔭`, `idealFactorCount (𝔭 ^ k) 𝔭 = k`. -/
theorem idealFactorCount_pow_self_of_isMaximal (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (k : ℕ) :
    idealFactorCount (𝔭 ^ k) 𝔭 = k := by
  rw [idealFactorCount_pow, idealFactorCount_self_of_isMaximal, mul_one]

/-- For a nonzero ideal `J` and maximal ideal `𝔭`, `idealFactorCount J 𝔭` equals
`multiplicity 𝔭 J`. -/
theorem idealFactorCount_eq_multiplicity {J 𝔭 : Ideal (𝓞 K)} (hJ : J ≠ ⊥) [𝔭.IsMaximal] :
    idealFactorCount J 𝔭 = multiplicity 𝔭 J := by
  classical
  have h𝔭 := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (NumberField.RingOfIntegers.not_isField K)
  obtain ⟨Q, hQsup, hJQ⟩ := Ideal.eq_prime_pow_mul_coprime hJ 𝔭
  set n := Multiset.count 𝔭 (normalizedFactors J)
  have hnotdvd : ¬ 𝔭 ∣ Q := fun hdvd ↦
    ‹𝔭.IsMaximal›.ne_top (by rwa [sup_eq_left.mpr (Ideal.le_of_dvd hdvd)] at hQsup)
  have hQ_ne : Q ≠ ⊥ := fun hQ0 ↦ hJ (by rw [hJQ, hQ0, Ideal.mul_bot])
  have hQ_cnt : idealFactorCount Q 𝔭 = 0 := by
    change Multiset.count 𝔭 (normalizedFactors Q) = 0
    exact Multiset.count_eq_zero.mpr fun hmem ↦ hnotdvd (dvd_of_mem_normalizedFactors hmem)
  have hcnt : idealFactorCount (𝔭 ^ n * Q) 𝔭 = n := by
    rw [idealFactorCount_mul (pow_ne_zero n h𝔭) hQ_ne, idealFactorCount_pow_self_of_isMaximal,
      hQ_cnt, add_zero]
  have hmult : multiplicity 𝔭 (𝔭 ^ n * Q) = n := by
    refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun hdvd ↦ hnotdvd ?_
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero n (by simpa using h𝔭))).mp hdvd
  rw [hJQ, hcnt, hmult]

private lemma mem_normalizedFactors_iff_isMaximal_and_le {J 𝔭 : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    𝔭 ∈ normalizedFactors J ↔ 𝔭.IsMaximal ∧ J ≤ 𝔭 := by
  refine ⟨fun hmem ↦ ⟨Ideal.isMaximal_of_mem_normalizedFactors hmem,
    Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem)⟩, fun ⟨hmax, hle⟩ ↦ ?_⟩
  have h𝔭 := Ring.ne_bot_of_isMaximal_of_not_isField hmax (NumberField.RingOfIntegers.not_isField K)
  have hprime : Prime 𝔭 := Ideal.prime_of_isPrime h𝔭 inferInstance
  have hdvd : 𝔭 ∣ (normalizedFactors J).prod :=
    (Ideal.dvd_iff_le.mpr hle).trans (prod_normalizedFactors (by simpa using hJ)).symm.dvd
  obtain ⟨q, hq_mem, h𝔭q⟩ := hprime.exists_mem_multiset_dvd hdvd
  exact (Ideal.isMaximal_of_mem_normalizedFactors hq_mem).eq_of_le hmax.ne_top
    (Ideal.le_of_dvd h𝔭q) ▸ hq_mem

/-- For a nonzero ideal `J` and maximal ideal `𝔭`, `0 < idealFactorCount J 𝔭` holds iff `J ≤ 𝔭`. -/
theorem idealFactorCount_pos_iff_le {J 𝔭 : Ideal (𝓞 K)} (hJ : J ≠ ⊥) [𝔭.IsMaximal] :
    0 < idealFactorCount J 𝔭 ↔ J ≤ 𝔭 := by
  classical
  change 0 < Multiset.count 𝔭 (normalizedFactors J) ↔ J ≤ 𝔭
  rw [Multiset.count_pos, mem_normalizedFactors_iff_isMaximal_and_le hJ]
  exact ⟨And.right, fun hle ↦ ⟨‹_›, hle⟩⟩

/-- For every nonzero natural `n`, the principal ideal `(n)` of `𝓞 K` is nonzero. -/
theorem span_natCast_ne_bot {n : ℕ} (hn : n ≠ 0) : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
  rwa [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]

/-- For every rational prime `p`, the principal ideal `(p)` of `𝓞 K` is a proper ideal. -/
theorem span_natCast_ne_top {p : ℕ} (hp : p.Prime) : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := fun htop ↦ by
  have hnorm : IsUnit (Algebra.norm ℤ (S := 𝓞 K) (p : 𝓞 K)) :=
    (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast ℤ p,
    isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne'] at hnorm
  have := hp.one_lt
  rcases Int.isUnit_iff.mp hnorm with h | h <;> omega

variable (K) in
/-- Finite set of maximal ideals of `𝓞 K` dividing `(p : 𝓞 K)` (for `p` prime, the prime ideals of
`𝓞 K` containing `p`). -/
def primesAboveNat (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  @Multiset.toFinset _ (Classical.decEq _) (normalizedFactors (Ideal.span {(p : 𝓞 K)}))

variable (K) in
/-- Explicit `Multiset.toFinset` description of `primesAboveNat`. -/
theorem primesAboveNat_def (p : ℕ) :
    primesAboveNat K p =
      @Multiset.toFinset _ (Classical.decEq _) (normalizedFactors (Ideal.span {(p : 𝓞 K)})) := by
  rfl

/-- Every ideal in `primesAboveNat K p` is maximal in `𝓞 K`. -/
theorem isMaximal_of_mem_primesAboveNat {p : ℕ} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ primesAboveNat K p) : 𝔭.IsMaximal := by
  classical
  change 𝔭 ∈ (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset at h𝔭
  exact Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h𝔭)

/-- Every ideal in `primesAboveNat K p` contains `(p : 𝓞 K)`. -/
theorem natCast_mem_of_mem_primesAboveNat {p : ℕ} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ primesAboveNat K p) : (p : 𝓞 K) ∈ 𝔭 := by
  classical
  change 𝔭 ∈ (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset at h𝔭
  exact (Ideal.span_singleton_le_iff_mem 𝔭).mp
    (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h𝔭)))

/-- Every ideal `𝔭 ∈ primesAboveNat K p` has strictly positive valuation in `(p : 𝓞 K)`. -/
theorem idealFactorCount_span_natCast_pos {p : ℕ} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ primesAboveNat K p) :
    0 < idealFactorCount (Ideal.span {(p : 𝓞 K)}) 𝔭 := by
  classical
  change 𝔭 ∈ (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset at h𝔭
  change 0 < Multiset.count 𝔭 (normalizedFactors (Ideal.span {(p : 𝓞 K)}))
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h𝔭)

/-- For a rational prime `p`, `primesAboveNat K p` consists precisely of the maximal ideals of
`𝓞 K` containing `(p : 𝓞 K)`. -/
@[grind =] theorem mem_primesAboveNat_iff {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ primesAboveNat K p ↔ 𝔭.IsMaximal ∧ (p : 𝓞 K) ∈ 𝔭 := by
  classical
  change 𝔭 ∈ (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset ↔ _
  rw [Multiset.mem_toFinset,
    mem_normalizedFactors_iff_isMaximal_and_le (span_natCast_ne_bot hp.ne_zero),
    Ideal.span_singleton_le_iff_mem]

variable (K) in
/-- For every rational prime `p`, `primesAboveNat K p` is nonempty. -/
theorem primesAboveNat_nonempty {p : ℕ} (hp : p.Prime) : (primesAboveNat K p).Nonempty := by
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)})
    (span_natCast_ne_top hp)
  exact ⟨𝔭, (mem_primesAboveNat_iff hp).mpr
    ⟨h𝔭_max, (Ideal.span_singleton_le_iff_mem 𝔭).mp h𝔭_le⟩⟩
end IdealFactorCount

/-! ## 2. Bass–Milnor–Serre Exponents and Modulus Order `r(I)` -/

section LocalFloor
variable {K : Type*} [Field K] [NumberField K]
/-- Local Bass–Milnor–Serre floor term `⌊ord_𝔭(I) / ord_𝔭(p 𝓞 K) - 1 / (p - 1)⌋` at an ideal `𝔭`
above `p`. -/
def bmsLocalFloor (I : Ideal (𝓞 K)) (p : ℕ) (𝔭 : Ideal (𝓞 K)) : ℤ :=
  ⌊(idealFactorCount I 𝔭 : ℚ) / (idealFactorCount (Ideal.span {(p : 𝓞 K)}) 𝔭 : ℚ) -
    1 / ((p : ℚ) - 1)⌋

/-- Explicit floor formula for `bmsLocalFloor`. -/
theorem bmsLocalFloor_def (I : Ideal (𝓞 K)) (p : ℕ) (𝔭 : Ideal (𝓞 K)) :
    bmsLocalFloor I p 𝔭 =
      ⌊(idealFactorCount I 𝔭 : ℚ) / (idealFactorCount (Ideal.span {(p : 𝓞 K)}) 𝔭 : ℚ) -
        1 / ((p : ℚ) - 1)⌋ := by
  rfl
end LocalFloor

section ModulusOrder
variable (K : Type*) [Field K] [NumberField K]
/-- Minimum of `bmsLocalFloor I p` over all prime ideals `𝔭 ∈ primesAboveNat K p` for `p` prime. -/
def bmsMinFloor (I : Ideal (𝓞 K)) (p : ℕ) (hp : p.Prime) : ℤ :=
  (primesAboveNat K p).inf' (primesAboveNat_nonempty K hp) (bmsLocalFloor I p)

/-- Explicit `Finset.inf'` formula for `bmsMinFloor`. -/
theorem bmsMinFloor_def (I : Ideal (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    bmsMinFloor K I p hp =
      (primesAboveNat K p).inf' (primesAboveNat_nonempty K hp) (bmsLocalFloor I p) := by
  rfl

/-- Clamped Bass–Milnor–Serre `p`-exponent `j_p(I)`: for `p` prime and `I ≠ ⊥`, the nearest
integer in `[0, ord_p(|μ(K)|)]` to `bmsMinFloor K I p hp`; `0` otherwise. -/
def bmsPrimeExponent (I : Ideal (𝓞 K)) (p : ℕ) : ℕ :=
  if h : p.Prime ∧ I ≠ ⊥ then
    min ((_root_.NumberField.Units.torsionOrder K).factorization p) (bmsMinFloor K I p h.1).toNat
  else 0

/-- Explicit `dite` formula for `bmsPrimeExponent`. -/
theorem bmsPrimeExponent_def (I : Ideal (𝓞 K)) (p : ℕ) :
    bmsPrimeExponent K I p =
      if h : p.Prime ∧ I ≠ ⊥ then
        min ((_root_.NumberField.Units.torsionOrder K).factorization p)
          (bmsMinFloor K I p h.1).toNat
      else 0 := by
  rfl

/-- Unfolding `bmsPrimeExponent` when `p` is prime and `I ≠ ⊥`. -/
theorem bmsPrimeExponent_of_prime_of_ne_bot {I : Ideal (𝓞 K)} {p : ℕ}
    (hp : p.Prime) (hI : I ≠ ⊥) :
    bmsPrimeExponent K I p =
      min ((_root_.NumberField.Units.torsionOrder K).factorization p)
        (bmsMinFloor K I p hp).toNat :=
  dite_eq_left ⟨hp, hI⟩

/-- `bmsPrimeExponent K I p` never exceeds the `p`-adic valuation of `torsionOrder K`. -/
theorem bmsPrimeExponent_le_factorization (I : Ideal (𝓞 K)) (p : ℕ) :
    bmsPrimeExponent K I p ≤ (_root_.NumberField.Units.torsionOrder K).factorization p := by
  rw [bmsPrimeExponent_def]; split_ifs <;> [exact min_le_left _ _; exact Nat.zero_le _]

private lemma abs_clamp_sub_lt_of_ne {M z w : ℤ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ M)
    (hne : w ≠ min M (max z 0)) : |min M (max z 0) - z| < |w - z| := by
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [max_eq_right hz0, min_eq_right (le_trans hw₀ hw₁)] at hne ⊢
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [max_eq_left hz0.le] at hne ⊢
    rcases le_or_gt M z with hMz | hMz
    · rw [min_eq_left hMz] at hne ⊢
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega
    · rw [min_eq_right hMz.le] at hne ⊢
      rw [sub_self, abs_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)

/-- **Unique nearest-integer characterization** of `bmsPrimeExponent`: any `w ∈ [0, ord_p(|μ(K)|)]`
distinct from `(bmsPrimeExponent K I p : ℤ)` lies strictly farther from `bmsMinFloor K I p hp`. -/
theorem abs_bmsPrimeExponent_sub_lt_of_ne {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : I ≠ ⊥)
    {w : ℤ} (hw₀ : 0 ≤ w)
    (hw₁ : w ≤ ((_root_.NumberField.Units.torsionOrder K).factorization p : ℤ))
    (hne : w ≠ (bmsPrimeExponent K I p : ℤ)) :
    |(bmsPrimeExponent K I p : ℤ) - bmsMinFloor K I p hp| < |w - bmsMinFloor K I p hp| := by
  rw [bmsPrimeExponent_of_prime_of_ne_bot K hp hI, Nat.cast_min, Int.toNat_eq_max] at hne ⊢
  exact abs_clamp_sub_lt_of_ne hw₀ hw₁ hne

/-- **Nearest-integer characterization (non-strict)** of `bmsPrimeExponent`: among all integers
`w ∈ [0, ord_p(|μ(K)|)]`, `(bmsPrimeExponent K I p : ℤ)` minimizes distance to
`bmsMinFloor K I p hp`. -/
theorem abs_bmsPrimeExponent_sub_le {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : I ≠ ⊥)
    {w : ℤ} (hw₀ : 0 ≤ w)
    (hw₁ : w ≤ ((_root_.NumberField.Units.torsionOrder K).factorization p : ℤ)) :
    |(bmsPrimeExponent K I p : ℤ) - bmsMinFloor K I p hp| ≤ |w - bmsMinFloor K I p hp| := by
  obtain rfl | hne := eq_or_ne w (bmsPrimeExponent K I p : ℤ)
  · exact le_rfl
  · exact (abs_bmsPrimeExponent_sub_lt_of_ne K hp hI hw₀ hw₁ hne).le

/-- The **Bass–Milnor–Serre modulus order** `r(I)` of an ideal `I` of `𝓞 K`: `1` for `I = ⊥`, and
`∏_{p ∣ |μ(K)|} p ^ j_p(I)` for `I ≠ ⊥`. -/
def bmsModulusOrder (I : Ideal (𝓞 K)) : ℕ :=
  if I = ⊥ then 1
  else ∏ p ∈ (_root_.NumberField.Units.torsionOrder K).primeFactors, p ^ bmsPrimeExponent K I p

/-- Explicit `ite` product formula for `bmsModulusOrder`. -/
theorem bmsModulusOrder_def (I : Ideal (𝓞 K)) :
    bmsModulusOrder K I =
      if I = ⊥ then 1
      else ∏ p ∈ (_root_.NumberField.Units.torsionOrder K).primeFactors,
        p ^ bmsPrimeExponent K I p := by
  rfl

@[simp, grind =] theorem bmsModulusOrder_bot : bmsModulusOrder K ⊥ = 1 := ite_eq_left rfl

/-- `bmsModulusOrder K I` is strictly positive for every ideal `I : Ideal (𝓞 K)`. -/
theorem bmsModulusOrder_pos (I : Ideal (𝓞 K)) : 0 < bmsModulusOrder K I := by
  rw [bmsModulusOrder_def]
  split_ifs
  · exact Nat.one_pos
  · exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- `bmsModulusOrder K I` is always nonzero. -/
instance instNeZeroBmsModulusOrder (I : Ideal (𝓞 K)) : NeZero (bmsModulusOrder K I) :=
  ⟨(bmsModulusOrder_pos K I).ne'⟩

/-- For every prime `p` and nonzero ideal `I`, the `p`-adic valuation of `bmsModulusOrder K I` is
`bmsPrimeExponent K I p`. -/
theorem factorization_bmsModulusOrder {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : I ≠ ⊥) :
    (bmsModulusOrder K I).factorization p = bmsPrimeExponent K I p := by
  have hsum (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) : (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := by
    classical
    induction s using Finset.induction_on <;> simp [*]
  rw [bmsModulusOrder_def, ite_eq_right hI, Nat.factorization_prod
    (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero), hsum]
  by_cases hp_mem : p ∈ (_root_.NumberField.Units.torsionOrder K).primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [hp.factorization_pow, Finsupp.single_eq_same]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · exact fun h ↦ absurd hp_mem h
  · rw [Finset.sum_eq_zero]
    · symm
      rw [← Nat.le_zero]
      have hfac0 : (_root_.NumberField.Units.torsionOrder K).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hp_mem (Nat.mem_primeFactors.mpr
          ⟨hp, hdvd, (_root_.NumberField.Units.torsionOrder_pos K).ne'⟩)
      exact hfac0 ▸ bmsPrimeExponent_le_factorization K I p
    · intro q hq
      have hqp : q ≠ p := fun h ↦ hp_mem (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]

/-- `bmsModulusOrder K I` divides `NumberField.Units.torsionOrder K`. -/
theorem bmsModulusOrder_dvd_torsionOrder (I : Ideal (𝓞 K)) :
    bmsModulusOrder K I ∣ _root_.NumberField.Units.torsionOrder K := by
  obtain rfl | hI := eq_or_ne I ⊥
  · rw [bmsModulusOrder_bot]; exact one_dvd _
  · rw [← Nat.factorization_le_iff_dvd (bmsModulusOrder_pos K I).ne'
      (_root_.NumberField.Units.torsionOrder_pos K).ne']
    intro p
    by_cases hp : p.Prime
    · rw [factorization_bmsModulusOrder K hp hI]; exact bmsPrimeExponent_le_factorization K I p
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

private lemma hasEnoughRootsOfUnity_torsionOrder :
    HasEnoughRootsOfUnity (𝓞 K) (_root_.NumberField.Units.torsionOrder K) where
  prim := by
    obtain ⟨μ, hμ⟩ : ∃ μ : _root_.NumberField.Units.torsion K,
        orderOf μ = _root_.NumberField.Units.torsionOrder K :=
      IsCyclic.exists_ofOrder_eq_natCard
    rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
      ← IsPrimitiveRoot.coe_units_iff] at hμ
    exact ⟨((μ : (𝓞 K)ˣ) : 𝓞 K), hμ⟩
  cyc := rootsOfUnity.isCyclic (𝓞 K) (_root_.NumberField.Units.torsionOrder K)

/-- `𝓞 K` contains a primitive `bmsModulusOrder K I`-th root of unity and has cyclic
`bmsModulusOrder K I`-th roots of unity. -/
instance instHasEnoughRootsOfUnityBmsModulusOrder (I : Ideal (𝓞 K)) :
    HasEnoughRootsOfUnity (𝓞 K) (bmsModulusOrder K I) := by
  have : NeZero (_root_.NumberField.Units.torsionOrder K) :=
    ⟨(_root_.NumberField.Units.torsionOrder_pos K).ne'⟩
  have := hasEnoughRootsOfUnity_torsionOrder K
  exact HasEnoughRootsOfUnity.of_dvd (𝓞 K) (bmsModulusOrder_dvd_torsionOrder K I)

@[simp, grind =] theorem bmsModulusOrder_top : bmsModulusOrder K ⊤ = 1 := by
  rw [bmsModulusOrder_def, ite_eq_right top_ne_bot]
  refine Finset.prod_eq_one fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨𝔭, h𝔭⟩ := primesAboveNat_nonempty K hp
  have hfl_neg : bmsLocalFloor (⊤ : Ideal (𝓞 K)) p 𝔭 ≤ -1 := by
    rw [bmsLocalFloor_def, idealFactorCount_top, Nat.cast_zero, zero_div, zero_sub]
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    have hdiv_pos : (0 : ℚ) < 1 / ((p : ℚ) - 1) := div_pos one_pos (sub_pos.mpr hp1)
    exact Int.floor_le_iff.mpr (by linarith)
  have hmin_neg : bmsMinFloor K ⊤ p hp ≤ -1 := (Finset.inf'_le _ h𝔭).trans hfl_neg
  rw [bmsPrimeExponent_of_prime_of_ne_bot K hp top_ne_bot,
    Int.toNat_of_nonpos (by omega), min_zero, pow_zero]
end ModulusOrder

/-! ## 3. The `SL₂(𝓞 K, I)` Power-Residue Symbol Map -/

section SymbolSL2

/-- For any `M ∈ SL₂(R)` over a commutative ring `R`, the `(0, 1)`-entry of `M` reduces to a unit
modulo the principal ideal generated by the `(0, 0)`-entry of `M`. -/
theorem isUnit_quotientMk_span_entry_of_mem_sl2 {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(M : Matrix (Fin 2) (Fin 2) R) 0 0})
      ((M : Matrix (Fin 2) (Fin 2) R) 0 1)) := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) R) 0 0 * (M : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) R) 0 1 * (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.prop
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span {(M : Matrix (Fin 2) (Fin 2) R) 0 0})
      (-(M : Matrix (Fin 2) (Fin 2) R) 1 0)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(M : Matrix (Fin 2) (Fin 2) R) 0 0})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-(M : Matrix (Fin 2) (Fin 2) R) 1 1, by linear_combination hdet⟩

/-- If `I ≠ ⊥`, `A ∈ SL₂(𝓞 K, I)`, and `P` is a maximal ideal containing `A 0 0`, then `absNorm P`
is coprime to `bmsModulusOrder K I`. -/
theorem coprime_absNorm_bmsModulusOrder_of_mem_relativeSL {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (A : relativeSL 2 (𝓞 K) I) {P : Ideal (𝓞 K)} [P.IsMaximal]
    (hP : Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0} ≤ P) :
    Nat.Coprime (Ideal.absNorm P) (bmsModulusOrder K I) := by
  by_contra hnot
  obtain ⟨p, hp, hpP, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hexp_pos : 1 ≤ bmsPrimeExponent K I p := by
    rw [← factorization_bmsModulusOrder K hp hI]
    exact (hp.dvd_iff_one_le_factorization (bmsModulusOrder_pos K I).ne').mp hpr
  have hp_mem_P : (p : 𝓞 K) ∈ P := by
    obtain ⟨Q, hQmax, hQunder, hQP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp P hpP
    have hPQ_eq : P = Q := ‹P.IsMaximal›.eq_of_le hQmax.ne_top (Ideal.le_of_dvd hQP)
    subst hPQ_eq
    have hp_under : (p : ℤ) ∈ P.under ℤ := by rw [hQunder, Ideal.mem_span_singleton]
    simpa using (Ideal.mem_comap.mp hp_under)
  have hP_above : P ∈ primesAboveNat K p := (mem_primesAboveNat_iff hp).mpr ⟨‹_›, hp_mem_P⟩
  have hmin_ge : 1 ≤ bmsMinFloor K I p hp := by
    rw [bmsPrimeExponent_of_prime_of_ne_bot K hp hI] at hexp_pos
    have := le_trans hexp_pos (min_le_right _ _); omega
  have hfl_ge : 1 ≤ bmsLocalFloor I p P := le_trans hmin_ge (Finset.inf'_le _ hP_above)
  have hcnt_pos : 0 < idealFactorCount I P := by
    by_contra h0
    rw [bmsLocalFloor_def, Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div, zero_sub] at hfl_ge
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    have hdiv_pos : (0 : ℚ) < 1 / ((p : ℚ) - 1) := div_pos one_pos (sub_pos.mpr hp1)
    have h1q : (1 : ℚ) ≤ -(1 / ((p : ℚ) - 1)) := Int.le_floor.mp hfl_ge
    linarith
  have hI_le_P : I ≤ P := (idealFactorCount_pos_iff_le hI).mp hcnt_pos
  have ha_sub_one : (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0 - 1 ∈ P :=
    hI_le_P (by simpa using (mem_relativeSL_iff.mp A.2 0 0))
  have ha_mem := (Ideal.span_singleton_le_iff_mem P).mp hP
  have hone_mem : (1 : 𝓞 K) ∈ P := by simpa only [sub_sub_cancel] using P.sub_mem ha_mem ha_sub_one
  exact ‹P.IsMaximal›.ne_top ((Ideal.eq_top_iff_one P).mpr hone_mem)

/-- If `I ≠ ⊥` and `A ∈ SL₂(𝓞 K, I)` has first row `(a, b)`, then the principal ideals `(a)` and
`(b * r(I))` are coprime in `𝓞 K`. -/
theorem isCoprime_span_entry_mul_bmsModulusOrder_of_mem_relativeSL {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (A : relativeSL 2 (𝓞 K) I) :
    IsCoprime (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0})
      (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1 * (bmsModulusOrder K I : 𝓞 K)}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne_top
  obtain ⟨P, hP_max, hle_P⟩ := Ideal.exists_le_maximal _ hne_top
  have := hP_max
  have ha_le : Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0} ≤ P := le_sup_left.trans hle_P
  have hbr_mem : (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1 * (bmsModulusOrder K I : 𝓞 K) ∈ P :=
    (Ideal.span_singleton_le_iff_mem P).mp (le_sup_right.trans hle_P)
  rcases hP_max.isPrime.mem_or_mem hbr_mem with hb_mem | hr_mem
  · have ha_mem := (Ideal.span_singleton_le_iff_mem P).mp ha_le
    have hdet : (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0 *
        (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 1 1 -
        (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1 *
        (A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.1.prop
    have hone : (1 : 𝓞 K) ∈ P :=
      hdet ▸ P.sub_mem (P.mul_mem_right _ ha_mem) (P.mul_mem_right _ hb_mem)
    exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr hone)
  · exact Ideal.natCast_notMem_of_coprime_absNorm hP_max.ne_top
      (coprime_absNorm_bmsModulusOrder_of_mem_relativeSL hI A ha_le).symm hr_mem

/-- The **Bass–Milnor–Serre `SL₂` power-residue symbol** sending `A ∈ SL₂(𝓞 K, I)` with first row
`(a, b)` to `(b / (a))_{r(I)} ∈ μ_{r(I)}(𝓞 K)`. -/
def bmsSymbolSL2 (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (A : relativeSL 2 (𝓞 K) I) : rootsOfUnity (bmsModulusOrder K I) (𝓞 K) :=
  rootsOfUnity.mkOfPowEq
    (Ideal.powerResidueSymbolIdeal
      (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0}) (bmsModulusOrder K I)
      (Ideal.Quotient.mk (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0})
        ((A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1)))
    (Ideal.powerResidueSymbolIdeal_pow_eq_one (isUnit_quotientMk_span_entry_of_mem_sl2 A.1))

/-- Explicit `rootsOfUnity.mkOfPowEq` description of `bmsSymbolSL2`. -/
theorem bmsSymbolSL2_def (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (A : relativeSL 2 (𝓞 K) I) :
    bmsSymbolSL2 K I A =
      rootsOfUnity.mkOfPowEq
        (Ideal.powerResidueSymbolIdeal
          (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0}) (bmsModulusOrder K I)
          (Ideal.Quotient.mk (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0})
            ((A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1)))
        (Ideal.powerResidueSymbolIdeal_pow_eq_one
          (isUnit_quotientMk_span_entry_of_mem_sl2 A.1)) := by
  rfl

@[simp, grind =] theorem val_coe_bmsSymbolSL2 (K : Type*) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (A : relativeSL 2 (𝓞 K) I) :
    ((bmsSymbolSL2 K I A : (𝓞 K)ˣ) : 𝓞 K) =
      Ideal.powerResidueSymbolIdeal
        (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0}) (bmsModulusOrder K I)
        (Ideal.Quotient.mk (Ideal.span {(A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 0})
          ((A.1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1)) := by
  rfl

@[simp, grind =] theorem bmsSymbolSL2_one (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    bmsSymbolSL2 K I 1 = 1 := by
  apply Subtype.ext; apply Units.ext
  have htop_eq (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 = ⊤) (x : 𝓞 K ⧸ 𝔞) :
      Ideal.powerResidueSymbolIdeal 𝔞 (bmsModulusOrder K I) x = 1 := by
    subst h𝔞; exact Ideal.powerResidueSymbolIdeal_top x
  exact htop_eq _ Ideal.span_singleton_one _
end SymbolSL2

/-! ## 4. Unmarked Concrete Witnesses on `ℚ(i)` and `ℚ` under standard Lean axioms -/

section ConcreteWitnesses
private lemma primesAboveNat_eq_singleton_of_span_eq_pow {K : Type*} [Field K] [NumberField K]
    {p k : ℕ} (hk : k ≠ 0) {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal]
    (hspan : Ideal.span {(p : 𝓞 K)} = 𝔭 ^ k) :
    primesAboveNat K p = {𝔭} := by
  classical
  have h𝔭 := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (NumberField.RingOfIntegers.not_isField K)
  change (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset = {𝔭}
  rw [hspan, normalizedFactors_pow,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime h𝔭 inferInstance).irreducible,
    normalize_eq, Multiset.nsmul_singleton, Multiset.toFinset_replicate, ite_eq_right hk]

private lemma isMaximal_span_one_add_gaussian {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (Ideal.span {1 + θ}).IsMaximal := by
  have hnorm := TauCeti.NumberField.GaussianRationals.absNorm_span_one_add hmin hgen
  have hirr : Irreducible (2 : ℕ) := (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two
  exact (Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ hirr)).isMaximal
    fun h ↦ by simp [h] at hnorm

private lemma span_two_eq_sq_span_one_add_gaussian {K : Type*} [Field K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) :
    Ideal.span {(2 : 𝓞 K)} = Ideal.span {1 + θ} ^ 2 := by
  have hsq : (1 + θ) ^ 2 = 2 * θ := by
    linear_combination TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hmin
  rw [Ideal.span_singleton_pow, hsq,
    Ideal.span_singleton_mul_right_unit (TauCeti.NumberField.GaussianRationals.isUnit hmin)]

private lemma bmsModulusOrder_of_dyadic_pow {K : Type*} [Field K] [NumberField K]
    {a e k : ℕ} (ha : a ≠ 0) (he : e ≠ 0) {I 𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] (hI : I ≠ ⊥)
    (htor : _root_.NumberField.Units.torsionOrder K = 2 ^ a)
    (h2 : Ideal.span {(2 : 𝓞 K)} = 𝔭 ^ e) (hIk : I = 𝔭 ^ k) :
    bmsModulusOrder K I = 2 ^ min a ⌊(k : ℚ) / (e : ℚ) - 1⌋.toNat := by
  have hprimes : primesAboveNat K 2 = {𝔭} :=
    primesAboveNat_eq_singleton_of_span_eq_pow (p := 2) he (by simpa using h2)
  have hcnt2 : idealFactorCount (Ideal.span {((2 : ℕ) : 𝓞 K)}) 𝔭 = e := by
    rw [Nat.cast_ofNat, h2]; exact idealFactorCount_pow_self_of_isMaximal _ e
  have hcntI : idealFactorCount I 𝔭 = k := by
    rw [hIk]; exact idealFactorCount_pow_self_of_isMaximal _ k
  have hfl : bmsLocalFloor I 2 𝔭 = ⌊(k : ℚ) / (e : ℚ) - 1⌋ := by
    rw [bmsLocalFloor_def, hcntI, hcnt2]; norm_num
  have hmin_fl : bmsMinFloor K I 2 Nat.prime_two = ⌊(k : ℚ) / (e : ℚ) - 1⌋ := by
    simp only [bmsMinFloor_def, hprimes, Finset.inf'_singleton, hfl]
  have hpf : (2 ^ a).primeFactors = {2} := by
    rw [Nat.primeFactors_pow _ ha, Nat.Prime.primeFactors Nat.prime_two]
  have hfac : (2 ^ a).factorization 2 = a := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  rw [bmsModulusOrder_def, ite_eq_right hI, htor, hpf, Finset.prod_singleton,
    bmsPrimeExponent_of_prime_of_ne_bot K Nat.prime_two hI, htor, hfac, hmin_fl]

/-- **Ramified dyadic base case on `ℚ(i)`**: for `I = 2 𝓞 K`, `bmsModulusOrder K I = 1`. -/
theorem bmsModulusOrder_gaussian_span_two {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    bmsModulusOrder K (Ideal.span {(2 : 𝓞 K)}) = 1 := by
  have := isMaximal_span_one_add_gaussian hmin hgen
  rw [bmsModulusOrder_of_dyadic_pow (a := 2) (e := 2) (k := 2) (by decide) (by decide) (by simp)
    (TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin hgen)
    (span_two_eq_sq_span_one_add_gaussian hmin) (span_two_eq_sq_span_one_add_gaussian hmin)]
  norm_num

/-- **Nontrivial dyadic modulus order on `ℚ(i)`**: for `I = 4 𝓞 K`, `bmsModulusOrder K I = 2`. -/
theorem bmsModulusOrder_gaussian_span_four {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    bmsModulusOrder K (Ideal.span {(4 : 𝓞 K)}) = 2 := by
  have := isMaximal_span_one_add_gaussian hmin hgen
  have hspan4 : Ideal.span {(4 : 𝓞 K)} = Ideal.span {1 + θ} ^ 4 := by
    rw [show (4 : 𝓞 K) = (2 : 𝓞 K) ^ 2 by norm_num, ← Ideal.span_singleton_pow,
      span_two_eq_sq_span_one_add_gaussian hmin, ← pow_mul]
  rw [bmsModulusOrder_of_dyadic_pow (a := 2) (e := 2) (k := 4) (by decide) (by decide) (by simp)
    (TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin hgen)
    (span_two_eq_sq_span_one_add_gaussian hmin) hspan4]
  norm_num

/-- **Real-field sharpness modulus order on `ℚ`**: for `I = 8 𝓞 ℚ`, `bmsModulusOrder ℚ I = 2`
(whereas `SK₁(ℤ, 8ℤ) = 1`, witnessing that `[IsTotallyComplex K]` is indispensable in
`bass_milnor_serre`). -/
theorem bmsModulusOrder_rat_span_eight :
    bmsModulusOrder ℚ (Ideal.span {(8 : 𝓞 ℚ)}) = 2 := by
  have hnorm2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2 := by
    rw [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, Ideal.map_span,
      Set.image_singleton, map_ofNat, Int.absNorm_span_singleton]; rfl
  have := (Ideal.isPrime_of_irreducible_absNorm
    (hnorm2 ▸ (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two)).isMaximal (by simp)
  rw [bmsModulusOrder_of_dyadic_pow (a := 1) (e := 1) (k := 3) (by decide) (by decide) (by simp)
    (_root_.NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by simp))
    (pow_one _).symm (by rw [Ideal.span_singleton_pow]; norm_num)]
  norm_num

/-- Canonical ring isomorphism `GaussianInt ≃+* 𝓞 K` sending `⟨x, y⟩ ↦ x + y * θ` for any
presentation `(K, θ)` of `ℚ(i)` with `minpoly ℤ θ = X ^ 2 + 1` and `Algebra.adjoin ℚ {θ} = ⊤`. -/
def gaussianIntRingEquiv {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    GaussianInt ≃+* 𝓞 K := by
  let f : GaussianInt →+* 𝓞 K :=
    Zsqrtd.lift ⟨θ, by rw [← sq, TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hmin]; simp⟩
  refine RingEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have hfz : f z = (z.re : 𝓞 K) + (z.im : 𝓞 K) * θ := by simp [f, mul_comm]
    have hnorm : Algebra.norm ℤ (f z) = z.re ^ 2 - (-1 : ℤ) * z.im ^ 2 := by
      rw [hfz]
      exact TauCeti.NumberField.norm_int_add_mul_gen
        (TauCeti.NumberField.GaussianRationals.minpoly_eq_X_sq_sub_C hmin) hgen z.im z.re
    rw [hz, Algebra.norm_zero] at hnorm
    ext <;> [change z.re = 0; change z.im = 0] <;> nlinarith
  · intro w
    have hadj : w ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      rw [TauCeti.NumberField.GaussianRationals.adjoin_eq_top hmin hgen]; exact Algebra.mem_top
    refine Algebra.adjoin_le (S := f.toIntAlgHom.range) ?_ hadj
    rintro _ rfl; exact ⟨⟨0, 1⟩, by simp [f]⟩

@[simp, grind =] theorem gaussianIntRingEquiv_apply {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (z : GaussianInt) : gaussianIntRingEquiv hmin hgen z = (z.re : 𝓞 K) + θ * (z.im : 𝓞 K) := by
  change Zsqrtd.lift _ z = _; simp [mul_comm]

@[simp, grind =] theorem gaussianIntRingEquiv_symm_theta {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (gaussianIntRingEquiv hmin hgen).symm θ = ⟨0, 1⟩ := by
  apply (gaussianIntRingEquiv hmin hgen).injective; simp

private instance instIsCyclotomicExtensionFourRat :
    IsCyclotomicExtension {(4 : ℕ)} ℚ (CyclotomicField 4 ℚ) := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

/-- Concrete fourth root of unity `θ ∈ 𝓞 (CyclotomicField 4 ℚ)` presenting `ℚ(i)`. -/
def cyclotomicFourTheta : 𝓞 (CyclotomicField 4 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger

/-- `cyclotomicFourTheta` has minimal polynomial `X ^ 2 + 1` over `ℤ`. -/
theorem minpoly_cyclotomicFourTheta : minpoly ℤ cyclotomicFourTheta = X ^ 2 + 1 := by
  have hprim := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hcoe : (cyclotomicFourTheta : CyclotomicField 4 ℚ) =
      IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) := rfl
  have hsq_K : (cyclotomicFourTheta : CyclotomicField 4 ℚ) ^ 2 = -1 := by
    have hpow4 : (cyclotomicFourTheta : CyclotomicField 4 ℚ) ^ 4 = 1 := hcoe ▸ hprim.pow_eq_one
    have hne2 : (cyclotomicFourTheta : CyclotomicField 4 ℚ) ^ 2 ≠ 1 :=
      hcoe ▸ hprim.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
    have hfac : ((cyclotomicFourTheta : CyclotomicField 4 ℚ) ^ 2 - 1) *
        ((cyclotomicFourTheta : CyclotomicField 4 ℚ) ^ 2 + 1) = 0 := by linear_combination hpow4
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact False.elim (hne2 (sub_eq_zero.mp h1))
    · linear_combination h2
  have hsq : cyclotomicFourTheta ^ 2 = -1 :=
    _root_.NumberField.RingOfIntegers.coe_injective (by simpa using hsq_K)
  have hint : IsIntegral ℤ cyclotomicFourTheta := Algebra.IsIntegral.isIntegral _
  have hroot : Polynomial.aeval cyclotomicFourTheta (X ^ 2 + 1 : ℤ[X]) = 0 := by
    rw [map_add, map_pow, map_one, aeval_X, hsq, neg_add_cancel]
  have hmonic : (X ^ 2 + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (by decide)
  have hdeg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hnotmem : cyclotomicFourTheta ∉ (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ))).range := by
    rintro ⟨n, hn⟩
    have hn_eq : (n : 𝓞 (CyclotomicField 4 ℚ)) = cyclotomicFourTheta := by simpa using hn
    have hcast : ((n ^ 2 : ℤ) : 𝓞 (CyclotomicField 4 ℚ)) =
        ((-1 : ℤ) : 𝓞 (CyclotomicField 4 ℚ)) := by
      rw [Int.cast_pow, hn_eq, hsq, Int.cast_neg, Int.cast_one]
    have hZ : n ^ 2 = -1 := Int.cast_injective hcast
    nlinarith
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.isIntegrallyClosed_dvd hint hroot)
    (by rw [hdeg]; exact (minpoly.two_le_natDegree_iff hint).mpr hnotmem)).symm

/-- `cyclotomicFourTheta` generates `CyclotomicField 4 ℚ` over `ℚ`. -/
theorem adjoin_cyclotomicFourTheta :
    Algebra.adjoin ℚ {(cyclotomicFourTheta : CyclotomicField 4 ℚ)} = ⊤ :=
  IsCyclotomicExtension.adjoin_primitive_root_eq_top
    (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ))

/-- `CyclotomicField 4 ℚ` is totally complex. -/
scoped instance instIsTotallyComplexCyclotomicFour :
    _root_.NumberField.IsTotallyComplex (CyclotomicField 4 ℚ) :=
  TauCeti.NumberField.GaussianRationals.isTotallyComplex minpoly_cyclotomicFourTheta

/-- Every number field's ring of integers `𝓞 K` has enough second roots of unity `{±1}`. -/
scoped instance instHasEnoughRootsOfUnityTwo (K : Type*) [Field K] [NumberField K] :
    HasEnoughRootsOfUnity (𝓞 K) 2 where
  prim := ⟨-1, IsPrimitiveRoot.neg_one (p := 0) (by decide)⟩
  cyc := rootsOfUnity.isCyclic (𝓞 K) 2

/-- **Explicit quadratic power-residue symbol evaluation on `ℚ(i)`**: for `(K, θ)` presenting
`ℚ(i)`, the principal ideal `𝔞 = (1 + 4θ)` has norm `17`, is maximal, and satisfies
`(12 / (1 + 4θ))_2 = -1`. -/
theorem powerResidueSymbolIdeal_one_add_four_theta_twelve {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {1 + 4 * θ}) 2
      (Ideal.Quotient.mk (Ideal.span {1 + 4 * θ}) 12) = -1 := by
  set 𝔞 : Ideal (𝓞 K) := Ideal.span {1 + 4 * θ}
  have hnorm : Ideal.absNorm 𝔞 = 17 := by
    have h := TauCeti.NumberField.norm_int_add_mul_gen
      (TauCeti.NumberField.GaussianRationals.minpoly_eq_X_sq_sub_C hmin) hgen 4 1
    simp only [Int.cast_one, Int.cast_ofNat] at h; norm_num at h
    rw [Ideal.absNorm_span_singleton, h]; rfl
  have hirr : Irreducible (17 : ℕ) := (Nat.irreducible_iff_nat_prime 17).mpr (by decide)
  have hmax : 𝔞.IsMaximal :=
    (Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ hirr)).isMaximal fun h ↦ by simp [h] at hnorm
  have := hmax
  have hcop : (Ideal.absNorm 𝔞).Coprime 2 := by rw [hnorm]; decide
  have h17_fac : (1 + 4 * θ) * (1 - 4 * θ) = (17 : 𝓞 K) := by
    linear_combination -16 * TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hmin
  have hpow8 : (Ideal.Quotient.mk 𝔞 (12 : 𝓞 K)) ^ ((Ideal.absNorm 𝔞 - 1) / 2) =
      Ideal.Quotient.mk 𝔞 (-1 : 𝓞 K) := by
    rw [hnorm, show (17 - 1) / 2 = 8 by decide, ← map_pow, Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    refine ⟨(25293041 : 𝓞 K) * (1 - 4 * θ), ?_⟩
    have hnum : (12 : 𝓞 K) ^ 8 - (-1 : 𝓞 K) = (25293041 : 𝓞 K) * (17 : 𝓞 K) := by norm_num
    linear_combination hnum - (25293041 : 𝓞 K) * h17_fac
  rw [Ideal.powerResidueSymbolIdeal_of_isMaximal]
  exact (Ideal.powerResidueSymbol_eq_iff hcop (by ring)).mpr hpow8.symm

/-- Explicit witness matrix `![![1 + 4θ, 12], ![8 + 4θ, 17 - 20θ]] ∈ SL₂(𝓞 K, 4 𝓞 K)`. -/
def gaussianWitnessMatrix {K : Type*} [Field K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 + 1) : relativeSL 2 (𝓞 K) (Ideal.span {(4 : 𝓞 K)}) :=
  let M : Matrix (Fin 2) (Fin 2) (𝓞 K) :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 + 4 * θ | 0, 1 => 12 | 1, 0 => 8 + 4 * θ | 1, 1 => 17 - 20 * θ
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change (1 + 4 * θ) * (17 - 20 * θ) - 12 * (8 + 4 * θ) = 1
    linear_combination -80 * TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hmin
  ⟨⟨M, hdet⟩, mem_relativeSL_iff.mpr fun i j ↦ by
    rw [Ideal.mem_span_singleton]
    fin_cases i <;> fin_cases j
    · exact ⟨θ, by change (1 + 4 * θ) - 1 = 4 * θ; ring⟩
    · exact ⟨3, by change (12 : 𝓞 K) - 0 = 4 * 3; ring⟩
    · exact ⟨2 + θ, by change (8 + 4 * θ) - 0 = 4 * (2 + θ); ring⟩
    · exact ⟨4 - 5 * θ, by change (17 - 20 * θ) - 1 = 4 * (4 - 5 * θ); ring⟩⟩

/-- On `(K, θ)` presenting `ℚ(i)`, `bmsSymbolSL2 K (4 𝓞 K)` evaluates on `gaussianWitnessMatrix`
to `-1`. -/
theorem val_coe_bmsSymbolSL2_gaussianWitnessMatrix {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((bmsSymbolSL2 K (Ideal.span {(4 : 𝓞 K)}) (gaussianWitnessMatrix hmin) : (𝓞 K)ˣ) : 𝓞 K) =
      -1 := by
  have hr := bmsModulusOrder_gaussian_span_four hmin hgen
  rw [val_coe_bmsSymbolSL2]
  change Ideal.powerResidueSymbolIdeal (Ideal.span {1 + 4 * θ})
    (bmsModulusOrder K (Ideal.span {(4 : 𝓞 K)}))
    (Ideal.Quotient.mk (Ideal.span {1 + 4 * θ}) 12) = -1
  have hcongr : ∀ (n : ℕ) [NeZero n] (inst : HasEnoughRootsOfUnity (𝓞 K) n) (_ : n = 2),
      @Ideal.powerResidueSymbolIdeal K _ _ (Ideal.span {1 + 4 * θ}) n _ inst
        (Ideal.Quotient.mk (Ideal.span {1 + 4 * θ}) 12) = -1 := by
    rintro n _ inst rfl
    obtain rfl : inst = instHasEnoughRootsOfUnityTwo K := Subsingleton.elim _ _
    exact powerResidueSymbolIdeal_one_add_four_theta_twelve hmin hgen
  exact hcongr _ _ hr

/-- The `SL₂` Bass–Milnor–Serre symbol of `gaussianWitnessMatrix` is nontrivial (`≠ 1`). -/
theorem bmsSymbolSL2_gaussianWitnessMatrix_ne_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    bmsSymbolSL2 K (Ideal.span {(4 : 𝓞 K)}) (gaussianWitnessMatrix hmin) ≠ 1 := fun h1 ↦ by
  have hval := congrArg (fun z : rootsOfUnity _ (𝓞 K) ↦ ((z : (𝓞 K)ˣ) : 𝓞 K)) h1
  rw [val_coe_bmsSymbolSL2_gaussianWitnessMatrix hmin hgen, OneMemClass.coe_one,
    Units.val_one] at hval
  exact (Nat.cast_ne_zero.mpr (by decide)) (show (2 : 𝓞 K) = 0 by linear_combination -hval)

/-- Explicit witness matrix `![![⟨1, 4⟩, 12], ![⟨8, 4⟩, ⟨17, -20⟩]]` in
`SL₂(GaussianInt, (4))`. -/
def gaussianIntWitnessRelativeSL :
    relativeSL 2 GaussianInt (Ideal.span {(4 : GaussianInt)}) :=
  let M : Matrix (Fin 2) (Fin 2) GaussianInt :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ⟨1, 4⟩ | 0, 1 => 12 | 1, 0 => ⟨8, 4⟩ | 1, 1 => ⟨17, -20⟩
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change (⟨1, 4⟩ : GaussianInt) * ⟨17, -20⟩ - (12 : GaussianInt) * ⟨8, 4⟩ = 1; decide
  ⟨⟨M, hdet⟩, mem_relativeSL_iff.mpr fun i j ↦ by
    rw [Ideal.mem_span_singleton]
    fin_cases i <;> fin_cases j
    · refine ⟨⟨0, 1⟩, ?_⟩; change (⟨1, 4⟩ : GaussianInt) - 1 = 4 * ⟨0, 1⟩; decide
    · refine ⟨3, ?_⟩; change (12 : GaussianInt) - 0 = 4 * 3; decide
    · refine ⟨⟨2, 1⟩, ?_⟩; change (⟨8, 4⟩ : GaussianInt) - 0 = 4 * ⟨2, 1⟩; decide
    · refine ⟨⟨4, -5⟩, ?_⟩; change (⟨17, -20⟩ : GaussianInt) - 1 = 4 * ⟨4, -5⟩; decide⟩

private lemma mapRelativeSL_gaussianIntWitnessRelativeSL :
    let e := gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta
    ∀ hle : (Ideal.span {(4 : GaussianInt)}).map e.toRingHom ≤
        Ideal.span {(4 : 𝓞 (CyclotomicField 4 ℚ))},
      mapRelativeSL 2 e.toRingHom hle gaussianIntWitnessRelativeSL =
        gaussianWitnessMatrix minpoly_cyclotomicFourTheta := by
  intro e hle
  refine Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · simp only [coe_mapRelativeSL, Fin.zero_eta, Fin.isValue]
    change e ⟨1, 4⟩ = (gaussianWitnessMatrix minpoly_cyclotomicFourTheta).1 0 0
    simp only [gaussianWitnessMatrix, e, gaussianIntRingEquiv_apply, Matrix.of_apply,
      Int.cast_one, Int.cast_ofNat]; ring
  · simp only [coe_mapRelativeSL, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    change e 12 = (gaussianWitnessMatrix minpoly_cyclotomicFourTheta).1 0 1
    simp only [gaussianWitnessMatrix, Matrix.of_apply, map_ofNat]
  · simp only [coe_mapRelativeSL, Fin.mk_one, Fin.zero_eta, Fin.isValue]
    change e ⟨8, 4⟩ = (gaussianWitnessMatrix minpoly_cyclotomicFourTheta).1 1 0
    simp only [gaussianWitnessMatrix, e, gaussianIntRingEquiv_apply, Matrix.of_apply,
      Int.cast_ofNat]; ring
  · simp only [coe_mapRelativeSL, Fin.mk_one, Fin.isValue]
    change e ⟨17, -20⟩ = (gaussianWitnessMatrix minpoly_cyclotomicFourTheta).1 1 1
    simp only [gaussianWitnessMatrix, e, gaussianIntRingEquiv_apply, Matrix.of_apply,
      Int.cast_ofNat, Int.cast_neg]; ring

private lemma eq_one_of_mem_rootsOfUnity_of_eq_one {R : Type*} [CommMonoid R] {m : ℕ}
    (hm : m = 1) (z : rootsOfUnity m R) : z = 1 :=
  Subtype.ext (by simpa [hm] using (mem_rootsOfUnity m z.1).mp z.2)

/-- **Unconditional base-case realization on `ℚ(i)` at the unit ideal `⊤`**: in Lean with standard
axioms (via `GaussianInt` being a Euclidean domain), there exists a group isomorphism
`SK₁(𝓞(ℚ(i)), ⊤) ≃* μ_{r(⊤)}(𝓞(ℚ(i)))` intertwining `RelativeSpecialK1.mkSL 2` with
`bmsSymbolSL2`. -/
theorem exists_bmsEquiv_cyclotomicFour_top :
    ∃ e : RelativeSpecialK1 (𝓞 (CyclotomicField 4 ℚ)) ⊤ ≃*
        rootsOfUnity (bmsModulusOrder (CyclotomicField 4 ℚ) ⊤) (𝓞 (CyclotomicField 4 ℚ)),
      ∀ A : relativeSL 2 (𝓞 (CyclotomicField 4 ℚ)) ⊤,
        e (RelativeSpecialK1.mkSL 2 A) = bmsSymbolSL2 (CyclotomicField 4 ℚ) ⊤ A := by
  let φ := gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta
  have : Subsingleton (SpecialK1 (𝓞 (CyclotomicField 4 ℚ))) :=
    (SpecialK1.mapEquiv φ).symm.injective.subsingleton
  have : Subsingleton (RelativeSpecialK1 (𝓞 (CyclotomicField 4 ℚ)) ⊤) :=
    (RelativeSpecialK1.topEquiv (𝓞 (CyclotomicField 4 ℚ))).injective.subsingleton
  have hr1 := bmsModulusOrder_top (CyclotomicField 4 ℚ)
  exact ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
           right_inv := fun z ↦ (eq_one_of_mem_rootsOfUnity_of_eq_one hr1 z).symm,
           map_mul' := fun _ _ ↦ (mul_one 1).symm },
    fun A ↦ (eq_one_of_mem_rootsOfUnity_of_eq_one hr1 _).symm⟩

/-- `ℚ` is not totally complex while the principal ideal `(8)` of `𝓞 ℚ` is nonzero. -/
theorem not_isTotallyComplex_rat_and_span_eight_ne_bot :
    ¬ _root_.NumberField.IsTotallyComplex ℚ ∧ Ideal.span {(8 : 𝓞 ℚ)} ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, span_natCast_ne_bot (n := 8) (by decide)⟩
  have hfin := @_root_.NumberField.IsTotallyComplex.finrank ℚ _ _ h
  rw [Module.finrank_self] at hfin; omega

/-- **Hypothesis-sharpness counterexample over `ℚ` at `I = (8)`**: dropping `[IsTotallyComplex K]`
breaks the Bass–Milnor–Serre isomorphism, since `SK₁(𝓞 ℚ, 8 𝓞 ℚ) ≃* SK₁(ℤ, 8ℤ)` is trivial by
Mennicke's theorem whereas `μ_{r(8 𝓞 ℚ)}(𝓞 ℚ) = μ₂(𝓞 ℚ) = {±1}` has order `2`. -/
theorem not_exists_bmsEquiv_rat_span_eight :
    ¬ Nonempty (RelativeSpecialK1 (𝓞 ℚ) (Ideal.span {(8 : 𝓞 ℚ)}) ≃*
      rootsOfUnity (bmsModulusOrder ℚ (Ideal.span {(8 : 𝓞 ℚ)})) (𝓞 ℚ)) := by
  rintro ⟨e⟩
  have : Subsingleton (RelativeSpecialK1 (𝓞 ℚ) (Ideal.span {(8 : 𝓞 ℚ)})) :=
    (RelativeSpecialK1.mapEquiv Rat.ringOfIntegersEquiv rfl).injective.subsingleton
  have : Subsingleton (rootsOfUnity (bmsModulusOrder ℚ (Ideal.span {(8 : 𝓞 ℚ)})) (𝓞 ℚ)) :=
    e.symm.injective.subsingleton
  let u : rootsOfUnity (bmsModulusOrder ℚ (Ideal.span {(8 : 𝓞 ℚ)})) (𝓞 ℚ) :=
    ⟨-1, (mem_rootsOfUnity _ (-1 : (𝓞 ℚ)ˣ)).mpr (by rw [bmsModulusOrder_rat_span_eight]; norm_num)⟩
  have hu1 : (-1 : 𝓞 ℚ) = 1 :=
    congrArg (fun z : rootsOfUnity _ (𝓞 ℚ) ↦ ((z : (𝓞 ℚ)ˣ) : 𝓞 ℚ)) (Subsingleton.elim u 1)
  exact (Nat.cast_ne_zero.mpr (by decide)) (show (2 : 𝓞 ℚ) = 0 by linear_combination -hu1)
end ConcreteWitnesses

/-! ## 5. The Bass–Milnor–Serre Theorem and `@[megatheorem_corollary]` Interfaces -/

section Megatheorem
universe u
namespace RelativeSpecialK1
/-- **Bass–Milnor–Serre Theorem** (H. Bass, J. Milnor, and J.-P. Serre, "Solution of the
congruence subgroup problem for $\mathrm{SL}_n$ ($n \ge 3$) and $\mathrm{Sp}_{2n}$ ($n \ge 2$)",
*Publ. Math. IHÉS* **33** (1967), 59–137, DOI `10.1007/BF02684586`, Theorems 3.6 and 4.1; see
also J. Milnor, *Introduction to Algebraic $K$-Theory*, Ann. of Math. Stud. **72**, Princeton Univ.
Press, 1971, §§12–16): for every totally complex algebraic number field `K` and every nonzero ideal
`I` of `𝓞 K`, there exists a group isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` whose composition
with `SL₂(𝓞 K, I) →* SK₁(𝓞 K, I)` sends every `A ∈ SL₂(𝓞 K, I)` to `bmsSymbolSL2 K I A`. -/
megatheorem bass_milnor_serre (K : Type u) [Field K] [NumberField K]
    [_root_.NumberField.IsTotallyComplex K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ e : RelativeSpecialK1 (𝓞 K) I ≃* rootsOfUnity (bmsModulusOrder K I) (𝓞 K),
      ∀ A : relativeSL 2 (𝓞 K) I,
        e (RelativeSpecialK1.mkSL 2 A) = bmsSymbolSL2 K I A

/-- Canonical Bass–Milnor–Serre group isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` for a totally
complex number field `K` and nonzero ideal `I : Ideal (𝓞 K)`. -/
@[megatheorem_corollary]
def bmsEquiv (K : Type u) [Field K] [NumberField K]
    [_root_.NumberField.IsTotallyComplex K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    RelativeSpecialK1 (𝓞 K) I ≃* rootsOfUnity (bmsModulusOrder K I) (𝓞 K) :=
  (RelativeSpecialK1.bass_milnor_serre K hI).choose

/-- `RelativeSpecialK1.bmsEquiv` evaluates on `SL₂(𝓞 K, I)` classes via `bmsSymbolSL2`. -/
@[megatheorem_corollary]
theorem bmsEquiv_mkSL_two (K : Type u) [Field K] [NumberField K]
    [_root_.NumberField.IsTotallyComplex K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (A : relativeSL 2 (𝓞 K) I) :
    RelativeSpecialK1.bmsEquiv K I hI (RelativeSpecialK1.mkSL 2 A) = bmsSymbolSL2 K I A :=
  (RelativeSpecialK1.bass_milnor_serre K hI).choose_spec A

/-- **Uniqueness of the Bass–Milnor–Serre isomorphism**: because `𝓞 K` has Krull dimension at most
`1` and hence Bass stable range at most `2`, `SL₂(𝓞 K, I) →* SK₁(𝓞 K, I)` is surjective, so there
is a unique isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` intertwining `RelativeSpecialK1.mkSL 2` with
`bmsSymbolSL2 K I`. -/
@[megatheorem_corollary]
theorem bmsEquiv_unique (K : Type u) [Field K] [NumberField K]
    [_root_.NumberField.IsTotallyComplex K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃! e : RelativeSpecialK1 (𝓞 K) I ≃* rootsOfUnity (bmsModulusOrder K I) (𝓞 K),
      ∀ A : relativeSL 2 (𝓞 K) I,
        e (RelativeSpecialK1.mkSL 2 A) = bmsSymbolSL2 K I A := by
  have hdim : ringKrullDim (𝓞 K) ≤ (1 : WithBot ℕ∞) := by
    simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 (𝓞 K))
  have : Ring.HasStableRange 2 (𝓞 K) := Ring.hasStableRange_succ_of_ringKrullDim_le (𝓞 K) 1 hdim
  refine ⟨RelativeSpecialK1.bmsEquiv K I hI, RelativeSpecialK1.bmsEquiv_mkSL_two K hI, fun e he ↦
    MulEquiv.ext fun x ↦ ?_⟩
  obtain ⟨A, rfl⟩ := RelativeSpecialK1.mkSL_two_surjective_of_hasStableRange_two I x
  rw [he A, RelativeSpecialK1.bmsEquiv_mkSL_two K hI A]

private def rootsOfUnityCongrEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {m n : ℕ} (hmn : m = n) : rootsOfUnity m R ≃* rootsOfUnity n S where
  toFun z := ⟨Units.map e.toMonoidHom z.1, by
    have hz : z.1 ^ m = 1 := (mem_rootsOfUnity m z.1).mp z.2
    rw [mem_rootsOfUnity, ← map_pow, ← hmn, hz, map_one]⟩
  invFun w := ⟨Units.map e.symm.toMonoidHom w.1, by
    have hw : w.1 ^ n = 1 := (mem_rootsOfUnity n w.1).mp w.2
    rw [mem_rootsOfUnity, ← map_pow, hmn, hw, map_one]⟩
  left_inv z := by ext; simp
  right_inv w := by ext; simp
  map_mul' a b := by ext; simp

/-- Canonical Bass–Milnor–Serre isomorphism
`SK₁(ℤ[i], 4ℤ[i]) ≃* rootsOfUnity 2 GaussianInt`. -/
@[megatheorem_corollary]
def gaussianIntSpanFourEquiv :
    RelativeSpecialK1 GaussianInt (Ideal.span {(4 : GaussianInt)}) ≃*
      rootsOfUnity 2 GaussianInt :=
  (RelativeSpecialK1.mapEquiv
      (gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta)
      (show (Ideal.span {(4 : GaussianInt)}).map
          (gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta).toRingHom =
          Ideal.span {(4 : 𝓞 (CyclotomicField 4 ℚ))} by
        rw [Ideal.map_span, Set.image_singleton, map_ofNat])).trans
    ((RelativeSpecialK1.bmsEquiv (CyclotomicField 4 ℚ)
        (Ideal.span {(4 : 𝓞 (CyclotomicField 4 ℚ))})
        (span_natCast_ne_bot (n := 4) (by decide))).trans
      (rootsOfUnityCongrEquiv
        (gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta).symm
        (bmsModulusOrder_gaussian_span_four minpoly_cyclotomicFourTheta
          adjoin_cyclotomicFourTheta)))
end RelativeSpecialK1

/-- **Absolute vanishing of `SK₁(𝓞 K)`** for any totally complex number field `K`. -/
@[megatheorem_corollary]
theorem SpecialK1.subsingleton_ringOfIntegers_of_isTotallyComplex (K : Type u) [Field K]
    [NumberField K] [_root_.NumberField.IsTotallyComplex K] :
    Subsingleton (SpecialK1 (𝓞 K)) := by
  have hsub1 : Subsingleton (rootsOfUnity 1 (𝓞 K)) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 ^ 1 = 1 := (mem_rootsOfUnity 1 x.1).mp x.2
      have hy : y.1 ^ 1 = 1 := (mem_rootsOfUnity 1 y.1).mp y.2
      rw [pow_one] at hx hy; exact hx.trans hy.symm⟩
  exact (((RelativeSpecialK1.topEquiv (𝓞 K)).symm.trans
    (RelativeSpecialK1.bmsEquiv K ⊤ top_ne_bot)).trans
      (RelativeSpecialK1.rootsOfUnityCongrEquiv (RingEquiv.refl (𝓞 K))
        (bmsModulusOrder_top K))).toEquiv.subsingleton

/-- The class of `gaussianIntWitnessRelativeSL` in `SK₁(ℤ[i], 4ℤ[i])` is nontrivial (`≠ 1`). -/
@[megatheorem_corollary]
theorem mkSL_gaussianIntWitnessRelativeSL_ne_one :
    RelativeSpecialK1.mkSL 2 gaussianIntWitnessRelativeSL ≠ 1 := fun h1 ↦ by
  have hwit :
      ((RelativeSpecialK1.gaussianIntSpanFourEquiv
          (RelativeSpecialK1.mkSL 2 gaussianIntWitnessRelativeSL) : GaussianIntˣ) :
            GaussianInt) = -1 := by
    dsimp only [RelativeSpecialK1.gaussianIntSpanFourEquiv]
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, RelativeSpecialK1.mapEquiv_apply,
      RelativeSpecialK1.map_mkSL, mapRelativeSL_gaussianIntWitnessRelativeSL,
      RelativeSpecialK1.bmsEquiv_mkSL_two]
    change (gaussianIntRingEquiv minpoly_cyclotomicFourTheta adjoin_cyclotomicFourTheta).symm
      ((bmsSymbolSL2 (CyclotomicField 4 ℚ) (Ideal.span {(4 : 𝓞 (CyclotomicField 4 ℚ))})
        (gaussianWitnessMatrix minpoly_cyclotomicFourTheta) :
          (𝓞 (CyclotomicField 4 ℚ))ˣ) : 𝓞 (CyclotomicField 4 ℚ)) = -1
    rw [val_coe_bmsSymbolSL2_gaussianWitnessMatrix minpoly_cyclotomicFourTheta
      adjoin_cyclotomicFourTheta, map_neg, map_one]
  have hval := congrArg
    (fun x ↦ ((RelativeSpecialK1.gaussianIntSpanFourEquiv x : GaussianIntˣ) : GaussianInt)) h1
  rw [hwit, map_one, OneMemClass.coe_one, Units.val_one] at hval
  exact absurd hval (by decide)

/-- `SK₁(ℤ[i], 4ℤ[i])` is a nontrivial commutative group (isomorphic to `μ₂(ℤ[i]) = {±1}`). -/
@[megatheorem_corollary]
theorem nontrivial_relativeSpecialK1_gaussianInt_span_four :
    Nontrivial (RelativeSpecialK1 GaussianInt (Ideal.span {(4 : GaussianInt)})) :=
  ⟨⟨RelativeSpecialK1.mkSL 2 gaussianIntWitnessRelativeSL, 1,
    mkSL_gaussianIntWitnessRelativeSL_ne_one⟩⟩
end Megatheorem

end PaperLib.Algebra.KTheory
end
