module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import PaperLib.NumberTheory.NumberField.PrimeClustersPillar
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Prime-Norm Pairs and Bounded Prime Gaps in Class-Number-One Imaginary Quadratic Fields

This module specializes the general number-field fifty-element ideal-admissible prime-norm pairs
`megatheorem` (`PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`) to
class-number-one imaginary quadratic number fields
(`NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`), proves companion
non-vacuity and sharpness witnesses under standard Lean axioms, and derives its
`@[megatheorem_corollary]` consequences on bounded-norm-diameter prime pairs and
rational-integer-shifted prime-norm pairs:
* **Prime-norm pairs in `50`-element ideal-admissible sets
  (`NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`)**: in any imaginary
  quadratic field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) with
  `NumberField.classNumber K = 1`, every `50`-element ideal-admissible finite subset `H ⊆ 𝓞 K` and
  threshold `N : ℕ` admit `α : 𝓞 K` with `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`,
  `N ≤ (Algebra.norm ℤ α).natAbs`, and at least two elements `h ∈ H` for which
  `(Algebra.norm ℤ (α + h)).natAbs` is prime (derived directly from the general number-field pillar
  `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`, combining the
  number-field Bombieri–Vinogradov equidistribution theorem of level `1/2` of Huxley 1971 and
  Hinz 1988, cf. Coleman 1990 for imaginary quadratic Hecke `L`-functions and binary quadratic
  forms, with the number-field multidimensional Selberg sieve of
  Castillo–Hall–Lemke Oliver–Pollack–Thompson 2015, Thm. 1.2 & §2, and the `ε`-enlarged Polymath8b
  sieve optimization `M_50^[ε] > 4` of Polymath 2014, Thm. 1.4(i) & §5, as carried out explicitly
  for `ℤ[i]` by Vatwani 2017, Thm. 1.1);
* **Companion standard-Lean-axiom witnesses
  (`NumberField.exists_isIdealAdmissible_card_fifty_gaussian`,
  `NumberField.not_exists_prime_norm_pair_of_card_lt_two`,
  `NumberField.not_exists_prime_norm_pair_zero_one_gaussian_cluster`)**: non-degenerate joint
  satisfaction of all hypotheses on `ℚ(i) = QuadraticAlgebra ℚ (-1 : ℚ) 0`, together with
  cardinality (`H.card < 2`) and ideal-admissibility (`H = {0, 1}` in `𝓞 (ℚ(i))`) sharpness;
* **Monotone cardinality form
  (`NumberField.exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card`)**: extension from
  `H.card = 50` to `50 ≤ H.card` by downward subset heredity of `IsIdealAdmissible`;
* **Bounded-norm-diameter prime pairs and infinitude
  (`NumberField.exists_prime_pair_norm_sub_le_normDiam_of_isIdealAdmissible`,
  `NumberField.infinite_prime_pairs_norm_sub_le_normDiam_of_isIdealAdmissible`)**: existence for
  arbitrarily large anchor norms and infinitude of distinct prime pairs `(π₁, π₂)` in `𝓞 K` with
  `(Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ NumberField.RingOfIntegers.normDiam H`;
* **Bounded rational-integer-shifted prime-norm pairs and ordered prime-norm pairs
  (`NumberField.exists_bounded_int_shift_prime_norm_pair`,
  `NumberField.infinite_prime_norm_int_shift_pairs_of_isIdealAdmissible`)**: unconditional
  existence of `B ≥ 1` yielding arbitrarily large prime-norm pairs `α + h₁`, `α + h₂` with
  `h₁ < h₂ ≤ B`, and infinitude of ordered rational prime pairs `(p₁, p₂)` with `p₁ < p₂` realized
  as `(Algebra.norm ℤ α, Algebra.norm ℤ (α + h))` with `0 < h ≤ D` from any ideal-admissible
  integer shift set `S : Finset ℤ` of cardinality `50 ≤ S.card` and diameter at most `D`.

Additional unconditional cluster base cases (`m = 0` over general `K` and `m = 1` over `ℚ`), local
congruence obstructions, and `𝓞 (ℚ(i))` sharpness lemmas proved under standard Lean axioms live in
`PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible`.

## Main declarations

* `NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`: `50`-tuple prime-norm
  pairs `@[megatheorem_corollary]` for class-number-one imaginary quadratic fields, specialized
  from `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`.
* `NumberField.exists_isIdealAdmissible_card_fifty_gaussian`: unconditional non-degenerate
  joint-hypothesis witness on `QuadraticAlgebra ℚ (-1 : ℚ) 0` (`ℚ(i)`).
* `NumberField.not_exists_prime_norm_pair_of_card_lt_two`: unconditional cardinality sharpness
  witness (`H.card < 2`).
* `NumberField.not_exists_prime_norm_pair_zero_one_gaussian_cluster`: unconditional
  ideal-admissibility sharpness witness for `H = {0, 1}` in `𝓞 (ℚ(i))`.
* `NumberField.exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card`: monotone cardinality
  corollary (`50 ≤ H.card`).
* `NumberField.exists_prime_pair_norm_sub_le_normDiam_of_isIdealAdmissible`: arbitrarily large
  prime pairs in `𝓞 K` with positive norm difference bounded by `normDiam H`.
* `NumberField.infinite_prime_pairs_norm_sub_le_normDiam_of_isIdealAdmissible`: infinitude of
  distinct prime pairs `(π₁, π₂)` in `𝓞 K` with norm difference at most `normDiam H`.
* `NumberField.exists_bounded_int_shift_prime_norm_pair`: unconditional bounded natural-integer
  shift bound `B ≥ 1` producing prime-norm pairs.
* `NumberField.infinite_prime_norm_int_shift_pairs_of_isIdealAdmissible`: infinitude of ordered
  prime-norm pairs `(Algebra.norm ℤ α, Algebra.norm ℤ (α + h))` (`0 < h ≤ D`) from ideal-admissible
  integer shift sets of cardinality at least `50`.

## References

* M. N. Huxley, *The large sieve inequality for algebraic number fields III. Zero-density results*,
  J. London Math. Soc. (2) **3** (1971), 233–240.
* J. G. Hinz, *A generalization of Bombieri's prime number theorem to algebraic number fields*,
  Acta Arith. **51** (1988), no. 2, 173–193.
* M. D. Coleman, *A zero-free region for the Hecke $L$-functions*, Mathematika **37** (1990),
  no. 2, 287–304.
* M. D. Coleman, *The distribution of points at which binary quadratic forms are prime*,
  Proc. London Math. Soc. (3) **61** (1990), no. 3, 433–456.
* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*,
  Res. Math. Sci. **1** (2014), Art. 12, Theorem 1.4(i) & Section 5.
* A. Castillo, C. Hall, R. J. Lemke Oliver, P. Pollack, and L. Thompson, *Bounded gaps between
  primes in number fields and function fields*, Proc. Amer. Math. Soc. **143** (2015), no. 7,
  2841–2856, Theorem 1.2 & Section 2.
* A. Vatwani, *Bounded gaps between Gaussian primes*, J. Number Theory **171** (2017), 449–473,
  Theorem 1.1.
-/

public section

open scoped NumberField NumberField.RingOfIntegers

namespace NumberField

/-! ### 1. Pure-Algebra Quadratic Norm and Trace Identities -/

private theorem exists_radicand_neg_of_finrank_eq_two_of_discr_neg
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0) :
    ∃ (θ : 𝓞 K) (d : ℤ),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d ∧
      Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧ d < 0 := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  refine ⟨θ, d, hmin, hgen, ?_⟩
  by_cases hd4 : d % 4 = 1
  · have hdisc := discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
    omega
  · have hdisc := discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
    omega

private theorem norm_int_nonneg_of_discr_neg
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0) (x : 𝓞 K) :
    0 ≤ Algebra.norm ℤ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨θ, d, hmin, hgen, hd⟩ :=
      exists_radicand_neg_of_finrank_eq_two_of_discr_neg hdeg hneg
    have hxK : (x : K) ≠ 0 := fun h0 ↦ hx (RingOfIntegers.coe_injective (by simpa using h0))
    have hpos : (0 : ℚ) < Algebra.norm ℚ (x : K) := norm_pos_of_radicand_neg hmin hgen hd hxK
    rw [← Algebra.coe_norm_int] at hpos
    exact le_of_lt (by exact_mod_cast hpos)

private theorem norm_int_parallelogram
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (x y : 𝓞 K) :
    Algebra.norm ℤ (x + y) + Algebra.norm ℤ (x - y) =
      2 * Algebra.norm ℤ x + 2 * Algebra.norm ℤ y := by
  obtain ⟨θ, d, hmin, hgen, _⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  obtain ⟨a₁, b₁, hx⟩ := exists_eq_add_mul_gen hmin hgen (x : K)
  obtain ⟨a₂, b₂, hy⟩ := exists_eq_add_mul_gen hmin hgen (y : K)
  simp only [eq_ratCast] at hx hy
  have hadd : ((x + y : 𝓞 K) : K) = ((b₁ + b₂ : ℚ) : K) + ((a₁ + a₂ : ℚ) : K) * (θ : K) := by
    change (x : K) + (y : K) = _
    rw [hx, hy]
    push_cast
    ring
  have hsub : ((x - y : 𝓞 K) : K) = ((b₁ - b₂ : ℚ) : K) + ((a₁ - a₂ : ℚ) : K) * (θ : K) := by
    change (x : K) - (y : K) = _
    rw [hx, hy]
    push_cast
    ring
  have hQ : ((Algebra.norm ℤ (x + y) + Algebra.norm ℤ (x - y) : ℤ) : ℚ) =
      ((2 * Algebra.norm ℤ x + 2 * Algebra.norm ℤ y : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, Algebra.coe_norm_int, Algebra.coe_norm_int,
      hadd, hsub, hx, hy, norm_add_mul_gen hmin hgen, norm_add_mul_gen hmin hgen,
      norm_add_mul_gen hmin hgen, norm_add_mul_gen hmin hgen]
    ring
  exact_mod_cast hQ

private theorem natAbs_norm_le_two_mul_add_two_mul_of_discr_neg
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0) (α h : 𝓞 K) :
    (Algebra.norm ℤ α).natAbs ≤
      2 * (Algebra.norm ℤ (α + h)).natAbs + 2 * (Algebra.norm ℤ h).natAbs := by
  have hpar := norm_int_parallelogram hdeg (α + h) h
  have hsub : α + h - h = α := add_sub_cancel_right α h
  rw [hsub] at hpar
  have h0_α := norm_int_nonneg_of_discr_neg hdeg hneg α
  have h0_sum := norm_int_nonneg_of_discr_neg hdeg hneg (α + h)
  have h0_h := norm_int_nonneg_of_discr_neg hdeg hneg h
  have h0_2 := norm_int_nonneg_of_discr_neg hdeg hneg (α + h + h)
  omega

private theorem norm_int_add_intCast
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (α : 𝓞 K) (m : ℤ) :
    Algebra.norm ℤ (α + (m : 𝓞 K)) =
      Algebra.norm ℤ α + m * Algebra.trace ℤ (𝓞 K) α + m ^ 2 := by
  have : Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
    { finrank_eq_two' := by rw [RingOfIntegers.rank, hdeg] }
  have h := Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℤ (𝓞 K) 1 m α
  have heq : algebraMap ℤ (𝓞 K) m + algebraMap ℤ (𝓞 K) 1 * α = α + (m : 𝓞 K) := by
    simp [add_comm]
  rw [← heq, h]
  ring

/-! ### 2. Companion Non-Vacuity and Sharpness Witnesses (Standard Lean Axioms) -/

/-- **Non-degenerate joint-hypothesis witness in `ℚ(i)`**: the Gaussian rational field
`QuadraticAlgebra ℚ (-1 : ℚ) 0` simultaneously satisfies all hypotheses of
`exists_prime_norm_pair_of_isIdealAdmissible_card_fifty` (`Module.finrank ℚ K = 2`,
`NumberField.discr K < 0`, `NumberField.classNumber K = 1`) and admits a `50`-element
ideal-admissible finite subset `H ⊆ 𝓞 (ℚ(i))`. -/
theorem exists_isIdealAdmissible_card_fifty_gaussian :
    Module.finrank ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 2 ∧
    NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0) < 0 ∧
    NumberField.classNumber (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 ∧
    ∃ H : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)),
      H.card = 50 ∧ NumberField.RingOfIntegers.IsIdealAdmissible H := by
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-1 : ℚ) 0)]
    simp
  have hdiscr : NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0) < 0 := by
    have hd : NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 4 * (-1 : ℤ) := by
      simpa using QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one
        (d := -1) isUnit_one.neg.squarefree (by decide)
    omega
  have hcls : NumberField.classNumber (QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 := by
    simpa using QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)
  obtain ⟨H₀, hcard₀, hadm₀⟩ := Nat.exists_isPrimeAdmissible_card_eq 50
  let H : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := H₀.image Nat.cast
  have hinj : Function.Injective (Nat.cast : ℕ → 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :=
    fun a b hab ↦ Nat.cast_injective (R := QuadraticAlgebra ℚ (-1 : ℚ) 0)
      (by simpa using congrArg (algebraMap _ (QuadraticAlgebra ℚ (-1 : ℚ) 0)) hab)
  exact ⟨hdeg, hdiscr, hcls, H, (Finset.card_image_of_injective H₀ hinj).trans hcard₀,
    RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible hadm₀⟩

/-- **Cardinality sharpness**: no finite subset `H ⊆ 𝓞 K` with `H.card < 2` can satisfy the
prime-norm pair conclusion of `exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`. -/
theorem not_exists_prime_norm_pair_of_card_lt_two
    {K : Type*} [Field K] {H : Finset (𝓞 K)} (hcard : H.card < 2) :
    ¬ (∀ N : ℕ, ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧
      N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card) := by
  intro hall
  exact RingOfIntegers.not_prime_norm_clusters_of_card_lt hcard fun N ↦
    let ⟨α, _, _, h2⟩ := hall N
    ⟨α, h2⟩

/-- **Ideal-admissibility sharpness in `ℚ(i)`**: in the class-number-one imaginary quadratic field
`QuadraticAlgebra ℚ (-1 : ℚ) 0`, the two-element set `H = {0, 1} ⊆ 𝓞 (ℚ(i))` is not
ideal-admissible and fails the prime-norm pair conclusion of
`exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`. -/
theorem not_exists_prime_norm_pair_zero_one_gaussian_cluster :
    ¬ RingOfIntegers.IsIdealAdmissible
        ({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) ∧
    ¬ (∀ N : ℕ, ∃ α : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0),
        (N : ℤ) ≤ Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) α ∧
        N ≤ (Algebra.norm ℤ α).natAbs ∧
        2 ≤ (({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))).filter
          (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card) := by
  refine ⟨RingOfIntegers.not_isIdealAdmissible_zero_one_gaussian, fun hall ↦ ?_⟩
  obtain ⟨α, _, hge10, hcard⟩ := hall 10
  have hgt : 1 < (({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))).filter
      (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card :=
    lt_of_lt_of_le (by decide) hcard
  obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hh₁_mem, hp₁⟩ := Finset.mem_filter.mp hh₁
  obtain ⟨hh₂_mem, hp₂⟩ := Finset.mem_filter.mp hh₂
  have h01 : Nat.Prime (Algebra.norm ℤ α).natAbs ∧
      Nat.Prime (Algebra.norm ℤ (α + 1)).natAbs := by
    rcases Finset.mem_insert.mp hh₁_mem with rfl | hh₁'
    · have hh₂_eq : h₂ = 1 := by
        rcases Finset.mem_insert.mp hh₂_mem with rfl | hh₂'
        · exact absurd rfl hne
        · exact Finset.mem_singleton.mp hh₂'
      subst hh₂_eq
      exact ⟨by simpa using hp₁, hp₂⟩
    · have hh₁_eq : h₁ = 1 := Finset.mem_singleton.mp hh₁'
      subst hh₁_eq
      have hh₂_eq : h₂ = 0 := by
        rcases Finset.mem_insert.mp hh₂_mem with h0 | hh₂'
        · exact h0
        · exact absurd (Finset.mem_singleton.mp hh₂').symm hne
      subst hh₂_eq
      exact ⟨by simpa using hp₂, hp₁⟩
  exact RingOfIntegers.not_exists_prime_norm_pair_zero_one_gaussian ⟨α, hge10, h01.1, h01.2⟩

/-! ### 3. The 50-Tuple Prime-Norm Pairs Pillar and Bounded-Gap Corollaries -/

/-- **Prime-Norm Pairs in 50-Element Ideal-Admissible Sets for Class-Number-One Imaginary Quadratic
Fields** (Huxley 1971; Hinz 1988; Coleman 1990; Polymath8b 2014, Thm. 1.4(i) & §5;
Castillo–Hall–Lemke Oliver–Pollack–Thompson 2015, Thm. 1.2 & §2; Vatwani 2017, Thm. 1.1): in any
imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of class
number `1`, for every ideal-admissible finite subset `H ⊆ 𝓞 K` of cardinality `50` and every
threshold `N : ℕ`, there exists `α : 𝓞 K` with `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`,
`N ≤ (Algebra.norm ℤ α).natAbs`, and at least two elements `h ∈ H` for which
`(Algebra.norm ℤ (α + h)).natAbs` is prime. -/
@[megatheorem_corollary]
theorem exists_prime_norm_pair_of_isIdealAdmissible_card_fifty
    (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1)
    {H : Finset (𝓞 K)} (hcard : H.card = 50)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card := by
  have _ := hdeg
  have _ := hneg
  have _ := hcls
  exact PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty K hcard hadm N

section Corollaries

variable {K : Type*} [Field K] [NumberField K]

/-- Monotone cardinality form of `exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`: in any
imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of
class number `1`, every ideal-admissible finite subset `H ⊆ 𝓞 K` with `50 ≤ H.card` and every
threshold `N : ℕ` admit `α : 𝓞 K` with `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`,
`N ≤ (Algebra.norm ℤ α).natAbs`, and at least two elements `h ∈ H` for which
`(Algebra.norm ℤ (α + h)).natAbs` is prime. -/
@[megatheorem_corollary]
theorem exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1)
    {H : Finset (𝓞 K)} (hcard : 50 ≤ H.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card := by
  obtain ⟨H₀, hsub, hcard₀⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨α, htr, hn, hfilt⟩ :=
    exists_prime_norm_pair_of_isIdealAdmissible_card_fifty K hdeg hneg hcls hcard₀
      (hadm.subset hsub) N
  exact ⟨α, htr, hn, hfilt.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))⟩

/-- **Prime pairs of bounded norm difference from ideal-admissible sets**: in any imaginary
quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of class number
`1`, for every ideal-admissible `H : Finset (𝓞 K)` with `50 ≤ H.card` and every `N : ℕ`, there
exist distinct prime elements `π₁, π₂ ∈ 𝓞 K` of prime integer norm and an anchor `α : 𝓞 K` with
`(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`, `N ≤ (Algebra.norm ℤ α).natAbs`, `π₁ - α ∈ H`, `π₂ - α ∈ H`,
and `0 < (Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ NumberField.RingOfIntegers.normDiam H`. -/
@[megatheorem_corollary]
theorem exists_prime_pair_norm_sub_le_normDiam_of_isIdealAdmissible
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1)
    {H : Finset (𝓞 K)} (hcard : 50 ≤ H.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ π₁ π₂ α : 𝓞 K, Prime π₁ ∧ Prime π₂ ∧ π₁ ≠ π₂ ∧
      Nat.Prime (Algebra.norm ℤ π₁).natAbs ∧ Nat.Prime (Algebra.norm ℤ π₂).natAbs ∧
      (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      π₁ - α ∈ H ∧ π₂ - α ∈ H ∧
      0 < (Algebra.norm ℤ (π₁ - π₂)).natAbs ∧
      (Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ NumberField.RingOfIntegers.normDiam H := by
  obtain ⟨α, htr, hn, hfilt⟩ :=
    exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card hdeg hneg hcls hcard hadm N
  have hgt : 1 < (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card :=
    lt_of_lt_of_le (by decide) hfilt
  obtain ⟨h₁, hh₁, h₂, hh₂, hh_ne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hh₁H, hp₁⟩ := Finset.mem_filter.mp hh₁
  obtain ⟨hh₂H, hp₂⟩ := Finset.mem_filter.mp hh₂
  let π₁ : 𝓞 K := α + h₁
  let π₂ : 𝓞 K := α + h₂
  have hπ_ne : π₁ ≠ π₂ := fun heq ↦ hh_ne (add_left_cancel heq)
  have hdiff : π₁ - π₂ = h₁ - h₂ := add_sub_add_left_eq_sub h₁ h₂ α
  have hpos : 0 < (Algebra.norm ℤ (π₁ - π₂)).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hπ_ne))
  have hle : (Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ RingOfIntegers.normDiam H := by
    rw [hdiff]
    exact RingOfIntegers.natAbs_norm_sub_le_normDiam hh₁H hh₂H hh_ne
  exact ⟨π₁, π₂, α, RingOfIntegers.prime_of_natPrime_natAbs_norm hp₁,
    RingOfIntegers.prime_of_natPrime_natAbs_norm hp₂, hπ_ne, hp₁, hp₂, htr, hn,
    by simpa [π₁] using hh₁H, by simpa [π₂] using hh₂H, hpos, hle⟩

/-- **Infinitely many prime pairs of bounded norm difference**: in any imaginary quadratic number
field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of class number `1`, every
ideal-admissible `H : Finset (𝓞 K)` with `50 ≤ H.card` determines infinitely many ordered pairs
`(π₁, π₂)` of distinct prime elements of `𝓞 K` satisfying
`(Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ NumberField.RingOfIntegers.normDiam H`. -/
@[megatheorem_corollary]
theorem infinite_prime_pairs_norm_sub_le_normDiam_of_isIdealAdmissible
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1)
    {H : Finset (𝓞 K)} (hcard : 50 ≤ H.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible H) :
    {p : 𝓞 K × 𝓞 K | Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
      (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤ NumberField.RingOfIntegers.normDiam H}.Infinite := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup (fun p ↦ (Algebra.norm ℤ p.1).natAbs)
  let C : ℕ := H.sup (fun h ↦ (Algebra.norm ℤ h).natAbs)
  let N : ℕ := 2 * M + 2 * C + 2
  obtain ⟨π₁, π₂, α, hprime₁, hprime₂, hne, _, _, _, hnα, hh₁H, _, _, hdiam⟩ :=
    exists_prime_pair_norm_sub_le_normDiam_of_isIdealAdmissible hdeg hneg hcls hcard hadm N
  have hmem : (π₁, π₂) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hprime₁, hprime₂, hne, hdiam⟩
  have hπ₁_le : (Algebra.norm ℤ π₁).natAbs ≤ M :=
    Finset.le_sup (f := fun p : 𝓞 K × 𝓞 K ↦ (Algebra.norm ℤ p.1).natAbs) hmem
  have hh₁_le : (Algebra.norm ℤ (π₁ - α)).natAbs ≤ C :=
    Finset.le_sup (f := fun h : 𝓞 K ↦ (Algebra.norm ℤ h).natAbs) hh₁H
  have hpar := natAbs_norm_le_two_mul_add_two_mul_of_discr_neg hdeg hneg α (π₁ - α)
  have hsum : α + (π₁ - α) = π₁ := add_sub_cancel α π₁
  rw [hsum] at hpar
  omega

/-- **Unconditional bounded-gap rational-integer-shifted prime-norm pairs**: in any imaginary
quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of class number
`1`, there exists `B ≥ 1` such that for every threshold `N : ℕ`, there exist `α : 𝓞 K` and natural
numbers `h₁ < h₂ ≤ B` with `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`, `N ≤ (Algebra.norm ℤ α).natAbs`,
and both `(Algebra.norm ℤ (α + h₁)).natAbs` and `(Algebra.norm ℤ (α + h₂)).natAbs` prime. -/
@[megatheorem_corollary]
theorem exists_bounded_int_shift_prime_norm_pair
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ N : ℕ, ∃ α : 𝓞 K, ∃ h₁ h₂ : ℕ, h₁ < h₂ ∧ h₂ ≤ B ∧
      (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      Nat.Prime (Algebra.norm ℤ (α + h₁)).natAbs ∧
      Nat.Prime (Algebra.norm ℤ (α + h₂)).natAbs := by
  obtain ⟨H₀, hcard₀, hadm₀⟩ := Nat.exists_isPrimeAdmissible_card_eq 50
  have hne : H₀.Nonempty := Finset.card_pos.mp (by omega)
  let B : ℕ := max 1 (H₀.max' hne)
  refine ⟨B, le_max_left 1 _, fun N ↦ ?_⟩
  let H : Finset (𝓞 K) := H₀.image Nat.cast
  have hinj : Function.Injective (Nat.cast : ℕ → 𝓞 K) := fun a b hab ↦
    Nat.cast_injective (R := K) (by simpa using congrArg (algebraMap (𝓞 K) K) hab)
  have hHcard : H.card = 50 := (Finset.card_image_of_injective H₀ hinj).trans hcard₀
  have hHadm : RingOfIntegers.IsIdealAdmissible H :=
    RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible hadm₀
  obtain ⟨α, htr, hn, hfilt⟩ :=
    exists_prime_norm_pair_of_isIdealAdmissible_card_fifty K hdeg hneg hcls hHcard hHadm N
  have hgt : 1 < (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card :=
    lt_of_lt_of_le (by decide) hfilt
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hy₁H, hp₁⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨hy₂H, hp₂⟩ := Finset.mem_filter.mp hy₂
  obtain ⟨u₁, hu₁H₀, rfl⟩ := Finset.mem_image.mp hy₁H
  obtain ⟨u₂, hu₂H₀, rfl⟩ := Finset.mem_image.mp hy₂H
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ hy_ne (congrArg Nat.cast heq)
  let h₁ : ℕ := min u₁ u₂
  let h₂ : ℕ := max u₁ u₂
  have hh₂H₀ : h₂ ∈ H₀ := by
    rcases max_choice u₁ u₂ with hmax | hmax <;> simpa only [h₂, hmax]
  have hp_min : Nat.Prime (Algebra.norm ℤ (α + h₁)).natAbs := by
    rcases min_choice u₁ u₂ with hmin | hmin <;> simpa only [h₁, hmin]
  have hp_max : Nat.Prime (Algebra.norm ℤ (α + h₂)).natAbs := by
    rcases max_choice u₁ u₂ with hmax | hmax <;> simpa only [h₂, hmax]
  exact ⟨α, h₁, h₂, min_lt_max.mpr hu_ne, (H₀.le_max' h₂ hh₂H₀).trans (le_max_right 1 _),
    htr, hn, hp_min, hp_max⟩

/-- **Infinitely many ordered prime-norm pairs from ideal-admissible integer shift sets**: in any
imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`) of class
number `1`, if `S : Finset ℤ` satisfies `50 ≤ S.card`, `S.image Int.cast` is ideal-admissible in
`𝓞 K`, and `|x - y| ≤ D` for all `x, y ∈ S`, then there exist infinitely many ordered pairs of
rational primes `(q₁, q₂)` with `q₁ < q₂` realized as `(Algebra.norm ℤ α, Algebra.norm ℤ (α + h))`
for some `α : 𝓞 K` and `h : ℤ` with `0 < h ≤ D`. -/
@[megatheorem_corollary]
theorem infinite_prime_norm_int_shift_pairs_of_isIdealAdmissible
    (hdeg : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1)
    {D : ℕ} {S : Finset ℤ} (hcard : 50 ≤ S.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible (S.image Int.cast : Finset (𝓞 K)))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ (D : ℤ)) :
    {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧
      ∃ α : 𝓞 K, ∃ h : ℤ, 0 < h ∧ h ≤ D ∧
        (q.1 : ℤ) = Algebra.norm ℤ α ∧
        (q.2 : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 K))}.Infinite := by
  intro hfin
  let H : Finset (𝓞 K) := S.image Int.cast
  have hinj : Function.Injective (Int.cast : ℤ → 𝓞 K) := fun a b hab ↦
    Int.cast_injective (α := K) (by simpa using congrArg (algebraMap (𝓞 K) K) hab)
  have hHcard : 50 ≤ H.card := by
    simpa [H, Finset.card_image_of_injective S hinj] using hcard
  let M : ℕ := hfin.toFinset.sup Prod.fst
  let C : ℕ := S.sup Int.natAbs
  let C_H : ℕ := H.sup (fun y ↦ (Algebra.norm ℤ y).natAbs)
  let N : ℕ := max (2 * C + 1) (2 * M + 2 * C_H + 2)
  obtain ⟨α₀, htr₀, hn₀, hfilt⟩ :=
    exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card hdeg hneg hcls hHcard hadm N
  have hgt : 1 < (H.filter (fun y ↦ Nat.Prime (Algebra.norm ℤ (α₀ + y)).natAbs)).card :=
    lt_of_lt_of_le (by decide) hfilt
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hy₁H, hp₁⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨hy₂H, hp₂⟩ := Finset.mem_filter.mp hy₂
  obtain ⟨z₁, hz₁S, rfl⟩ := Finset.mem_image.mp hy₁H
  obtain ⟨z₂, hz₂S, rfl⟩ := Finset.mem_image.mp hy₂H
  have hz_ne : z₁ ≠ z₂ := fun heq ↦ hy_ne (congrArg Int.cast heq)
  let x₁ : ℤ := min z₁ z₂
  let x₂ : ℤ := max z₁ z₂
  have hx₁S : x₁ ∈ S := by
    rcases min_choice z₁ z₂ with hmin | hmin <;> simpa only [x₁, hmin]
  have hx₂S : x₂ ∈ S := by
    rcases max_choice z₁ z₂ with hmax | hmax <;> simpa only [x₂, hmax]
  have hx_lt : x₁ < x₂ := min_lt_max.mpr hz_ne
  let α : 𝓞 K := α₀ + (x₁ : 𝓞 K)
  let h : ℤ := x₂ - x₁
  have hα_shift : α + (h : 𝓞 K) = α₀ + (x₂ : 𝓞 K) := by
    dsimp only [α, h]
    push_cast
    ring
  let q₁ : ℕ := (Algebra.norm ℤ α).natAbs
  let q₂ : ℕ := (Algebra.norm ℤ (α + (h : 𝓞 K))).natAbs
  have hq₁_prime : q₁.Prime := by
    dsimp only [q₁, α]
    rcases min_choice z₁ z₂ with hmin | hmin <;> simpa only [x₁, hmin]
  have hq₂_prime : q₂.Prime := by
    dsimp only [q₂]
    rw [hα_shift]
    rcases max_choice z₁ z₂ with hmax | hmax <;> simpa only [x₂, hmax]
  have hq₁_cast : (q₁ : ℤ) = Algebra.norm ℤ α :=
    Int.natAbs_of_nonneg (norm_int_nonneg_of_discr_neg hdeg hneg α)
  have hq₂_cast : (q₂ : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 K)) :=
    Int.natAbs_of_nonneg (norm_int_nonneg_of_discr_neg hdeg hneg (α + (h : 𝓞 K)))
  have hx₁_abs : x₁.natAbs ≤ C := Finset.le_sup (f := Int.natAbs) hx₁S
  have hx₂_abs : x₂.natAbs ≤ C := Finset.le_sup (f := Int.natAbs) hx₂S
  have hN_tr : (2 * C + 1 : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α₀ := by
    have hle : 2 * C + 1 ≤ N := le_max_left _ _
    exact le_trans (by exact_mod_cast hle) htr₀
  have hdiff_norm : Algebra.norm ℤ (α + (h : 𝓞 K)) - Algebra.norm ℤ α =
      h * (Algebra.trace ℤ (𝓞 K) α₀ + x₁ + x₂) := by
    rw [hα_shift]
    dsimp only [α, h]
    rw [norm_int_add_intCast hdeg α₀ x₂, norm_int_add_intCast hdeg α₀ x₁]
    ring
  have htr_sum_pos : 0 < Algebra.trace ℤ (𝓞 K) α₀ + x₁ + x₂ := by omega
  have hh_pos : 0 < h := sub_pos.mpr hx_lt
  have hq_lt : q₁ < q₂ := by
    have hlt_int : (q₁ : ℤ) < (q₂ : ℤ) := by
      rw [hq₁_cast, hq₂_cast]
      linarith [mul_pos hh_pos htr_sum_pos]
    exact_mod_cast hlt_int
  have hh_le : h ≤ (D : ℤ) := (le_abs_self (x₂ - x₁)).trans (hdiam x₂ hx₂S x₁ hx₁S)
  have hmem : (q₁, q₂) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hq₁_prime, hq₂_prime, hq_lt, α, h, hh_pos, hh_le, hq₁_cast, hq₂_cast⟩
  have hq₁_le : q₁ ≤ M := Finset.le_sup (f := Prod.fst) hmem
  have hx₁H : (x₁ : 𝓞 K) ∈ H := Finset.mem_image_of_mem Int.cast hx₁S
  have hx₁_norm : (Algebra.norm ℤ (x₁ : 𝓞 K)).natAbs ≤ C_H :=
    Finset.le_sup (f := fun y : 𝓞 K ↦ (Algebra.norm ℤ y).natAbs) hx₁H
  have hpar := natAbs_norm_le_two_mul_add_two_mul_of_discr_neg hdeg hneg α₀ (x₁ : 𝓞 K)
  have hN_norm : 2 * M + 2 * C_H + 2 ≤ (Algebra.norm ℤ α₀).natAbs :=
    (le_max_right _ _).trans hn₀
  dsimp only [q₁, α] at hq₁_le
  omega

end Corollaries

end NumberField
