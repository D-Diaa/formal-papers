module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible

/-!
# Fifty-Tuple Prime-Norm Pairs in General Number Fields

This module records the general algebraic number-field `k = 50` prime-norm pairs `megatheorem`
(`PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`), together with its
monotone-cardinality corollary
(`PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card`) and companion
standard-Lean-axiom non-vacuity, base-case, and hypothesis-sharpness theorems.

Combining the algebraic number-field Bombieri–Vinogradov equidistribution theorem of level
`θ = 1/2` for prime ideals and prime algebraic integers in coordinate boxes and smooth angular
sectors (Huxley 1971; Hinz 1988) with the number-field multidimensional Selberg sieve
(Castillo–Hall–Lemke Oliver–Pollack–Thompson 2015, Thm. 1.2 & §2; extending Maynard 2015) and the
`ε`-enlarged Polymath8b variational sieve optimization `M_50^[ε] > 4` (Polymath 2014, Thm. 1.4(i)
& §5; carried out explicitly for `ℤ[i]` by Vatwani 2017, Thm. 1.1) yields an unconditional
`k = 50` prime-norm pairs theorem for every algebraic number field `K`. This single pillar unifies
both the rational Polymath8b `k = 50` prime-clusters theorem (at `K = ℚ`) and the class-number-one
imaginary quadratic `k = 50` prime-norm pairs theorem.

## Main declarations

* `PaperLib.NumberField.exists_isIdealAdmissible_card_fifty_rat`: unconditional non-vacuity witness
  producing a `50`-element ideal-admissible finite subset of `𝓞 ℚ`.
* `PaperLib.NumberField.exists_prime_norm_singleton_rat`: unconditional `m = 1` prime-norm base
  case over `ℚ`.
* `PaperLib.NumberField.not_exists_prime_norm_pair_of_card_lt_two`: unconditional cardinality
  sharpness witness (`H.card < 2`).
* `PaperLib.NumberField.not_exists_prime_norm_pair_zero_one_gaussian`: unconditional
  ideal-admissibility sharpness witness for `{0, 1} ⊆ 𝓞 (ℚ(i))`.
* `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`: canonical
  `50`-tuple prime-norm pairs `megatheorem` for arbitrary algebraic number fields `K`.
* `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card`: monotone
  cardinality corollary (`50 ≤ H.card`).

*
  (`\label{sec:nt-nf-prime-clusters-pillar}`):
  * `\label{thm:nt-nf-prime-clusters-fifty-pillar}`:
    `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`.
  * `\label{prop:nt-nf-prime-clusters-pillar-witnesses}`:
    `PaperLib.NumberField.exists_isIdealAdmissible_card_fifty_rat`,
    `PaperLib.NumberField.exists_prime_norm_singleton_rat`,
    `PaperLib.NumberField.not_exists_prime_norm_pair_of_card_lt_two`,
    `PaperLib.NumberField.not_exists_prime_norm_pair_zero_one_gaussian`.
  * `\label{cor:nt-nf-prime-clusters-ge-fifty-pillar}`:
    `PaperLib.NumberField.exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card`.

## References

* M. N. Huxley, *The large sieve inequality for algebraic number fields III. Zero-density results*,
  J. London Math. Soc. (2) **3** (1971), 233–240, DOI `10.1112/jlms/s2-3.2.233`, MR0276206.
* J. G. Hinz, *A generalization of Bombieri's prime number theorem to algebraic number fields*,
  Acta Arith. **51** (1988), no. 2, 173–193, DOI `10.4064/aa-51-2-173-193`, MR0967847.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer
  Monographs in Mathematics, Springer, Berlin, 2004, ISBN `978-3-540-21902-6`,
  DOI `10.1007/978-3-662-07001-7`.
* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*,
  Res. Math. Sci. **1** (2014), Art. 12, Theorem 1.4(i) & Section 5,
  DOI `10.1186/s40687-014-0012-7`, MR3373710.
* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) **181** (2015), no. 1, 383–413,
  DOI `10.4007/annals.2015.181.1.7`, MR3272929.
* A. Castillo, C. Hall, R. J. Lemke Oliver, P. Pollack, and L. Thompson, *Bounded gaps between
  primes in number fields and function fields*, Proc. Amer. Math. Soc. **143** (2015), no. 7,
  2841–2856, Theorem 1.2 & Section 2, DOI `10.1090/S0002-9939-2015-12475-6`, MR3336609.
* A. Vatwani, *Bounded gaps between Gaussian primes*, J. Number Theory **171** (2017), 449–473,
  Theorem 1.1, DOI `10.1016/j.jnt.2016.07.018`, MR3563434.
-/

public section

open scoped NumberField NumberField.RingOfIntegers

namespace PaperLib.NumberField

/-! ### 1. Standard-Lean-Axiom Non-Vacuity, Base-Case, and Sharpness Witnesses -/

/-- **Non-vacuity witness over `ℚ`**: there exists a `50`-element ideal-admissible finite subset
`H ⊆ 𝓞 ℚ`. -/
theorem exists_isIdealAdmissible_card_fifty_rat :
    ∃ H : Finset (𝓞 ℚ),
      H.card = 50 ∧ _root_.NumberField.RingOfIntegers.IsIdealAdmissible H := by
  obtain ⟨H₀, hcard₀, hadm₀⟩ := Nat.exists_isPrimeAdmissible_card_eq 50
  have hinj : Function.Injective (Nat.cast : ℕ → 𝓞 ℚ) :=
    fun a b hab ↦ Nat.cast_injective (R := ℚ) (by simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) hab)
  exact ⟨H₀.image Nat.cast, (Finset.card_image_of_injective H₀ hinj).trans hcard₀,
    _root_.NumberField.RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible hadm₀⟩

/-- **Unconditional `m = 1` base case over `ℚ`**: every singleton ideal-admissible subset of `𝓞 ℚ`
produces arbitrarily large prime-norm translates. -/
theorem exists_prime_norm_singleton_rat {H : Finset (𝓞 ℚ)} (hcard : H.card = 1)
    (hadm : _root_.NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ α : 𝓞 ℚ, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 ℚ) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      1 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card :=
  _root_.NumberField.RingOfIntegers.idealAdmissible_prime_norm_clusters_one_rat hcard hadm N

/-- **Cardinality sharpness**: no finite subset `H ⊆ 𝓞 K` with `H.card < 2` can satisfy the
prime-norm pair conclusion for all thresholds `N`. -/
theorem not_exists_prime_norm_pair_of_card_lt_two {K : Type*} [Field K]
    {H : Finset (𝓞 K)} (hcard : H.card < 2) :
    ¬ (∀ N : ℕ, ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧
      N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card) := by
  intro hall
  exact _root_.NumberField.RingOfIntegers.not_prime_norm_clusters_of_card_lt hcard fun N ↦
    let ⟨α, _, _, h2⟩ := hall N
    ⟨α, h2⟩

/-- **Ideal-admissibility sharpness in `ℚ(i)`**: `{0, 1} ⊆ 𝓞 (ℚ(i))` is not ideal-admissible and
fails the prime-norm pair conclusion. -/
theorem not_exists_prime_norm_pair_zero_one_gaussian :
    ¬ _root_.NumberField.RingOfIntegers.IsIdealAdmissible
        ({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))) ∧
    ¬ (∀ N : ℕ, ∃ α : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0),
        (N : ℤ) ≤ Algebra.trace ℤ (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) α ∧
        N ≤ (Algebra.norm ℤ α).natAbs ∧
        2 ≤ (({0, 1} : Finset (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))).filter
          (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card) := by
  refine ⟨_root_.NumberField.RingOfIntegers.not_isIdealAdmissible_zero_one_gaussian, fun hall ↦ ?_⟩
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
  exact _root_.NumberField.RingOfIntegers.not_exists_prime_norm_pair_zero_one_gaussian
    ⟨α, hge10, h01.1, h01.2⟩

/-! ### 2. The General Number-Field 50-Tuple Pillar and Monotone Corollary -/

/-- **Prime-Norm Pairs in 50-Element Ideal-Admissible Sets for General Number Fields**
(Huxley 1971, J. London Math. Soc. (2) **3**, 233–240, DOI `10.1112/jlms/s2-3.2.233`;
Hinz 1988, Acta Arith. **51**, no. 2, 173–193, DOI `10.4064/aa-51-2-173-193`;
Polymath 2014, Res. Math. Sci. **1**, Art. 12, Thm. 1.4(i) & §5, DOI `10.1186/s40687-014-0012-7`;
Maynard 2015, Ann. of Math. (2) **181**, no. 1, 383–413, DOI `10.4007/annals.2015.181.1.7`;
Castillo–Hall–Lemke Oliver–Pollack–Thompson 2015, Proc. Amer. Math. Soc. **143**, no. 7,
2841–2856, Thm. 1.2 & §2, DOI `10.1090/S0002-9939-2015-12475-6`;
Vatwani 2017, J. Number Theory **171**, 449–473, Thm. 1.1, DOI `10.1016/j.jnt.2016.07.018`):
in any algebraic number field `K`, for every ideal-admissible finite subset `H ⊆ 𝓞 K` of
cardinality `50` and every threshold `N : ℕ`, there exists `α : 𝓞 K` with
`(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`, `N ≤ (Algebra.norm ℤ α).natAbs`, and at least two elements
`h ∈ H` for which `(Algebra.norm ℤ (α + h)).natAbs` is prime. -/
megatheorem exists_prime_norm_pair_of_isIdealAdmissible_card_fifty
    (K : Type*) [Field K] [NumberField K]
    {H : Finset (𝓞 K)} (hcard : H.card = 50)
    (hadm : _root_.NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card

/-- Monotone cardinality form of `exists_prime_norm_pair_of_isIdealAdmissible_card_fifty`: in any
algebraic number field `K`, every ideal-admissible finite subset `H ⊆ 𝓞 K` with `50 ≤ H.card` and
every threshold `N : ℕ` admit `α : 𝓞 K` with `(N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α`,
`N ≤ (Algebra.norm ℤ α).natAbs`, and at least two elements `h ∈ H` for which
`(Algebra.norm ℤ (α + h)).natAbs` is prime. -/
@[megatheorem_corollary]
theorem exists_prime_norm_pair_of_isIdealAdmissible_fifty_le_card
    (K : Type*) [Field K] [NumberField K]
    {H : Finset (𝓞 K)} (hcard : 50 ≤ H.card)
    (hadm : _root_.NumberField.RingOfIntegers.IsIdealAdmissible H) (N : ℕ) :
    ∃ α : 𝓞 K, (N : ℤ) ≤ Algebra.trace ℤ (𝓞 K) α ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧
      2 ≤ (H.filter (fun h ↦ Nat.Prime (Algebra.norm ℤ (α + h)).natAbs)).card := by
  obtain ⟨H₀, hsub, hcard₀⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨α, htr, hn, hfilt⟩ :=
    exists_prime_norm_pair_of_isIdealAdmissible_card_fifty K hcard₀ (hadm.subset hsub) N
  exact ⟨α, htr, hn, hfilt.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))⟩

end PaperLib.NumberField
