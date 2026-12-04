/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.NumberTheory.DedekindDomain.Kummer.SelmerGroup
public import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
public import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.Norm
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import TauCeti.RingTheory.DedekindDomain.SInteger.Rank
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
public import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Galois-Étale Kummer Exact Sequence and S-Unit Cohomology Sandwich

For a number field `F`, a rational prime `ℓ`, and a prime-power exponent `n = ℓ ^ m`, let `S_ℓ`
be the finite set of height-one prime ideals of `𝓞 F` lying above `ℓ`. Inverting `ℓ` identifies
the ring of `S_ℓ`-integers `𝓞_{F, S_ℓ}` with `𝓞 F[1/ℓ]`, whose unit group `𝓞_{F, S_ℓ}ˣ` fits
into the Tate–Milne Kummer exact sequence on units
`1 ⟶ μ_{ℓ^m}(F) ⟶ 𝓞_{F, S_ℓ}ˣ ⟶ 𝓞_{F, S_ℓ}ˣ`
and into the étale Kummer cohomology sandwich
`0 ⟶ 𝓞_{F, S_ℓ}ˣ / (𝓞_{F, S_ℓ}ˣ)^{ℓ^m} ⟶ H¹_{et}(𝓞_{F, S_ℓ}, μ_{ℓ^m}) ⟶ Cl_{S_ℓ}(F)[ℓ^m] ⟶ 0`.

Here `H¹_{et}(𝓞_{F, S_ℓ}, μ_{ℓ^m})` is realized inside continuous Galois cohomology
`H¹(G_F, μ_{ℓ^m})` as the subgroup of Kummer classes unramified outside `S_ℓ`, proved independent
of the auxiliary local separable-closure embeddings `τ_v : F^s → F_v^s` whenever every prime
dividing `n` belongs to `S`. Combining the Kummer sandwich with Dirichlet's `S`-unit theorem
yields the exact mod-`ℓ^m` cardinality formula in terms of the Dirichlet `S_ℓ`-unit rank
`r₁ + r₂ + |S_ℓ| - 1`, the `ℓ^m`-th roots of unity `μ_{ℓ^m}(F)`, and `Cl_{S_ℓ}(F)[ℓ^m]`.

Concrete ground evaluations are proved over `ℚ[1/ℓ]` (both odd `ℓ` and dyadic `ℓ = 2`), over
`ℚ(i)[1/5]` (where `5 = (2 + i)(2 - i)` splits and `h = 1`), and over `ℚ(√-5)[1/3]` (where
`h = 2` obstructs unramified surjectivity at `S = ∅`, `n = 2`, while the non-principal split
primes above `3` trivialize `Cl_{S_3}` and restore Kummer surjectivity for all `3 ^ m`).

## Main definitions

* `primesAboveSet`: the set `S_ℓ` of height-one primes of a Dedekind domain `R` containing `ℓ`.
* `sEllIntegers`, `sEllUnits`: the `S_ℓ`-integer subalgebra `𝓞_{E, S_ℓ}` and `S_ℓ`-unit group.
* `sUnitRootsIncl`, `sUnitPowHom`: the root-of-unity inclusion and `n`-th power map on `S`-units.
* `sUnitModPow`, `sEllUnitModPow`: the additive mod-`n` `S`-unit quotient and its `ZMod n`-module.
* `etaleKummerH1`, `sEllEtaleKummerH1`: the étale Kummer group `H¹_{et}(𝓞_{F, S}, μ_n)`.
* `sClassTorsion`, `sEllClassTorsion`: the additive `n`-torsion subgroup `Cl_S(F)[n]`.
* `kummerUnitEmbed`, `kummerClassProj`: the boundary maps of the Kummer cohomology sandwich.
* `dirichletSUnitRank`, `dirichletSEllUnitRank`: Dirichlet `S`-unit rank `r₁ + r₂ + |S| - 1`.

## Main results

* `sUnitPowHom_eq_one_iff_mem_range`: exactness of `1 → μ_n(E) → 𝓞_{E, S}ˣ → 𝓞_{E, S}ˣ`.
* `etaleKummerH1_eq_unramifiedOutsideKummerCohomology`: local-global inertia identification.
* `kummerUnitEmbed_injective`, `exact_kummerUnitEmbed_kummerClassProj`,
  `kummerClassProj_surjective`: exactness of the Kummer cohomology sandwich at all three nodes.
* `natCard_sUnitModPow_eq`, `natCard_etaleKummerH1_eq`: Dirichlet mod-`n` cardinality formulas.
* `natCard_sEllEtaleKummerH1_rat_odd`, `natCard_sEllEtaleKummerH1_rat_two`,
  `natCard_sEllEtaleKummerH1_gaussian_five`, `natCard_sEllEtaleKummerH1_sqrtNegFive_three`:
  ground evaluations over `ℚ[1/ℓ]`, `ℚ(i)[1/5]`, and `ℚ(√-5)[1/3]`.
* `not_surjective_kummerUnitEmbed_sqrtNegFive_empty_two`, `not_finite_sUnitModPow_rat_univ`:
  drop-one-hypothesis sharpness counterexamples.

## References

* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series 33, Princeton University Press
  (1980), Chapter II, §2 and Chapter III, §4.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer (2008), Chapter VIII, §3.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.GaloisKummerExact

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace Polynomial QuadraticAlgebra
open TauCeti TauCeti.ContCohomology
open scoped NumberField nonZeroDivisors

/-! ## Section 1: Prime-Above Loci, S-Integers, and S-Units -/

section PrimeAboveLocus

/-- The set `S_ℓ` of height-one prime ideals of a commutative ring `R` that contain `(ℓ : R)`. -/
@[expose]
def primesAboveSet (R : Type*) [CommRing R] (ℓ : ℕ) :
    Set (HeightOneSpectrum R) :=
  {v : HeightOneSpectrum R | (ℓ : R) ∈ v.asIdeal}

/-- Membership in `primesAboveSet R ℓ` means `(ℓ : R)` lies in the underlying prime ideal. -/
theorem mem_primesAboveSet_iff {R : Type*} [CommRing R] {ℓ : ℕ}
    {v : HeightOneSpectrum R} :
    v ∈ primesAboveSet R ℓ ↔ (ℓ : R) ∈ v.asIdeal :=
  Iff.rfl
/-- At `ℓ = 1`, no prime ideal contains `1`, so `primesAboveSet R 1` is empty. -/
@[simp]
theorem primesAboveSet_one_eq_empty (R : Type*) [CommRing R] :
    primesAboveSet R 1 = ∅ := by
  ext v
  simp only [mem_primesAboveSet_iff, Nat.cast_one, Set.mem_empty_iff_false, iff_false]
  intro h1
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1)
/-- Divisibility `a ∣ b` induces the inclusion `primesAboveSet R a ⊆ primesAboveSet R b`. -/
theorem primesAboveSet_mono_dvd {R : Type*} [CommRing R] {a b : ℕ}
    (hab : a ∣ b) :
    primesAboveSet R a ⊆ primesAboveSet R b := by
  rcases hab with ⟨c, rfl⟩
  intro v hv
  rw [mem_primesAboveSet_iff, Nat.cast_mul]
  exact Ideal.mul_mem_right (c : R) v.asIdeal hv
/-- Primality of height-one ideals splits `primesAboveSet R (a * b)` as a union. -/
theorem primesAboveSet_mul (R : Type*) [CommRing R] (a b : ℕ) :
    primesAboveSet R (a * b) = primesAboveSet R a ∪ primesAboveSet R b := by
  ext v
  simp only [mem_primesAboveSet_iff, Set.mem_union, Nat.cast_mul]
  exact v.isPrime.mul_mem_iff_mem_or_mem
/-- Raising `ℓ` to any positive exponent `m ≥ 1` preserves `primesAboveSet R (ℓ ^ m) = S_ℓ`. -/
theorem primesAboveSet_pow (R : Type*) [CommRing R] (ℓ : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    primesAboveSet R (ℓ ^ m) = primesAboveSet R ℓ := by
  ext v
  simp only [mem_primesAboveSet_iff, Nat.cast_pow]
  exact ⟨v.isPrime.mem_of_pow_mem m, fun h ↦
    Ideal.pow_mem_of_mem v.asIdeal h m (Nat.pos_of_ne_zero hm)⟩
/-- Coprime natural numbers have disjoint prime-above loci in every commutative ring. -/
theorem disjoint_primesAboveSet_of_coprime (R : Type*) [CommRing R]
    {a b : ℕ} (hab : Nat.Coprime a b) :
    Disjoint (primesAboveSet R a) (primesAboveSet R b) := by
  rw [Set.disjoint_left]
  intro v hva hvb
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hbez
  have hmem : ((a : R) * (Nat.gcdA a b : ℤ) + (b : R) * (Nat.gcdB a b : ℤ)) ∈ v.asIdeal := by
    refine Ideal.add_mem v.asIdeal ?_ ?_
    · exact Ideal.mul_mem_right ((Nat.gcdA a b : ℤ) : R) v.asIdeal hva
    · exact Ideal.mul_mem_right ((Nat.gcdB a b : ℤ) : R) v.asIdeal hvb
  have hcast : (1 : R) = (a : R) * (Nat.gcdA a b : ℤ) + (b : R) * (Nat.gcdB a b : ℤ) := by
    rw [Nat.cast_one] at hbez
    have hz := congrArg (Int.cast (R := R)) hbez
    simpa only [Int.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_mul] using hz
  rw [← hcast] at hmem
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr hmem)
/-- Every prime outside `primesAboveSet R ℓ` avoids `(ℓ ^ m : R)` for all `m : ℕ`. -/
theorem natCast_pow_notMem_of_notMem_primesAboveSet {R : Type*} [CommRing R]
    {ℓ : ℕ} (m : ℕ) {v : HeightOneSpectrum R}
    (hv : v ∉ primesAboveSet R ℓ) :
    ((ℓ ^ m : ℕ) : R) ∉ v.asIdeal := by
  rcases eq_or_ne m 0 with rfl | _
  · rw [pow_zero, Nat.cast_one]
    intro h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1)
  · rw [Nat.cast_pow]
    intro hpow
    exact hv (v.isPrime.mem_of_pow_mem m hpow)
/-- Over a number field `E`, the set `S_ℓ` of primes above a nonzero `ℓ` is finite. -/
theorem finite_primesAboveSet (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ] :
    (primesAboveSet (𝓞 E) ℓ).Finite := by
  have hne : (ℓ : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  refine (HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := 𝓞 E) hne).subset ?_
  intro v hv
  exact ne_of_lt ((v.valuation_lt_one_iff_mem (K := E) (ℓ : 𝓞 E)).mpr hv)
/-- Finiteness typeclass instance for `primesAboveSet (𝓞 E) ℓ` when `ℓ ≠ 0`. -/
instance instFinitePrimesAboveSet (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ] :
    Finite (primesAboveSet (𝓞 E) ℓ) :=
  (finite_primesAboveSet E ℓ).to_subtype
/-- Canonical bijection between `primesAboveSet (𝓞 E) p` and `(pℤ).primesOver (𝓞 E)` for a
rational prime `p`. -/
@[expose]
def primesAboveSetEquivPrimesOver (E : Type*) [Field E] [NumberField E] (p : ℕ)
    [Fact p.Prime] :
    primesAboveSet (𝓞 E) p ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 E) where
  toFun v := ⟨v.1.asIdeal, v.1.isPrime, ⟨by
    have hp : Ideal.IsMaximal (Ideal.span {(p : ℤ)}) :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible
    refine hp.eq_of_le ?_ ?_
    · intro htop
      have h1 : (1 : ℤ) ∈ v.1.asIdeal.under ℤ := htop ▸ Submodule.mem_top
      have h1E : (1 : 𝓞 E) ∈ v.1.asIdeal := by
        simpa only [map_one] using Ideal.mem_comap.mp h1
      exact v.1.isPrime.ne_top ((Ideal.eq_top_iff_one v.1.asIdeal).mpr h1E)
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact v.2⟩⟩
  invFun P := ⟨⟨P.1, P.2.1, fun hbot ↦ by
    have hover : Ideal.span {(p : ℤ)} = P.1.under ℤ := P.2.2.over
    have hp0 : (p : ℤ) ∈ P.1.under ℤ := hover ▸ Ideal.mem_span_singleton_self (p : ℤ)
    have hpE : (p : 𝓞 E) ∈ P.1 := by
      simpa only [map_natCast] using Ideal.mem_comap.mp hp0
    rw [hbot, Ideal.mem_bot] at hpE
    exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp hpE)⟩, by
    have hover : Ideal.span {(p : ℤ)} = P.1.under ℤ := P.2.2.over
    have hp0 : (p : ℤ) ∈ P.1.under ℤ := hover ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [mem_primesAboveSet_iff, map_natCast] using Ideal.mem_comap.mp hp0⟩
  left_inv v := Subtype.ext (HeightOneSpectrum.ext rfl)
  right_inv P := Subtype.ext rfl
/-- The cardinality of `primesAboveSet (𝓞 E) p` equals the `ncard` of primes of `𝓞 E` lying
over `(pℤ)`. -/
theorem natCard_primesAboveSet_eq_ncard_primesOver (E : Type*) [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (primesAboveSet (𝓞 E) p) =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard := by
  rw [Set.ncard_def]
  exact Nat.card_congr (primesAboveSetEquivPrimesOver E p)
/-- The `𝓞 E`-subalgebra `𝓞_{E, S_ℓ}` of `S_ℓ`-integers of a number field `E`. -/
@[expose]
def sEllIntegers (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) : Subalgebra (𝓞 E) E :=
  (primesAboveSet (𝓞 E) ℓ).integer E
/-- The subgroup `𝓞_{E, S_ℓ}ˣ` of `S_ℓ`-units inside `Eˣ`. -/
@[expose]
def sEllUnits (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) : Subgroup Eˣ :=
  (primesAboveSet (𝓞 E) ℓ).unit E
/-- A nonzero natural number `ℓ` defines an `S_ℓ`-unit in `Eˣ` because every prime outside
`S_ℓ` assigns valuation `1` to `ℓ`. -/
theorem unitsMk0_mem_sEllUnits (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ] :
    Units.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) ∈ sEllUnits E ℓ := by
  rw [sEllUnits, Set.mem_unit_iff]
  intro v hv
  have hle : v.valuation E (algebraMap (𝓞 E) E (ℓ : 𝓞 E)) ≤ 1 := v.valuation_le_one (ℓ : 𝓞 E)
  have hnotlt : ¬ v.valuation E (algebraMap (𝓞 E) E (ℓ : 𝓞 E)) < 1 := by
    rw [v.valuation_lt_one_iff_mem]
    exact hv
  simpa only [map_natCast, Units.val_mk0] using le_antisymm hle (not_lt.mp hnotlt)
/-- Canonical producer of `(ℓ : E)` as an element of the `S_ℓ`-unit group `sEllUnits E ℓ`. -/
@[expose]
def ellAsSEllUnit (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ] :
    sEllUnits E ℓ :=
  ⟨Units.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)), unitsMk0_mem_sEllUnits E ℓ⟩
/-- The underlying field element of `ellAsSEllUnit E ℓ` is `(ℓ : E)`. -/
@[simp]
theorem coe_ellAsSEllUnit (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ] :
    (((ellAsSEllUnit E ℓ : sEllUnits E ℓ) : Eˣ) : E) = (ℓ : E) :=
  rfl
/-- Every nonzero `ℓ` becomes invertible in the `S_ℓ`-integer ring `sEllIntegers E ℓ`. -/
theorem isUnit_natCast_sEllIntegers (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [NeZero ℓ] :
    IsUnit (ℓ : sEllIntegers E ℓ) := by
  let u : (sEllIntegers E ℓ)ˣ :=
    Set.unitEquivUnitsInteger (primesAboveSet (𝓞 E) ℓ) E (ellAsSEllUnit E ℓ)
  refine ⟨u, Subtype.ext ?_⟩
  have hu : ((u : sEllIntegers E ℓ) : E) = (((ellAsSEllUnit E ℓ : sEllUnits E ℓ) : Eˣ) : E) :=
    Set.val_unitEquivUnitsInteger_apply_coe (primesAboveSet (𝓞 E) ℓ) E (ellAsSEllUnit E ℓ)
  change ((u : sEllIntegers E ℓ) : E) = ((ℓ : sEllIntegers E ℓ) : E)
  rw [hu, coe_ellAsSEllUnit]
  exact (map_natCast (sEllIntegers E ℓ).val ℓ).symm
end PrimeAboveLocus

/-! ## Section 2: Tate–Milne S-Ramified Kummer Exact Sequence on Units -/

section UnitKummerSequence

/-- Canonical inclusion `μ_n(E) →* 𝓞_{E, S}ˣ` of the `n`-th roots of unity into `S`-units. -/
@[expose]
def sUnitRootsIncl {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) [NeZero n] :
    rootsOfUnity n E →* S.unit E :=
  Subgroup.inclusion (Set.rootsOfUnity_le_unit S E n)
/-- Evaluating `sUnitRootsIncl` in `Eˣ` recovers the underlying root of unity. -/
@[simp]
theorem coe_sUnitRootsIncl {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) [NeZero n] (ζ : rootsOfUnity n E) :
    (sUnitRootsIncl S E n ζ : Eˣ) = (ζ : Eˣ) :=
  rfl
/-- The `n`-th power endomorphism `x ↦ x ^ n` on the `S`-unit group `S.unit E`. -/
@[expose]
def sUnitPowHom {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) :
    S.unit E →* S.unit E :=
  powMonoidHom n
/-- Applying `sUnitPowHom S E n` raises an `S`-unit to its `n`-th power. -/
@[simp]
theorem sUnitPowHom_apply {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) (u : S.unit E) :
    sUnitPowHom S E n u = u ^ n :=
  rfl
/-- Left exactness of the Tate–Milne unit Kummer sequence: `μ_n(E) →* 𝓞_{E, S}ˣ` is injective. -/
theorem sUnitRootsIncl_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) [NeZero n] :
    Function.Injective (sUnitRootsIncl S E n) := by
  intro ζ₁ ζ₂ h
  apply Subtype.ext
  exact congrArg (fun u : S.unit E ↦ (u : Eˣ)) h
/-- Kernel identification for the Tate–Milne unit Kummer sequence: the kernel of `x ↦ x ^ n`
on `𝓞_{E, S}ˣ` equals the image of `μ_n(E)`. -/
theorem ker_sUnitPowHom_eq_range {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) [NeZero n] :
    (sUnitPowHom S E n).ker = (sUnitRootsIncl S E n).range := by
  ext u
  rw [sUnitPowHom, Set.ker_powMonoidHom_unit, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  refine ⟨fun hu ↦ ⟨⟨(u : Eˣ), hu⟩, Subtype.ext rfl⟩, ?_⟩
  rintro ⟨ζ, rfl⟩
  exact ζ.2
/-- Pointwise exactness of the Tate–Milne unit Kummer sequence
`1 → μ_n(E) → 𝓞_{E, S}ˣ → 𝓞_{E, S}ˣ`: `u ^ n = 1` holds if and only if `u` lies in `μ_n(E)`. -/
theorem sUnitPowHom_eq_one_iff_mem_range {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) [NeZero n] (u : S.unit E) :
    sUnitPowHom S E n u = 1 ↔ u ∈ Set.range (sUnitRootsIncl S E n) := by
  rw [← MonoidHom.mem_ker, ker_sUnitPowHom_eq_range, MonoidHom.mem_range]
  exact Iff.rfl
/-- Saturated `S_ℓ`-unit purity: for `m : ℕ` and nonzero `ℓ`, an element `x ∈ Eˣ` satisfies
`x ^ (ℓ ^ m) ∈ 𝓞_{E, S_ℓ}ˣ` if and only if `x ∈ 𝓞_{E, S_ℓ}ˣ`. -/
theorem pow_mem_sEllUnits_iff (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [NeZero ℓ]
    (m : ℕ) {x : Eˣ} :
    x ^ (ℓ ^ m) ∈ sEllUnits E ℓ ↔ x ∈ sEllUnits E ℓ :=
  Set.pow_mem_unit_iff (primesAboveSet (𝓞 E) ℓ) E (pow_ne_zero m (NeZero.ne ℓ))
/-- Additive Kummer quotient `𝓞_{E, S}ˣ / (𝓞_{E, S}ˣ)^n` of `S`-units modulo `n`-th powers. -/
@[expose]
def sUnitModPow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) : Type _ :=
  Additive (S.unit E ⧸ (sUnitPowHom S E n).range)
instance instAddCommGroupSUnitModPow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) :
    AddCommGroup (sUnitModPow S E n) := by
  delta sUnitModPow
  infer_instance
/-- Specialized additive quotient `𝓞_{E, S_ℓ}ˣ / (𝓞_{E, S_ℓ}ˣ)^{ℓ^m}` at prime-power level. -/
@[expose]
def sEllUnitModPow (E : Type*) [Field E] [NumberField E] (ℓ m : ℕ) : Type _ :=
  sUnitModPow (primesAboveSet (𝓞 E) ℓ) E (ℓ ^ m)
instance instAddCommGroupSEllUnitModPow (E : Type*) [Field E] [NumberField E] (ℓ m : ℕ) :
    AddCommGroup (sEllUnitModPow E ℓ m) := by
  delta sEllUnitModPow
  infer_instance
/-- Quotient homomorphism sending an `S`-unit `u ∈ 𝓞_{E, S}ˣ` to its class in
`sUnitModPow S E n`. -/
@[expose]
def mkSUnitModPow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) :
    Additive (S.unit E) →+ sUnitModPow S E n :=
  (QuotientGroup.mk' (sUnitPowHom S E n).range).toAdditive
/-- The quotient map `mkSUnitModPow` onto `sUnitModPow S E n` is surjective. -/
theorem mkSUnitModPow_surjective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) :
    Function.Surjective (mkSUnitModPow S E n) := by
  intro x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  exact ⟨Additive.ofMul u, Additive.toMul.injective hu⟩
/-- An `S`-unit maps to `0` in `sUnitModPow S E n` if and only if it is an `n`-th power in
`𝓞_{E, S}ˣ`. -/
theorem mkSUnitModPow_eq_zero_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) (u : S.unit E) :
    mkSUnitModPow S E n (Additive.ofMul u) = 0 ↔ ∃ v : S.unit E, v ^ n = u := by
  constructor
  · intro h
    have h1 : (QuotientGroup.mk u : S.unit E ⧸ (sUnitPowHom S E n).range) = 1 :=
      congrArg Additive.toMul h
    exact (QuotientGroup.eq_one_iff u).mp h1
  · rintro ⟨v, hv⟩
    apply Additive.toMul.injective
    exact (QuotientGroup.eq_one_iff u).mpr ⟨v, hv⟩
/-- Every element of `sUnitModPow S E n` is annihilated by `n`. -/
@[simp]
theorem nsmul_sUnitModPow_eq_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) (x : sUnitModPow S E n) :
    n • x = 0 := by
  obtain ⟨u, rfl⟩ := mkSUnitModPow_surjective S E n x
  rw [← map_nsmul]
  have hpow : n • u = Additive.ofMul ((Additive.toMul u) ^ n) := by
    rw [ofMul_pow, ofMul_toMul]
  rw [hpow, mkSUnitModPow_eq_zero_iff]
  exact ⟨Additive.toMul u, rfl⟩
/-- Canonical `ZMod n`-module structure on `sUnitModPow S E n`. -/
instance instModuleZModSUnitModPow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (n : ℕ) :
    Module (ZMod n) (sUnitModPow S E n) :=
  AddCommGroup.zmodModule (nsmul_sUnitModPow_eq_zero S E n)
/-- Tower reduction homomorphism `sUnitModPow S E d →+ sUnitModPow S E m` when `m ∣ d`. -/
@[expose]
def sUnitModPowReduce {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    {m d : ℕ} (hmd : m ∣ d) :
    sUnitModPow S E d →+ sUnitModPow S E m :=
  (QuotientGroup.map (sUnitPowHom S E d).range (sUnitPowHom S E m).range
    (MonoidHom.id (S.unit E))
    (by
      rcases hmd with ⟨k, rfl⟩
      rintro _ ⟨u, rfl⟩
      refine ⟨u ^ k, ?_⟩
      simp only [MonoidHom.id_apply, sUnitPowHom_apply, pow_mul, mul_comm m k])).toAdditive
/-- Compatibility of `sUnitModPowReduce` with the quotient constructor `mkSUnitModPow`. -/
@[simp]
theorem sUnitModPowReduce_mk {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    {m d : ℕ} (hmd : m ∣ d) (u : Additive (S.unit E)) :
    sUnitModPowReduce S E hmd (mkSUnitModPow S E d u) = mkSUnitModPow S E m u :=
  rfl
/-- Tower reduction `sUnitModPow S E d →+ sUnitModPow S E m` is surjective for every `m ∣ d`. -/
theorem sUnitModPowReduce_surjective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    {m d : ℕ} (hmd : m ∣ d) :
    Function.Surjective (sUnitModPowReduce S E hmd) := by
  intro y
  obtain ⟨u, rfl⟩ := mkSUnitModPow_surjective S E m y
  exact ⟨mkSUnitModPow S E d u, sUnitModPowReduce_mk S E hmd u⟩
/-- Functorial map `sUnitModPow S E n →+ sUnitModPow T E n` induced by `S ⊆ T`. -/
@[expose]
def sUnitModPowMapSet {R : Type*} [CommRing R] [IsDedekindDomain R]
    {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T)
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (n : ℕ) :
    sUnitModPow S E n →+ sUnitModPow T E n :=
  (QuotientGroup.map (sUnitPowHom S E n).range (sUnitPowHom T E n).range
    (Subgroup.inclusion (Set.unit_mono E hST))
    (by
      rintro _ ⟨u, rfl⟩
      exact ⟨Subgroup.inclusion (Set.unit_mono E hST) u, rfl⟩)).toAdditive
/-- Enlarging `S ⊆ T` injects `sUnitModPow S E n` into `sUnitModPow T E n` by radical purity. -/
theorem sUnitModPowMapSet_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T)
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (n : ℕ) :
    Function.Injective (sUnitModPowMapSet hST E n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, rfl⟩ := mkSUnitModPow_surjective S E n x
  have hx' : mkSUnitModPow T E n
      (Additive.ofMul (Subgroup.inclusion (Set.unit_mono E hST) (Additive.toMul u))) = 0 := hx
  rw [mkSUnitModPow_eq_zero_iff] at hx'
  obtain ⟨v, hv⟩ := hx'
  have hmem : ((Additive.toMul u : S.unit E) : Eˣ) ∈
      (powMonoidHom n : Eˣ →* Eˣ).range :=
    ⟨(v : Eˣ), congrArg (fun w : T.unit E ↦ (w : Eˣ)) hv⟩
  have hsub : Additive.toMul u ∈ (powMonoidHom n : Eˣ →* Eˣ).range.subgroupOf (S.unit E) := hmem
  rw [Set.range_powMonoidHom_subgroupOf_unit] at hsub
  obtain ⟨w, hw⟩ := hsub
  rw [← ofMul_toMul u, mkSUnitModPow_eq_zero_iff]
  exact ⟨w, hw⟩
end UnitKummerSequence

/-! ## Section 3: Étale Kummer H¹ and the Kummer Cohomology Sandwich -/

section KummerCohomologySandwich

/-- Additive Kummer isomorphism `(Fˣ ⧸ (Fˣ)^n) ≃+ H¹(G_F, μ_n)` transporting `TauCeti.kummerIso`
across `powerSubgroup_eq_range_powMonoidHom`. -/
@[expose]
def fieldModPowAddEquivH1 (F : Type*) [Field F] (n : ℕ) (hn : IsUnit (n : F)) :
    Additive (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ≃+
      H1 (AbsoluteGaloisGroup F) (KummerCoeff F n) :=
  ((QuotientGroup.quotientMulEquivOfEq
    (powerSubgroup_eq_range_powMonoidHom Fˣ n).symm).trans
      (kummerIso F n hn)).toAdditive
/-- Evaluating `fieldModPowAddEquivH1` on `a ∈ Fˣ` yields `(kummerMap F n hn a).toAdd`. -/
@[simp]
theorem fieldModPowAddEquivH1_mk (F : Type*) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a : Fˣ) :
    fieldModPowAddEquivH1 F n hn (Additive.ofMul (QuotientGroup.mk a)) =
      (kummerMap F n hn a).toAdd := by
  change Multiplicative.toAdd (kummerIso F n hn
    (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Fˣ n).symm
      (QuotientGroup.mk a))) = Multiplicative.toAdd (kummerMap F n hn a)
  rw [QuotientGroup.quotientMulEquivOfEq_mk, kummerIso_apply, kummerClassMap_mk]
/-- The étale Kummer cohomology subgroup `H¹_{et}(𝓞_{F, S}, μ_n)` inside `H¹(G_F, μ_n)`,
defined as the Kummer image of the Selmer subgroup `F(S, n)`. -/
@[expose]
def etaleKummerH1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    AddSubgroup (H1 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :=
  (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)).toAddSubgroup.map
    (fieldModPowAddEquivH1 F n hn).toAddMonoidHom
/-- Specialized étale Kummer cohomology subgroup `H¹_{et}(𝓞_{F, S_ℓ}, μ_{ℓ^m})` over a number
field `F`. -/
@[expose]
def sEllEtaleKummerH1 (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ) [NeZero ℓ] :
    AddSubgroup (H1 (AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ m))) :=
  etaleKummerH1 F (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m)
    (IsUnit.mk0 ((ℓ ^ m : ℕ) : F) (Nat.cast_ne_zero.mpr (pow_ne_zero m (NeZero.ne ℓ))))
/-- Canonical additive equivalence `F(S, n) ≃+ H¹_{et}(𝓞_{F, S}, μ_n)`. -/
@[expose]
def selmerAddEquivEtaleKummerH1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)) ≃+ etaleKummerH1 F S n hn :=
  let φ : Additive (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) →+
      H1 (AbsoluteGaloisGroup F) (KummerCoeff F n) := (fieldModPowAddEquivH1 F n hn).toAddMonoidHom
  AddSubgroup.equivMapOfInjective (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)).toAddSubgroup
    φ (fun _ _ (h : φ _ = φ _) ↦ (fieldModPowAddEquivH1 F n hn).injective h)
/-- Monotonicity of `etaleKummerH1 F S n hn` with respect to `S ⊆ T`. -/
theorem etaleKummerH1_mono (F : Type*) [Field F] [NumberField F]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) (n : ℕ) (hn : IsUnit (n : F)) :
    etaleKummerH1 F S n hn ≤ etaleKummerH1 F T n hn := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  intro v hvT
  exact hx v (fun hvS ↦ hvT (hST hvS))
/-- Local-global inertia identification: whenever every prime outside `S` does not divide `n`,
`etaleKummerH1 F S n hn` coincides with `unramifiedOutsideKummerCohomology τ S n` for EVERY
choice of local closure embeddings `τ`. -/
theorem etaleKummerH1_eq_unramifiedOutsideKummerCohomology (F : Type*) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F))
    (hS : ∀ v ∉ S, (n : 𝓞 F) ∉ v.asIdeal)
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    etaleKummerH1 F S n hn = unramifiedOutsideKummerCohomology τ S n := by
  ext c
  rw [etaleKummerH1, AddSubgroup.mem_map, mem_unramifiedOutsideKummerCohomology_iff_exists hn hS]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    have hx' : (QuotientGroup.mk a : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ∈
        selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n) := by
      rw [ha]
      exact hx
    refine ⟨a, hx', ?_⟩
    have hmk : x = Additive.ofMul (QuotientGroup.mk a) := Additive.toMul.injective ha.symm
    rw [hmk, AddEquiv.coe_toAddMonoidHom, fieldModPowAddEquivH1_mk]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Additive.ofMul (QuotientGroup.mk a), ha, fieldModPowAddEquivH1_mk F n hn a⟩
/-- Embedding-independence of `unramifiedOutsideKummerCohomology τ S n` when `S` contains all
primes dividing `n`. -/
theorem unramifiedOutsideKummerCohomology_congr_embeddings (F : Type*) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F))
    (hS : ∀ v ∉ S, (n : 𝓞 F) ∉ v.asIdeal)
    (τ₁ τ₂ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    unramifiedOutsideKummerCohomology τ₁ S n = unramifiedOutsideKummerCohomology τ₂ S n := by
  rw [← etaleKummerH1_eq_unramifiedOutsideKummerCohomology F S n hn hS τ₁,
    ← etaleKummerH1_eq_unramifiedOutsideKummerCohomology F S n hn hS τ₂]
/-- Prime-power specialization: `sEllEtaleKummerH1 F ℓ m` equals the Galois cohomology subgroup
unramified outside `S_ℓ` for every choice of local embeddings `τ`. -/
theorem sEllEtaleKummerH1_eq_unramifiedOutside (F : Type*) [Field F] [NumberField F]
    (ℓ m : ℕ) [NeZero ℓ]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    sEllEtaleKummerH1 F ℓ m =
      unramifiedOutsideKummerCohomology τ (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m) :=
  etaleKummerH1_eq_unramifiedOutsideKummerCohomology F (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m)
    (IsUnit.mk0 ((ℓ ^ m : ℕ) : F) (Nat.cast_ne_zero.mpr (pow_ne_zero m (NeZero.ne ℓ))))
    (fun _ hv ↦ natCast_pow_notMem_of_notMem_primesAboveSet m hv) τ
/-- Additive `n`-torsion subgroup `Cl_S(F)[n]` of the `S`-ideal class group. -/
@[expose]
def sClassTorsion (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) : Type _ :=
  Additive (powMonoidHom n : ClassGroup (S.integer F) →* ClassGroup (S.integer F)).ker
instance instAddCommGroupSClassTorsion (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    AddCommGroup (sClassTorsion F S n) := by
  delta sClassTorsion
  infer_instance
instance instFiniteSClassTorsion (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Finite (sClassTorsion F S n) := by
  delta sClassTorsion
  infer_instance
/-- Specialized `ℓ^m`-torsion subgroup `Cl_{S_ℓ}(F)[ℓ^m]` of the `S_ℓ`-class group. -/
@[expose]
def sEllClassTorsion (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ) : Type _ :=
  sClassTorsion F (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m)
instance instAddCommGroupSEllClassTorsion (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ) :
    AddCommGroup (sEllClassTorsion F ℓ m) := by
  delta sEllClassTorsion
  infer_instance
/-- Every element of `sClassTorsion F S n` is annihilated by `n`. -/
@[simp]
theorem nsmul_sClassTorsion_eq_zero (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (c : sClassTorsion F S n) :
    n • c = 0 := by
  let c' : Additive (powMonoidHom n : ClassGroup (S.integer F) →* _).ker := c
  change n • c' = (0 : Additive (powMonoidHom n : ClassGroup (S.integer F) →* _).ker)
  apply Additive.toMul.injective
  apply Subtype.ext
  change (c'.toMul : ClassGroup (S.integer F)) ^ n = 1
  exact MonoidHom.mem_ker.mp c'.toMul.2
/-- Canonical `ZMod n`-module structure on `sClassTorsion F S n`. -/
instance instModuleZModSClassTorsion (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Module (ZMod n) (sClassTorsion F S n) :=
  AddCommGroup.zmodModule (nsmul_sClassTorsion_eq_zero F S n)
/-- Every element of `etaleKummerH1 F S n hn` is annihilated by `n`. -/
@[simp]
theorem nsmul_etaleKummerH1_eq_zero (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F))
    (c : etaleKummerH1 F S n hn) :
    n • c = 0 := by
  obtain ⟨x, rfl⟩ := (selmerAddEquivEtaleKummerH1 F S n hn).surjective c
  rw [← map_nsmul]
  suffices hx : n • x = 0 by rw [hx, map_zero]
  apply Additive.toMul.injective
  apply Subtype.ext
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((Additive.toMul x).1)
  change ((Additive.toMul x).1) ^ n = 1
  rw [← ha, ← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff (a ^ n)).mpr ⟨a, rfl⟩
/-- Canonical `ZMod n`-module structure on `etaleKummerH1 F S n hn`. -/
instance instModuleZModEtaleKummerH1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    Module (ZMod n) (etaleKummerH1 F S n hn) :=
  AddCommGroup.zmodModule (nsmul_etaleKummerH1_eq_zero F S n hn)
/-- Left Kummer sandwich map `𝓞_{F, S}ˣ / (𝓞_{F, S}ˣ)^n →+ H¹_{et}(𝓞_{F, S}, μ_n)`. -/
@[expose]
def kummerUnitEmbed (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    sUnitModPow S F n →+ etaleKummerH1 F S n hn :=
  (selmerAddEquivEtaleKummerH1 F S n hn).toAddMonoidHom.comp
    (selmerGroup.fromSUnitLift F S n).toAdditive
/-- Right Kummer sandwich map `H¹_{et}(𝓞_{F, S}, μ_n) →+ Cl_S(F)[n]` when `n ≠ 0`. -/
@[expose]
def kummerClassProj (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    etaleKummerH1 F S n hn →+ sClassTorsion F S n :=
  ((Subgroup.inclusion (le_of_eq (selmerGroup.range_toClassGroup F S n))).comp
    (selmerGroup.toClassGroup F S n).rangeRestrict).toAdditive.comp
      (selmerAddEquivEtaleKummerH1 F S n hn).symm.toAddMonoidHom
/-- Left exactness of the Kummer cohomology sandwich: `kummerUnitEmbed` is injective. -/
theorem kummerUnitEmbed_injective (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    Function.Injective (kummerUnitEmbed F S n hn) := by
  intro x y hxy
  have h1 := (selmerAddEquivEtaleKummerH1 F S n hn).injective hxy
  exact Additive.toMul.injective
    (selmerGroup.fromSUnitLift_injective F S n (congrArg Additive.toMul h1))
/-- Kernel-image identity in the middle of the Kummer cohomology sandwich:
`ker(kummerClassProj) = range(kummerUnitEmbed)`. -/
theorem ker_kummerClassProj_eq_range (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    (kummerClassProj F S n hn).ker = (kummerUnitEmbed F S n hn).range := by
  ext c
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hc
    let s := Additive.toMul ((selmerAddEquivEtaleKummerH1 F S n hn).symm c)
    have hto : selmerGroup.toClassGroup F S n s = 1 :=
      congrArg (fun z : Additive (powMonoidHom n : ClassGroup (S.integer F) →* _).ker ↦
        (z.toMul : ClassGroup (S.integer F))) hc
    have hmem : s ∈ (selmerGroup.fromSUnitLift F S n).range := by
      rw [selmerGroup.range_fromSUnitLift, ← selmerGroup.ker_toClassGroup]
      exact hto
    obtain ⟨q, hq⟩ := hmem
    refine ⟨Additive.ofMul q, ?_⟩
    have hsq : (selmerGroup.fromSUnitLift F S n).toAdditive (Additive.ofMul q) =
        (selmerAddEquivEtaleKummerH1 F S n hn).symm c := Additive.toMul.injective hq
    change selmerAddEquivEtaleKummerH1 F S n hn
      ((selmerGroup.fromSUnitLift F S n).toAdditive (Additive.ofMul q)) = c
    rw [hsq, AddEquiv.apply_symm_apply]
  · rintro ⟨q, rfl⟩
    have hker : selmerGroup.fromSUnitLift F S n (Additive.toMul q) ∈
        (selmerGroup.toClassGroup F S n).ker := by
      rw [selmerGroup.ker_toClassGroup, ← selmerGroup.range_fromSUnitLift]
      exact ⟨Additive.toMul q, rfl⟩
    have heq : (selmerAddEquivEtaleKummerH1 F S n hn).symm
        (kummerUnitEmbed F S n hn q) =
          (selmerGroup.fromSUnitLift F S n).toAdditive q :=
      (selmerAddEquivEtaleKummerH1 F S n hn).symm_apply_apply _
    change kummerClassProj F S n hn (kummerUnitEmbed F S n hn q) =
      (0 : Additive (powMonoidHom n : ClassGroup (S.integer F) →* _).ker)
    apply Additive.toMul.injective
    apply Subtype.ext
    change selmerGroup.toClassGroup F S n
      (Additive.toMul ((selmerAddEquivEtaleKummerH1 F S n hn).symm
        (kummerUnitEmbed F S n hn q))) = 1
    rw [heq]
    exact MonoidHom.mem_ker.mp hker
/-- Middle exactness of the Kummer cohomology sandwich
`0 → 𝓞_{F, S}ˣ / (𝓞_{F, S}ˣ)^n → H¹_{et}(𝓞_{F, S}, μ_n) → Cl_S(F)[n] → 0`. -/
theorem exact_kummerUnitEmbed_kummerClassProj (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    Function.Exact (kummerUnitEmbed F S n hn) (kummerClassProj F S n hn) := by
  intro c
  rw [← AddMonoidHom.mem_ker, ker_kummerClassProj_eq_range]
  exact Iff.rfl
/-- Right exactness of the Kummer cohomology sandwich: `kummerClassProj` is surjective. -/
theorem kummerClassProj_surjective (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    Function.Surjective (kummerClassProj F S n hn) := by
  intro y
  let y' : Additive (powMonoidHom n : ClassGroup (S.integer F) →* _).ker := y
  have hy : (y'.toMul : ClassGroup (S.integer F)) ∈
      (selmerGroup.toClassGroup F S n).range := by
    rw [selmerGroup.range_toClassGroup]
    exact y'.toMul.2
  obtain ⟨s, hs⟩ := hy
  refine ⟨selmerAddEquivEtaleKummerH1 F S n hn (Additive.ofMul s), ?_⟩
  change kummerClassProj F S n hn
    (selmerAddEquivEtaleKummerH1 F S n hn (Additive.ofMul s)) = y'
  apply Additive.toMul.injective
  apply Subtype.ext
  have heq : (selmerAddEquivEtaleKummerH1 F S n hn).symm
      (selmerAddEquivEtaleKummerH1 F S n hn (Additive.ofMul s)) = Additive.ofMul s :=
    (selmerAddEquivEtaleKummerH1 F S n hn).symm_apply_apply _
  change selmerGroup.toClassGroup F S n
    (Additive.toMul ((selmerAddEquivEtaleKummerH1 F S n hn).symm
      (selmerAddEquivEtaleKummerH1 F S n hn (Additive.ofMul s)))) =
    (y'.toMul : ClassGroup (S.integer F))
  rw [heq]
  exact hs
/-- `ZMod n`-linear enhancement of `kummerUnitEmbed`. -/
@[expose]
def kummerUnitEmbedLinear (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (hn : IsUnit (n : F)) :
    sUnitModPow S F n →ₗ[ZMod n] etaleKummerH1 F S n hn :=
  (kummerUnitEmbed F S n hn).toZModLinearMap n
/-- `ZMod n`-linear enhancement of `kummerClassProj`. -/
@[expose]
def kummerClassProjLinear (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    etaleKummerH1 F S n hn →ₗ[ZMod n] sClassTorsion F S n :=
  (kummerClassProj F S n hn).toZModLinearMap n
/-- Exactness of the `ZMod n`-linear Kummer cohomology sandwich at all three nodes. -/
theorem kummerLinearSandwich_exact (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    Function.Injective (kummerUnitEmbedLinear F S n hn) ∧
      Function.Exact (kummerUnitEmbedLinear F S n hn) (kummerClassProjLinear F S n hn) ∧
      Function.Surjective (kummerClassProjLinear F S n hn) :=
  ⟨kummerUnitEmbed_injective F S n hn,
    exact_kummerUnitEmbed_kummerClassProj F S n hn,
    kummerClassProj_surjective F S n hn⟩
/-- Over a number field `F`, `H¹_{et}(𝓞_{F, S}, μ_n)` is finite for every finite `S` and
`n ≠ 0`. -/
theorem finite_etaleKummerH1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : F)) :
    Finite (etaleKummerH1 F S n hn) := by
  have : Finite (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)) :=
    finite_selmerGroup_of_numberField F S n hS
  exact Finite.of_equiv _ (selmerAddEquivEtaleKummerH1 F S n hn).toEquiv
/-- Finiteness instance for `sEllEtaleKummerH1 F ℓ m` for every prime power `ℓ ^ m` with
`ℓ ≠ 0`. -/
instance instFiniteSEllEtaleKummerH1 (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ)
    [NeZero ℓ] :
    Finite (sEllEtaleKummerH1 F ℓ m) := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (NeZero.ne ℓ)⟩
  exact finite_etaleKummerH1 F (primesAboveSet (𝓞 F) ℓ) (finite_primesAboveSet F ℓ) (ℓ ^ m)
    (IsUnit.mk0 ((ℓ ^ m : ℕ) : F) (Nat.cast_ne_zero.mpr (NeZero.ne (ℓ ^ m))))
/-- Exact cardinality factorization from the Kummer cohomology sandwich:
`|H¹_{et}(𝓞_{F, S}, μ_n)| = |𝓞_{F, S}ˣ / (𝓞_{F, S}ˣ)^n| · |Cl_S(F)[n]|`. -/
theorem natCard_etaleKummerH1_eq_mul (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    Nat.card (etaleKummerH1 F S n hn) =
      Nat.card (sUnitModPow S F n) * Nat.card (sClassTorsion F S n) := by
  rw [← Nat.card_congr (selmerAddEquivEtaleKummerH1 F S n hn).toEquiv]
  change Nat.card (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)) = _
  rw [selmerGroup.card_eq F S n, Subgroup.index_eq_card]
  rfl
/-- Necessary and sufficient criterion for Kummer unit surjectivity: `kummerUnitEmbed` is
bijective if and only if `Cl_S(F)[n]` is trivial. -/
theorem kummerUnitEmbed_bijective_iff_subsingleton_sClassTorsion (F : Type*) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : F)) :
    Function.Bijective (kummerUnitEmbed F S n hn) ↔ Subsingleton (sClassTorsion F S n) := by
  refine ⟨fun hbij ↦ ⟨fun y₁ y₂ ↦ ?_⟩,
    fun hsub ↦ ⟨kummerUnitEmbed_injective F S n hn, fun c ↦ ?_⟩⟩
  · have hy1 : y₁ = 0 := by
      obtain ⟨c, rfl⟩ := kummerClassProj_surjective F S n hn y₁
      obtain ⟨q, rfl⟩ := hbij.2 c
      exact (exact_kummerUnitEmbed_kummerClassProj F S n hn (kummerUnitEmbed F S n hn q)).mpr
        ⟨q, rfl⟩
    have hy2 : y₂ = 0 := by
      obtain ⟨c, rfl⟩ := kummerClassProj_surjective F S n hn y₂
      obtain ⟨q, rfl⟩ := hbij.2 c
      exact (exact_kummerUnitEmbed_kummerClassProj F S n hn (kummerUnitEmbed F S n hn q)).mpr
        ⟨q, rfl⟩
    exact hy1.trans hy2.symm
  · have hc : kummerClassProj F S n hn c = 0 := Subsingleton.elim _ _
    exact (exact_kummerUnitEmbed_kummerClassProj F S n hn c).mp hc
/-- Whenever `Cl_S(F)` is trivial, `kummerUnitEmbed` is an isomorphism of abelian groups. -/
theorem kummerUnitEmbed_bijective_of_subsingleton_classGroup (F : Type*) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : F)) [Subsingleton (ClassGroup (S.integer F))] :
    Function.Bijective (kummerUnitEmbed F S n hn) := by
  rw [kummerUnitEmbed_bijective_iff_subsingleton_sClassTorsion]
  delta sClassTorsion
  infer_instance
end KummerCohomologySandwich

/-! ## Section 4: Dirichlet S-Unit Rank and Mod-ℓ^m Cardinality Formulas -/

section DirichletRankAndCard

/-- The Dirichlet `S`-unit rank `r₁ + r₂ + |S| - 1` of a number field `F`. -/
@[expose]
def dirichletSUnitRank (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℕ :=
  nrRealPlaces F + nrComplexPlaces F + Nat.card S - 1
/-- Specialized Dirichlet `S_ℓ`-unit rank `r₁ + r₂ + |S_ℓ| - 1`. -/
@[expose]
def dirichletSEllUnitRank (F : Type*) [Field F] [NumberField F] (ℓ : ℕ) : ℕ :=
  dirichletSUnitRank F (primesAboveSet (𝓞 F) ℓ)
/-- Every number field has at least one archimedean place (`1 ≤ r₁ + r₂`). -/
theorem one_le_nrRealPlaces_add_nrComplexPlaces (F : Type*) [Field F] [NumberField F] :
    1 ≤ nrRealPlaces F + nrComplexPlaces F := by
  rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos
/-- Agreement of `dirichletSUnitRank F S` with `NumberField.Units.rank F + Nat.card S`. -/
theorem dirichletSUnitRank_eq_unitsRank_add_card (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    dirichletSUnitRank F S = NumberField.Units.rank F + Nat.card S := by
  have hpos := one_le_nrRealPlaces_add_nrComplexPlaces F
  rw [dirichletSUnitRank, NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega
/-- At `S = ∅`, the Dirichlet `S`-unit rank recovers the ordinary unit rank `r₁ + r₂ - 1`. -/
@[simp]
theorem dirichletSUnitRank_empty (F : Type*) [Field F] [NumberField F] :
    dirichletSUnitRank F ∅ = NumberField.Units.rank F := by
  simp [dirichletSUnitRank_eq_unitsRank_add_card]
/-- Additivity of Dirichlet `S`-unit rank under disjoint union of finite prime sets. -/
theorem dirichletSUnitRank_union_disjoint (F : Type*) [Field F] [NumberField F]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) :
    dirichletSUnitRank F (S ∪ T) + NumberField.Units.rank F =
      dirichletSUnitRank F S + dirichletSUnitRank F T := by
  rw [dirichletSUnitRank_eq_unitsRank_add_card, dirichletSUnitRank_eq_unitsRank_add_card,
    dirichletSUnitRank_eq_unitsRank_add_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Set.ncard_union_eq hdisj hS hT]
  omega
/-- **Dirichlet mod-`n` `S`-unit cardinality formula**: for a finite set `S` of finite places
of `F` and `n ≠ 0`,
`|𝓞_{F, S}ˣ / (𝓞_{F, S}ˣ)^n| = n ^ (r₁ + r₂ + |S| - 1) · |μ_n(F)|`. -/
theorem natCard_sUnitModPow_eq (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] (n : ℕ) [NeZero n] :
    Nat.card (sUnitModPow S F n) =
      n ^ dirichletSUnitRank F S * Nat.card (rootsOfUnity n F) := by
  change Nat.card (S.unit F ⧸ (powMonoidHom n : S.unit F →* S.unit F).range) = _
  rw [← Subgroup.index_eq_card, ← Set.range_powMonoidHom_subgroupOf_unit S F n]
  change (powMonoidHom n : Fˣ →* Fˣ).range.relIndex (S.unit F) = _
  rw [TauCeti.relIndex_range_powMonoidHom_sUnits (𝓞 F) F S n, NumberField.Units.finrank_eq,
    ← dirichletSUnitRank_eq_unitsRank_add_card]
/-- Prime-power specialization of the Dirichlet mod-`ℓ^m` `S_ℓ`-unit cardinality formula. -/
theorem natCard_sEllUnitModPow_eq (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ) [NeZero ℓ] :
    Nat.card (sEllUnitModPow F ℓ m) =
      (ℓ ^ m) ^ dirichletSEllUnitRank F ℓ * Nat.card (rootsOfUnity (ℓ ^ m) F) := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (NeZero.ne ℓ)⟩
  exact natCard_sUnitModPow_eq F (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m)
/-- **Étale Kummer `H¹` cardinality formula**: for a finite set `S` of finite places of `F` and
`n` invertible in `F` (`n ≠ 0`),
`|H¹_{et}(𝓞_{F, S}, μ_n)| = n ^ (r₁ + r₂ + |S| - 1) · |μ_n(F)| · |Cl_S(F)[n]|`. -/
theorem natCard_etaleKummerH1_eq (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] (n : ℕ) [NeZero n] (hn : IsUnit (n : F)) :
    Nat.card (etaleKummerH1 F S n hn) =
      n ^ dirichletSUnitRank F S * Nat.card (rootsOfUnity n F) *
        Nat.card (sClassTorsion F S n) := by
  rw [natCard_etaleKummerH1_eq_mul, natCard_sUnitModPow_eq]
/-- **Prime-power `S_ℓ`-ramified Kummer `H¹` cardinality formula**: for `ℓ ≠ 0` and every `m`,
`|H¹_{et}(𝓞_{F, S_ℓ}, μ_{ℓ^m})| = (ℓ^m)^(r₁ + r₂ + |S_ℓ| - 1) · |μ_{ℓ^m}(F)| · |Cl_{S_ℓ}[ℓ^m]|`. -/
theorem natCard_sEllEtaleKummerH1_eq (F : Type*) [Field F] [NumberField F] (ℓ m : ℕ)
    [NeZero ℓ] :
    Nat.card (sEllEtaleKummerH1 F ℓ m) =
      (ℓ ^ m) ^ dirichletSEllUnitRank F ℓ * Nat.card (rootsOfUnity (ℓ ^ m) F) *
        Nat.card (sEllClassTorsion F ℓ m) := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (NeZero.ne ℓ)⟩
  exact natCard_etaleKummerH1_eq F (primesAboveSet (𝓞 F) ℓ) (ℓ ^ m)
    (IsUnit.mk0 ((ℓ ^ m : ℕ) : F) (Nat.cast_ne_zero.mpr (NeZero.ne (ℓ ^ m))))
/-- Cyclotomic specialization: when `F` contains all `n`-th roots of unity,
`|H¹_{et}(𝓞_{F, S}, μ_n)| = n ^ (r₁ + r₂ + |S|) · |Cl_S(F)[n]|`. -/
theorem natCard_etaleKummerH1_of_hasEnoughRootsOfUnity (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity F n] (hn : IsUnit (n : F)) :
    Nat.card (etaleKummerH1 F S n hn) =
      n ^ (nrRealPlaces F + nrComplexPlaces F + Nat.card S) *
        Nat.card (sClassTorsion F S n) := by
  have hpos := one_le_nrRealPlaces_add_nrComplexPlaces F
  have hrexp : dirichletSUnitRank F S + 1 = nrRealPlaces F + nrComplexPlaces F + Nat.card S := by
    rw [dirichletSUnitRank]
    omega
  rw [natCard_etaleKummerH1_eq, HasEnoughRootsOfUnity.natCard_rootsOfUnity, ← pow_succ, hrexp]
/-- Coprime-torsion vanishing of roots of unity: if `n` is coprime to the unit torsion order of
`F`, then `μ_n(F)` is trivial (`Nat.card (rootsOfUnity n F) = 1`). -/
theorem natCard_rootsOfUnity_eq_one_of_coprime_torsionOrder (F : Type*) [Field F]
    [NumberField F] {n : ℕ} (hcop : Nat.Coprime n (NumberField.Units.torsionOrder F)) :
    Nat.card (rootsOfUnity n F) = 1 := by
  have hn : n ≠ 0 := by
    rintro rfl
    have ht := (Nat.coprime_zero_left (NumberField.Units.torsionOrder F)).mp hcop
    obtain ⟨k, hk⟩ := NumberField.Units.even_torsionOrder F
    omega
  have : NeZero n := ⟨hn⟩
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ζ₁ ζ₂ ↦ ?_⟩, ⟨1⟩⟩
  have hmem : ∀ ζ : rootsOfUnity n F, ζ = 1 := by
    intro ζ
    have hpow : (ζ : Fˣ) ^ n = 1 := (mem_rootsOfUnity n ζ.1).mp ζ.2
    let uO : (𝓞 F)ˣ :=
      Set.unitEmptyEquivUnits F ⟨ζ.1, Set.rootsOfUnity_le_unit ∅ F n ζ.2⟩
    have huO_coe : algebraMap (𝓞 F) F (uO : 𝓞 F) = ((ζ : Fˣ) : F) :=
      Set.algebraMap_unitEmptyEquivUnits_apply F ⟨ζ.1, Set.rootsOfUnity_le_unit ∅ F n ζ.2⟩
    have huO_pow : uO ^ n = 1 := by
      ext1
      apply FaithfulSMul.algebraMap_injective (𝓞 F) F
      rw [Units.val_pow_eq_pow_val, map_pow, huO_coe, Units.val_one, map_one,
        ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    have hu_tor : uO ∈ CommGroup.torsion (𝓞 F)ˣ :=
      (CommGroup.mem_torsion uO).mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, Nat.pos_of_ne_zero hn, huO_pow⟩)
    let := Fintype.ofFinite (NumberField.Units.torsion F)
    have hpow_tor : (⟨uO, hu_tor⟩ : NumberField.Units.torsion F) ^
        NumberField.Units.torsionOrder F = 1 := by
      rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hpow_F : (ζ : Fˣ) ^ NumberField.Units.torsionOrder F = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ← huO_coe, ← map_pow, ← Units.val_pow_eq_pow_val]
      have h1 : uO ^ NumberField.Units.torsionOrder F = 1 := congrArg Subtype.val hpow_tor
      rw [h1, Units.val_one, map_one]
      rfl
    have hdvd : orderOf (ζ : Fˣ) ∣ Nat.gcd n (NumberField.Units.torsionOrder F) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hpow_F)
    rw [hcop.gcd_eq_one] at hdvd
    exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  exact (hmem ζ₁).trans (hmem ζ₂).symm
/-- When `n` is coprime to `torsionOrder F` and `Cl_S(F)` is trivial,
`|H¹_{et}(𝓞_{F, S}, μ_n)| = n ^ (r₁ + r₂ + |S| - 1)`. -/
theorem natCard_etaleKummerH1_of_coprime_torsionOrder (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : F)) (hcop : Nat.Coprime n (NumberField.Units.torsionOrder F))
    [Subsingleton (ClassGroup (S.integer F))] :
    Nat.card (etaleKummerH1 F S n hn) = n ^ dirichletSUnitRank F S := by
  have hsub : Subsingleton (sClassTorsion F S n) := by
    delta sClassTorsion
    infer_instance
  have hcard_cl : Nat.card (sClassTorsion F S n) = 1 := Nat.card_unique
  rw [natCard_etaleKummerH1_eq, natCard_rootsOfUnity_eq_one_of_coprime_torsionOrder F hcop,
    hcard_cl, mul_one, mul_one]
end DirichletRankAndCard

/-! ## Section 5: Concrete Ground Evaluations over ℚ[1/ℓ], ℚ(i)[1/5], and ℚ(√-5)[1/3] -/

section ConcreteGroundFields

private theorem subsingleton_classGroup_of_isPrincipalIdealRing (R : Type*) [CommRing R]
    [IsDedekindDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (ClassGroup R) := by
  have h1 : ∀ c : ClassGroup R, c = 1 := by
    intro c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    exact (ClassGroup.mk0_eq_one_iff I.2).mpr (IsPrincipalIdealRing.principal I.1)
  exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
/-! ### Ground Field 1: Rational Field `ℚ[1/ℓ]` -/

/-- Every rational prime `p` has a unique height-one prime above it in `𝓞 ℚ ≃ ℤ`. -/
theorem natCard_primesAboveSet_rat (p : ℕ) [Fact p.Prime] :
    Nat.card (primesAboveSet (𝓞 ℚ) p) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  let e := Rat.ringOfIntegersEquiv
  have hp_max : Ideal.IsMaximal (Ideal.span {(p : ℤ)}) :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible
  let P₀ : Ideal (𝓞 ℚ) := Ideal.comap e.toRingHom (Ideal.span {(p : ℤ)})
  have hP₀_prime : P₀.IsPrime := Ideal.comap_isPrime e.toRingHom (Ideal.span {(p : ℤ)})
  have hP₀_ne_bot : P₀ ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : 𝓞 ℚ) ∈ P₀ := by
      rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, map_natCast]
      exact Ideal.mem_span_singleton_self (p : ℤ)
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp hp_mem)
  let v₀ : primesAboveSet (𝓞 ℚ) p := ⟨⟨P₀, hP₀_prime, hP₀_ne_bot⟩, by
    rw [mem_primesAboveSet_iff]
    change (p : 𝓞 ℚ) ∈ P₀
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, map_natCast]
    exact Ideal.mem_span_singleton_self (p : ℤ)⟩
  refine ⟨⟨fun v₁ v₂ ↦ ?_⟩, ⟨v₀⟩⟩
  have heq : ∀ v : primesAboveSet (𝓞 ℚ) p, v = v₀ := by
    intro v
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    let J : Ideal ℤ := Ideal.map e.toRingHom v.1.asIdeal
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℤ) ∈ J := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at h1
      obtain ⟨x, hx, hx1⟩ := h1
      have hx_eq : x = 1 := e.injective (hx1.trans (map_one e).symm)
      rw [hx_eq] at hx
      exact v.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hx)
    have hle : Ideal.span {(p : ℤ)} ≤ J := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hmem := Ideal.mem_map_of_mem e.toRingHom v.2
      rwa [RingEquiv.toRingHom_eq_coe, map_natCast] at hmem
    have hJ_eq : Ideal.span {(p : ℤ)} = J := hp_max.eq_of_le hJ_ne_top hle
    ext x
    change x ∈ v.1.asIdeal ↔ e x ∈ Ideal.span {(p : ℤ)}
    rw [hJ_eq]
    exact ⟨fun hx ↦ Ideal.mem_map_of_mem e.toRingHom hx, fun hx ↦ by
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← e.injective hyx]⟩
  exact (heq v₁).trans (heq v₂).symm
/-- For every prime `ℓ`, the Dirichlet `S_ℓ`-unit rank of `ℚ` equals `1`. -/
theorem dirichletSEllUnitRank_rat (ℓ : ℕ) [Fact ℓ.Prime] :
    dirichletSEllUnitRank ℚ ℓ = 1 := by
  rw [dirichletSEllUnitRank, dirichletSUnitRank_eq_unitsRank_add_card,
    NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ),
    natCard_primesAboveSet_rat ℓ, zero_add]
/-- Every `S`-class group of `ℚ` is trivial (`Subsingleton`). -/
scoped instance instSubsingletonSClassGroupRat (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    Subsingleton (ClassGroup (S.integer ℚ)) := by
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  have : Subsingleton (ClassGroup (𝓞 ℚ)) := subsingleton_classGroup_of_isPrincipalIdealRing (𝓞 ℚ)
  exact Function.Surjective.subsingleton (integer_extendedHom_surjective ℚ S)
/-- Over `ℚ`, for an odd prime `ℓ`, `μ_{ℓ^m}(ℚ)` is trivial (`Nat.card = 1`). -/
theorem natCard_rootsOfUnity_rat_odd_pow (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (m : ℕ) :
    Nat.card (rootsOfUnity (ℓ ^ m) ℚ) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ζ₁ ζ₂ ↦ ?_⟩, ⟨1⟩⟩
  have h1 : ∀ ζ : rootsOfUnity (ℓ ^ m) ℚ, ζ = 1 := by
    intro ζ
    have hpow : (ζ : ℚˣ) ^ (ℓ ^ m) = 1 := (mem_rootsOfUnity (ℓ ^ m) ζ.1).mp ζ.2
    have hfinQ : IsOfFinOrder ((ζ : ℚˣ) : ℚ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ ^ m, pow_pos (Fact.out : ℓ.Prime).pos m,
        by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow⟩
    have hval : ((ζ : ℚˣ) : ℚ) = 1 ∨ ((ζ : ℚˣ) : ℚ) = -1 := by
      rcases le_total 0 ((ζ : ℚˣ) : ℚ) with h0 | h0
      · exact Or.inl (hfinQ.eq_one h0)
      · exact Or.inr (hfinQ.eq_neg_one h0)
    rcases hval with hpos | hneg
    · exact Subtype.ext (Units.ext hpos)
    · exfalso
      have hodd_pow : Odd (ℓ ^ m) := ((Fact.out : ℓ.Prime).odd_of_ne_two hodd).pow
      have hpowQ : ((ζ : ℚˣ) : ℚ) ^ (ℓ ^ m) = 1 := congrArg Units.val hpow
      rw [hneg, hodd_pow.neg_one_pow] at hpowQ
      norm_num at hpowQ
  exact (h1 ζ₁).trans (h1 ζ₂).symm
/-- Over `ℚ`, for `m ≥ 1`, the dyadic `2^m`-th roots of unity are `{±1}` (`Nat.card = 2`). -/
theorem natCard_rootsOfUnity_rat_two_pow {m : ℕ} (hm : m ≠ 0) :
    Nat.card (rootsOfUnity (2 ^ m) ℚ) = 2 := by
  have heq : rootsOfUnity (2 ^ m) ℚ = rootsOfUnity 2 ℚ := by
    apply le_antisymm
    · intro ζ hζ
      have hpow : ζ ^ (2 ^ m) = 1 := (mem_rootsOfUnity (2 ^ m) ζ).mp hζ
      have hfinQ : IsOfFinOrder (ζ : ℚ) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ m, pow_pos two_pos m,
          by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow⟩
      rw [mem_rootsOfUnity]
      ext1
      rcases le_total 0 (ζ : ℚ) with h0 | h0
      · simp [hfinQ.eq_one h0]
      · simp [hfinQ.eq_neg_one h0]
    · intro ζ hζ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [mem_rootsOfUnity, pow_succ', pow_mul, (mem_rootsOfUnity 2 ζ).mp hζ, one_pow]
  rw [heq]
  exact TauCeti.card_rootsOfUnity_two (by norm_num : (2 : ℚ) ≠ 0)
/-- **Concrete evaluation over `ℚ[1/ℓ]` (odd prime `ℓ`)**:
`|H¹_{et}(ℤ[1/ℓ], μ_{ℓ^m})| = ℓ ^ m`. -/
theorem natCard_sEllEtaleKummerH1_rat_odd (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (m : ℕ) :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    Nat.card (sEllEtaleKummerH1 ℚ ℓ m) = ℓ ^ m := by
  intro _
  have hcl : Nat.card (sEllClassTorsion ℚ ℓ m) = 1 := by
    delta sEllClassTorsion sClassTorsion
    exact Nat.card_unique
  rw [natCard_sEllEtaleKummerH1_eq, dirichletSEllUnitRank_rat ℓ, pow_one,
    natCard_rootsOfUnity_rat_odd_pow ℓ hodd m, hcl, mul_one, mul_one]
/-- **Concrete evaluation over `ℚ[1/2]` (dyadic prime `ℓ = 2`, `m ≥ 1`)**:
`|H¹_{et}(ℤ[1/2], μ_{2^m})| = 2 ^ (m + 1)`. -/
theorem natCard_sEllEtaleKummerH1_rat_two {m : ℕ} (hm : m ≠ 0) :
    Nat.card (sEllEtaleKummerH1 ℚ 2 m) = 2 ^ (m + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcl : Nat.card (sEllClassTorsion ℚ 2 m) = 1 := by
    delta sEllClassTorsion sClassTorsion
    exact Nat.card_unique
  rw [natCard_sEllEtaleKummerH1_eq, dirichletSEllUnitRank_rat 2, pow_one,
    natCard_rootsOfUnity_rat_two_pow hm, hcl, mul_one, pow_succ]
/-! ### Ground Field 2: Gaussian Rationals `ℚ(i)[1/5]` -/
local instance instFactNotIsSquareNegOne : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩
private theorem gaussian_minpoly_X_sq_add_one :
    minpoly ℤ (integralSqrt (omega_sq_eq_algebraMap_int (d := -1))) = X ^ 2 + 1 := by
  rw [minpoly_integralSqrt_omega]
  simp only [map_neg, map_one, sub_neg_eq_add]
/-- In the Gaussian rationals `ℚ(i)`, the prime `5 = (2 + i)(2 - i)` splits into `2` primes. -/
theorem natCard_primesAboveSet_gaussian_five :
    Nat.card (primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) 5) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [natCard_primesAboveSet_eq_ncard_primesOver _ 5]
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = 2 :=
    TauCeti.NumberField.GaussianRationals.finrank_eq_two gaussian_minpoly_X_sq_add_one
      adjoin_integralSqrt_omega
  rw [← hfin]
  refine (ncard_primesOver_quadratic_iff (minpoly_integralSqrt_omega (d := -1))
    adjoin_integralSqrt_omega (p := 5) (by norm_num) (by norm_num)).mpr ?_
  have hnot0 : ((4 : ℤ) : ZMod 5) ≠ 0 := by
    intro h0
    have hdvd : (5 : ℤ) ∣ 4 := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 5).mp h0
    omega
  rw [legendreSym.mod 5 (-1), (by norm_num : (-1 : ℤ) % (5 : ℕ) = 4),
    (legendreSym.eq_one_iff 5 hnot0)]
  exact ⟨2, by norm_num⟩
/-- The Dirichlet `S_5`-unit rank of `ℚ(i)[1/5]` is `0 + 1 + 2 - 1 = 2`. -/
theorem dirichletSEllUnitRank_gaussian_five :
    dirichletSEllUnitRank (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) 5 = 2 := by
  rw [dirichletSEllUnitRank, dirichletSUnitRank_eq_unitsRank_add_card,
    TauCeti.NumberField.GaussianRationals.units_rank_eq_zero gaussian_minpoly_X_sq_add_one
      adjoin_integralSqrt_omega,
    natCard_primesAboveSet_gaussian_five, zero_add]
/-- Every `S`-class group of `ℚ(i)` is trivial because `ℤ[i]` is a principal ideal domain. -/
theorem subsingleton_sClassGroup_gaussian
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)))) :
    Subsingleton (ClassGroup (S.integer (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))) := by
  have : IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) :=
    TauCeti.NumberField.GaussianRationals.isPrincipalIdealRing gaussian_minpoly_X_sq_add_one
      adjoin_integralSqrt_omega
  have : Subsingleton (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))) :=
    subsingleton_classGroup_of_isPrincipalIdealRing _
  exact Function.Surjective.subsingleton (integer_extendedHom_surjective _ S)
/-- `ℚ(i)` has no nontrivial `5^m`-th roots of unity (`gcd(5^m, 4) = 1`). -/
theorem natCard_rootsOfUnity_gaussian_five_pow (m : ℕ) :
    Nat.card (rootsOfUnity (5 ^ m) (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) = 1 := by
  refine natCard_rootsOfUnity_eq_one_of_coprime_torsionOrder _ ?_
  rw [TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four gaussian_minpoly_X_sq_add_one
    adjoin_integralSqrt_omega]
  exact Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 5 4)
/-- **Concrete evaluation over `ℚ(i)[1/5]`**:
`|H¹_{et}(ℤ[i, 1/5], μ_{5^m})| = (5 ^ m) ^ 2`. -/
theorem natCard_sEllEtaleKummerH1_gaussian_five (m : ℕ) :
    Nat.card (sEllEtaleKummerH1 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) 5 m) = (5 ^ m) ^ 2 := by
  have : Subsingleton (ClassGroup ((primesAboveSet
      (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) 5).integer
        (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))) :=
    subsingleton_sClassGroup_gaussian _
  have : NeZero (5 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hcop : Nat.Coprime (5 ^ m)
      (NumberField.Units.torsionOrder (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) := by
    rw [TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four gaussian_minpoly_X_sq_add_one
      adjoin_integralSqrt_omega]
    exact Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 5 4)
  rw [sEllEtaleKummerH1, natCard_etaleKummerH1_of_coprime_torsionOrder _ _ (5 ^ m) _ hcop,
    ← dirichletSEllUnitRank, dirichletSEllUnitRank_gaussian_five]
/-! ### Ground Field 3: Imaginary Quadratic Field `ℚ(√-5)` (`h = 2`) at `S = ∅` and `S = S_3` -/

/-- The unit rank of `ℚ(√-5)` vanishes (`r₁ = 0`, `r₂ = 1`). -/
theorem unitsRank_sqrtNegFive_eq_zero :
    NumberField.Units.rank (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 0 := by
  have htot : IsTotallyComplex (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) :=
    NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg
      (minpoly_integralSqrt_omega (d := -5)) (by norm_num)
  have hr1 : nrRealPlaces (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 0 :=
    nrRealPlaces_eq_zero_iff.mpr htot
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 2 :=
    finrank_rat_eq_two (minpoly_integralSqrt_omega (d := -5)) adjoin_integralSqrt_omega
  have hsum := card_add_two_mul_card_eq_rank (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
  change nrRealPlaces _ + 2 * nrComplexPlaces _ = Module.finrank ℚ _ at hsum
  rw [hr1, hfin] at hsum
  have hr2 : nrComplexPlaces (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 1 := by omega
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, hr1, hr2]
/-- The torsion unit order of `ℚ(√-5)` is `2` (`μ(ℚ(√-5)) = {±1}`). -/
theorem torsionOrder_sqrtNegFive_eq_two :
    NumberField.Units.torsionOrder (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 2 := by
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 2 :=
    finrank_rat_eq_two (minpoly_integralSqrt_omega (d := -5)) adjoin_integralSqrt_omega
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  rw [TauCeti.NumberField.Units.torsionOrder_eq_of_minpoly_eq_X_sq_sub_C hfin
    (minpoly_integralSqrt_omega (d := -5)) hsf]
  norm_num
/-- At `S = ∅` and `n = 2`, the `2`-torsion class group `Cl(ℚ(√-5))[2]` has cardinality `2`. -/
theorem natCard_sClassTorsion_sqrtNegFive_empty_two :
    Nat.card (sClassTorsion (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2) = 2 := by
  let S : Set (HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) := ∅
  have hbot : Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊥ := by
    rw [Set.image_empty, Subgroup.closure_empty]
  let e : ClassGroup (S.integer (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) :=
    (integerClassGroupEquiv (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) S).trans
      ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot)
  have hcard_cl : Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) = 2 := by
    rw [← Fintype.card_eq_nat_card]
    exact TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  have hcard_S : Nat.card (ClassGroup (S.integer (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) = 2 :=
    (Nat.card_congr e.toEquiv).trans hcard_cl
  let Gcl := ClassGroup (S.integer (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
  have hfinS : Finite Gcl := Nat.finite_of_card_ne_zero (by
    rw [hcard_S]
    norm_num)
  let := @Fintype.ofFinite Gcl hfinS
  have hker_top : (powMonoidHom 2 : Gcl →* Gcl).ker = ⊤ := by
    ext c
    simp only [MonoidHom.mem_ker, powMonoidHom_apply, Subgroup.mem_top, iff_true]
    rw [← hcard_S, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  change Nat.card (powMonoidHom 2 : Gcl →* Gcl).ker = 2
  rw [hker_top, Subgroup.card_top, hcard_S]
/-- At `S = ∅` and `n = 2`, the unramified étale Kummer group `H¹_{et}(𝓞_{ℚ(√-5)}, μ₂)` has
order `4` (`2` from `{±1}` times `2` from `Cl(ℚ(√-5))[2]`), whereas `𝓞ˣ / (𝓞ˣ)²` has order `2`. -/
theorem natCard_etaleKummerH1_sqrtNegFive_empty_two :
    Nat.card (etaleKummerH1 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2
      (IsUnit.mk0 (2 : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) (by norm_num))) = 4 := by
  have : Finite (∅ : Set (HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))) :=
    Set.finite_empty.to_subtype
  rw [natCard_etaleKummerH1_eq, dirichletSUnitRank_empty, unitsRank_sqrtNegFive_eq_zero, pow_zero,
    TauCeti.card_rootsOfUnity_two (by norm_num : (2 : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ≠ 0),
    natCard_sClassTorsion_sqrtNegFive_empty_two]
  norm_num
/-- In `ℚ(√-5)`, the rational prime `3` splits into `2` distinct prime ideals (`(-5 | 3) = 1`). -/
theorem natCard_primesAboveSet_sqrtNegFive_three :
    Nat.card (primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [natCard_primesAboveSet_eq_ncard_primesOver _ 3]
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 2 :=
    finrank_rat_eq_two (minpoly_integralSqrt_omega (d := -5)) adjoin_integralSqrt_omega
  rw [← hfin]
  refine (ncard_primesOver_quadratic_iff (minpoly_integralSqrt_omega (d := -5))
    adjoin_integralSqrt_omega (p := 3) (by norm_num) (by norm_num)).mpr ?_
  rw [legendreSym.mod 3 (-5), (by norm_num : (-5 : ℤ) % (3 : ℕ) = 1)]
  exact legendreSym.at_one 3
/-- Inverting `3` in `ℚ(√-5)` trivializes the `S_3`-class group `Cl_{S_3}(ℚ(√-5)) = 1`:
the split primes above `3` have norm `3`, which is not of the form `a² + 5b²`, so they are
non-principal and generate the order-`2` class group `Cl(ℚ(√-5))`. -/
theorem subsingleton_sEllClassGroup_sqrtNegFive_three :
    Subsingleton (ClassGroup
      ((primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3).integer
        (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [subsingleton_integer_classGroup_iff]
  have hleg : legendreSym 3 (-5 : ℤ) = 1 := by
    rw [legendreSym.mod 3 (-5), (by norm_num : (-5 : ℤ) % (3 : ℕ) = 1)]
    exact legendreSym.at_one 3
  obtain ⟨𝔭, hprime, hover, hnorm⟩ :=
    exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one
      (minpoly_integralSqrt_omega (d := -5)) adjoin_integralSqrt_omega (p := 3) (by norm_num) hleg
  have hnebot : 𝔭 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnorm
    omega
  let v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) := ⟨𝔭, hprime, hnebot⟩
  have hvS : v ∈ primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3 := by
    have hp0 : ((3 : ℕ) : ℤ) ∈ 𝔭.under ℤ := hover.over ▸ Ideal.mem_span_singleton_self (3 : ℤ)
    have hp1 : (algebraMap ℤ (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) (3 : ℕ) ∈ 𝔭 :=
      Ideal.mem_comap.mp hp0
    rwa [map_natCast] at hp1
  have hnot_prin : ¬ 𝔭.IsPrincipal := by
    rintro ⟨α, hα⟩
    rw [Ideal.submodule_span_eq] at hα
    have hsf : Squarefree (-5 : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
    let e := ringOfIntegersEquiv (d := -5) hsf (by norm_num)
    have hnormα : (Algebra.norm ℤ α).natAbs = 3 := by
      rw [← Ideal.absNorm_span_singleton, ← hα, hnorm]
    have hnorme : Algebra.norm ℤ α = (e α).re ^ 2 + 5 * (e α).im ^ 2 := by
      have hsymm := norm_ringOfIntegersEquiv_symm hsf (by norm_num) (e α)
      rw [AlgEquiv.symm_apply_apply] at hsymm
      linarith
    have hnonneg : 0 ≤ Algebra.norm ℤ α := by
      rw [hnorme]
      nlinarith [sq_nonneg (e α).re, sq_nonneg (e α).im]
    have hval : (e α).re ^ 2 + 5 * (e α).im ^ 2 = 3 := by omega
    by_cases him : (e α).im = 0
    · rw [him] at hval
      rcases le_or_gt |(e α).re| 1 with hle | hgt
      · have habs : |(e α).re| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (e α).re]
        rw [sq_abs] at habs
        omega
      · have habs4 : 4 ≤ |(e α).re| ^ 2 := by nlinarith
        rw [sq_abs] at habs4
        omega
    · have him2 : 1 ≤ (e α).im ^ 2 := by
        have h1 : 1 ≤ |(e α).im| := Int.one_le_abs him
        have hsq : 1 ≤ |(e α).im| ^ 2 := by nlinarith
        rwa [sq_abs] at hsq
      nlinarith [sq_nonneg (e α).re]
  have hmk_ne : HeightOneSpectrum.classGroupMk v ≠ 1 := by
    rw [ne_eq, HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
    exact hnot_prin
  have hcard : Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) = 2 := by
    rw [← Fintype.card_eq_nat_card]
    exact TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  let H := Subgroup.closure (HeightOneSpectrum.classGroupMk ''
    primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3)
  refine Subgroup.eq_top_of_card_eq H ?_
  have hle : Nat.card H ≤ 2 := hcard ▸ Subgroup.card_le_card_group H
  have h1 : (1 : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) ∈ H := one_mem H
  have h2 : HeightOneSpectrum.classGroupMk v ∈ H := Subgroup.subset_closure ⟨v, hvS, rfl⟩
  have hne1 : Nat.card H ≠ 1 := by
    intro hc1
    have huniq := Nat.card_eq_one_iff_unique.mp hc1
    have hsub : Subsingleton H := huniq.1
    exact hmk_ne (congrArg Subtype.val (@Subsingleton.elim H hsub ⟨_, h2⟩ ⟨1, h1⟩))
  have hpos : 0 < Nat.card H := Nat.card_pos
  omega
/-- The Dirichlet `S_3`-unit rank of `ℚ(√-5)[1/3]` equals `2`. -/
theorem dirichletSEllUnitRank_sqrtNegFive_three :
    dirichletSEllUnitRank (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) 3 = 2 := by
  rw [dirichletSEllUnitRank, dirichletSUnitRank_eq_unitsRank_add_card,
    unitsRank_sqrtNegFive_eq_zero, natCard_primesAboveSet_sqrtNegFive_three, zero_add]
/-- **Concrete evaluation over `ℚ(√-5)[1/3]` (`h = 2`, `Cl_{S_3} = 1`)**:
`|H¹_{et}(𝓞_{ℚ(√-5), S_3}, μ_{3^m})| = (3 ^ m) ^ 2`. -/
theorem natCard_sEllEtaleKummerH1_sqrtNegFive_three (m : ℕ) :
    Nat.card (sEllEtaleKummerH1 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) 3 m) = (3 ^ m) ^ 2 := by
  have : Subsingleton (ClassGroup
      ((primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3).integer
        (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) :=
    subsingleton_sEllClassGroup_sqrtNegFive_three
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hcop : Nat.Coprime (3 ^ m)
      (NumberField.Units.torsionOrder (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) := by
    rw [torsionOrder_sqrtNegFive_eq_two]
    exact Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 3 2)
  rw [sEllEtaleKummerH1, natCard_etaleKummerH1_of_coprime_torsionOrder _ _ (3 ^ m) _ hcop,
    ← dirichletSEllUnitRank, dirichletSEllUnitRank_sqrtNegFive_three]
/-- Over `ℚ(√-5)[1/3]`, inverting `3` kills the `h = 2` obstruction and makes `kummerUnitEmbed`
bijective for every power `3 ^ m`. -/
theorem kummerUnitEmbed_bijective_sqrtNegFive_three (m : ℕ) :
    Function.Bijective (kummerUnitEmbed (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
      (primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3) (3 ^ m)
      (IsUnit.mk0 ((3 ^ m : ℕ) : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
        (Nat.cast_ne_zero.mpr (pow_ne_zero m (by norm_num))))) := by
  have : Subsingleton (ClassGroup
      ((primesAboveSet (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 3).integer
        (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) :=
    subsingleton_sEllClassGroup_sqrtNegFive_three
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  exact kummerUnitEmbed_bijective_of_subsingleton_classGroup _ _ (3 ^ m) _
end ConcreteGroundFields

/-! ## Section 6: Drop-One-Hypothesis Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness 1 (dropping `Cl_S(F)[n] = 0`)**: at `S = ∅` and `n = 2` over `ℚ(√-5)`,
`kummerUnitEmbed` is NOT surjective because `Cl(ℚ(√-5))[2]` has order `2`. -/
theorem not_surjective_kummerUnitEmbed_sqrtNegFive_empty_two :
    ¬ Function.Surjective (kummerUnitEmbed (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2
      (IsUnit.mk0 (2 : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) (by norm_num))) := by
  intro hsurj
  have hbij : Function.Bijective (kummerUnitEmbed (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2
      (IsUnit.mk0 (2 : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) (by norm_num))) :=
    ⟨kummerUnitEmbed_injective _ ∅ 2 _, hsurj⟩
  have : Subsingleton (sClassTorsion (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2) :=
    (kummerUnitEmbed_bijective_iff_subsingleton_sClassTorsion
      (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2 _).mp hbij
  have hcard1 : Nat.card (sClassTorsion (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∅ 2) = 1 :=
    Nat.card_unique
  rw [natCard_sClassTorsion_sqrtNegFive_empty_two] at hcard1
  omega
/-- **Sharpness 2 (dropping `S.Finite`)**: when `S = Set.univ` (all finite places of `ℚ`),
`sUnitModPow (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ ℓ` is INFINITE for every prime `ℓ`,
because infinitely many rational primes map to pairwise distinct `ℓ`-power classes. -/
theorem not_finite_sUnitModPow_rat_univ (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ Finite (sUnitModPow (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ ℓ) := by
  intro hfin
  let U : Set (HeightOneSpectrum (𝓞 ℚ)) := Set.univ
  let f : Nat.Primes → sUnitModPow U ℚ ℓ := fun p ↦
    mkSUnitModPow U ℚ ℓ
      (Additive.ofMul ⟨Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.ne_zero),
        by simp [U, Set.mem_unit_iff]⟩)
  have hinj : Function.Injective f := by
    intro p₁ p₂ hp
    apply Subtype.ext
    by_contra hne
    have hdiff : mkSUnitModPow U ℚ ℓ
        (Additive.ofMul ⟨Units.mk0 (p₁.1 : ℚ) (Nat.cast_ne_zero.mpr p₁.2.ne_zero) *
          (Units.mk0 (p₂.1 : ℚ) (Nat.cast_ne_zero.mpr p₂.2.ne_zero))⁻¹,
            by simp [U, Set.mem_unit_iff]⟩) = 0 := by
      have hsub : f p₁ - f p₂ = 0 := sub_eq_zero.mpr hp
      rw [← map_sub] at hsub
      exact hsub
    rw [mkSUnitModPow_eq_zero_iff] at hdiff
    obtain ⟨v, hv⟩ := hdiff
    let q₁ : ℕ := p₁.1
    let q₂ : ℕ := p₂.1
    have hvQ : (v.1 : ℚ) ^ ℓ * (q₂ : ℚ) = (q₁ : ℚ) := by
      have hu := congrArg (fun w : U.unit ℚ ↦ ((w : ℚˣ) : ℚ)) hv
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0] at hu
      exact (eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr p₂.2.ne_zero)).mp hu
    have : Fact q₁.Prime := ⟨p₁.2⟩
    have hpadic := congrArg (padicValRat q₁) hvQ
    have hvp1 : (v.1 : ℚ) ≠ 0 := Units.ne_zero v.1
    have hpq2 : padicValRat q₁ (q₂ : ℚ) = 0 := by
      rw [padicValRat.of_nat, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
      exact hne ((p₂.2.dvd_iff_eq p₁.2.ne_one).mp hdvd).symm
    rw [padicValRat.mul (pow_ne_zero ℓ hvp1) (Nat.cast_ne_zero.mpr p₂.2.ne_zero),
      padicValRat.pow, padicValRat.self p₁.2.one_lt, hpq2, add_zero] at hpadic
    have hge : (2 : ℤ) ≤ ℓ := Nat.ofNat_le_cast.mpr (Fact.out : ℓ.Prime).two_le
    rcases le_or_gt (padicValRat p₁.1 (v.1 : ℚ)) 0 with hle0 | hgt0
    · nlinarith
    · nlinarith
  have : Finite Nat.Primes := Finite.of_injective f hinj
  exact not_finite Nat.Primes
/-- **Sharpness 3 (dropping `S_ℓ`-inversion, `S = ∅` vs `S = S_ℓ`)**: for every odd prime `ℓ`,
`|H¹_{et}(ℤ, μ_ℓ)| = 1 < ℓ = |H¹_{et}(ℤ[1/ℓ], μ_ℓ)|`. -/
theorem natCard_etaleKummerH1_rat_empty_lt_sEll (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2) :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    Nat.card (etaleKummerH1 ℚ ∅ ℓ
      (IsUnit.mk0 (ℓ : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))) <
      Nat.card (sEllEtaleKummerH1 ℚ ℓ 1) := by
  intro _
  have : Finite (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) := Set.finite_empty.to_subtype
  have hcl : Nat.card (sClassTorsion ℚ ∅ ℓ) = 1 := by
    delta sClassTorsion
    exact Nat.card_unique
  have hmu : Nat.card (rootsOfUnity ℓ ℚ) = 1 := by
    simpa only [pow_one] using natCard_rootsOfUnity_rat_odd_pow ℓ hodd 1
  have hemp : Nat.card (etaleKummerH1 ℚ ∅ ℓ
      (IsUnit.mk0 (ℓ : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))) = 1 := by
    rw [natCard_etaleKummerH1_eq, dirichletSUnitRank_empty,
      NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ), pow_zero,
      hmu, hcl, mul_one, mul_one]
  rw [hemp, natCard_sEllEtaleKummerH1_rat_odd ℓ hodd 1, pow_one]
  exact (Fact.out : ℓ.Prime).one_lt
/-- **Sharpness 4 (dyadic root-of-unity contribution at `ℓ = 2`)**: for `m ≥ 1`,
`|H¹_{et}(ℤ[1/2], μ_{2^m})| = 2^(m+1) ≠ 2^m`. -/
theorem natCard_sEllEtaleKummerH1_rat_two_ne_pow {m : ℕ} (hm : m ≠ 0) :
    Nat.card (sEllEtaleKummerH1 ℚ 2 m) ≠ 2 ^ m := by
  rw [natCard_sEllEtaleKummerH1_rat_two hm]
  have hpos : 0 < 2 ^ m := pow_pos two_pos m
  rw [pow_succ]
  omega
end SharpnessCounterexamples

end PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.GaloisKummerExact
