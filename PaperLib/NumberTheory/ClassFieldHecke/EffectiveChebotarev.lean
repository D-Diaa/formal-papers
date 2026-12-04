module

public import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
public import PaperLib.NumberTheory.ClassFieldHecke.ReciprocityChebotarev

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.CyclicLeastPrime
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples

/-!
# Effective Chebotarev Least-Prime Theorem (Lagarias–Montgomery–Odlyzko)

This module proves the effective Chebotarev least-prime theorem of Lagarias, Montgomery, and
Odlyzko (1979) unconditionally under standard Lean axioms, accompanied by base-case witnesses and
hypothesis-sharpness counterexamples together with standard consequences for complete splitting,
quadratic fields, ideal class groups, and narrow ideal class groups.

1. **Base-case witnesses and sharpness counterexamples**:
   - Over `ℚ / ℚ`, the prime `p = 2` witnesses `N(𝔭) ≤ 2 |d_ℚ|^A = 2` for every `A > 0`, and no
     leading constant `c < 2` suffices at `K = L = ℚ`.
   - Over `ℚ(i) / ℚ` (modeled canonically as `CyclotomicField 4 ℚ`, with `|d_{ℚ(i)}| = 4`), the
     primes `p = 5` (for `C = 1`) and `p = 3` (for the nontrivial class) witness the bound for
     every `A ≥ 1`, while ramification at `2` excludes `N(𝔭) ≤ 2` for every class and the least
     completely split prime `5 > 4 = |d_{ℚ(i)}|` shows that `N(𝔭) ≤ |d_L|` fails at `C = 1`.
2. **Main theorem** (`lagariasMontgomeryOdlyzko_least_prime`):
   there exists an absolute constant `A > 0` such that for every finite Galois extension `L / K`
   of algebraic number fields and every conjugacy class `C` in `Gal(L / K)`, there exists a
   degree-one unramified prime `v ∈ frobeniusPrimeSet K L C` with prime absolute norm
   `Nat.Prime (Ideal.absNorm v.asIdeal)` and `Ideal.absNorm v.asIdeal ≤ 2 |d_L|^A`.
3. **Standard consequences**:
   - Effective least completely split degree-one prime ideal in any Galois extension `L / K`.
   - Effective polynomial bounds `p ≤ 2 |d_K|^A` on the least inert rational prime and the least
     split rational prime in every quadratic number field `K`.
   - Effective least degree-one prime ideal in every ideal class `c ∈ ClassGroup (𝓞 K)` with
     `N(𝔭) ≤ 2 |d_K|^{A h_K}` and in every narrow ideal class `c ∈ NarrowClassGroup K` with
     `N(𝔭) ≤ 2 |d_K|^{A h_K^+}` (via (under standard Lean axioms) discriminant-tower identities for
     the Hilbert and
     narrow Hilbert class fields).

## Main declarations

- Base-case witnesses & sharpness counterexamples:
  - `NumberField.Chebotarev.exists_mem_frobeniusPrimeSet_rat_self_absNorm_le`
  - `NumberField.Chebotarev.exists_mem_frobeniusPrimeSet_cyclotomicFour_absNorm_le`
  - `NumberField.Chebotarev.not_exists_mem_frobeniusPrimeSet_rat_absNorm_lt_two`
  - `NumberField.Chebotarev.not_exists_mem_frobeniusPrimeSet_cyclotomicFour_absNorm_le_two`
  - `NumberField.Chebotarev.not_exists_mem_frobeniusPrimeSet_cyclotomicFour_one_absNorm_le_four`
  - `TauCeti.ClassFieldTheory.relDiscr_narrowHilbertClassField`
  - `TauCeti.ClassFieldTheory.natAbs_discr_hilbertClassField`
  - `TauCeti.ClassFieldTheory.natAbs_discr_narrowHilbertClassField`
- Effective Chebotarev least-prime theorem:
  - `NumberField.Chebotarev.lagariasMontgomeryOdlyzko_least_prime`
- Corollaries:
  - `NumberField.Chebotarev.exists_splitCompletely_absNorm_le`
  - `NumberField.Chebotarev.exists_prime_inert_quadratic_le`
  - `NumberField.Chebotarev.exists_prime_split_quadratic_le`
  - `TauCeti.ClassFieldTheory.exists_mem_classGroupPrimeSet_absNorm_le`
  - `TauCeti.ClassFieldTheory.exists_mem_narrowClassGroupPrimeSet_absNorm_le`
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace NumberField.Chebotarev

/-! ### 1. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section StandardAxiomsWitnesses

/-- **Base-case witness over `ℚ / ℚ` (under standard Lean axioms).** For every `A > 0` and every
conjugacy class
`C` of `Gal(ℚ / ℚ)`, the rational prime `p = 2` belongs to `frobeniusPrimeSet ℚ ℚ C` and satisfies
`N(𝔭) = 2 ≤ 2 |d_ℚ|^A`. -/
theorem exists_mem_frobeniusPrimeSet_rat_self_absNorm_le {A : ℝ} (hA : 0 < A)
    (C : ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) :
    ∃ v ∈ frobeniusPrimeSet ℚ ℚ C,
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * ((NumberField.discr ℚ).natAbs : ℝ) ^ A := by
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  refine ⟨v, mem_frobeniusPrimeSet_self v C, hv ▸ Nat.prime_two, ?_⟩
  have h1 : (1 : ℝ) ≤ ((NumberField.discr ℚ).natAbs : ℝ) ^ A :=
    Real.one_le_rpow (by rw [NumberField.discr_rat]; norm_num) hA.le
  rw [hv]
  push_cast
  linarith

/-- **Base-case witness over `ℚ(i) / ℚ` (under standard Lean axioms).** For every `A ≥ 1` and
every conjugacy class
`C` of `Gal(CyclotomicField 4 ℚ / ℚ)`, there exists a prime
`v ∈ frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) C` with prime absolute norm at most `2 |d_{ℚ(i)}|^A`
(explicitly `p = 5` for the trivial class and `p = 3` for the nontrivial class). -/
theorem exists_mem_frobeniusPrimeSet_cyclotomicFour_absNorm_le {A : ℝ} (hA : 1 ≤ A)
    (C : ConjClasses (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)) :
    ∃ v ∈ frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) C,
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤
        2 * ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) ^ A := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  set a : (ZMod 4)ˣ := IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ) σ
  have hσ : σ = (IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).symm a :=
    ((IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).symm_apply_apply σ).symm
  rw [hσ, frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq
    (CyclotomicField 4 ℚ) 4 (by decide) a]
  have hdiscr : (NumberField.discr (CyclotomicField 4 ℚ)).natAbs = 4 :=
    NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ A := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hA
  have ha : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by decide
  rcases ha a with ha1 | ha3
  · obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 5)
    refine ⟨v, ?_, hv ▸ (by decide : Nat.Prime 5), ?_⟩
    · rw [Set.mem_ofPred_eq, hv, ha1]
      decide
    · rw [hv, hdiscr]
      push_cast
      linarith
  · obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 3)
    refine ⟨v, ?_, hv ▸ (by decide : Nat.Prime 3), ?_⟩
    · rw [Set.mem_ofPred_eq, hv, ha3]
      decide
    · rw [hv, hdiscr]
      push_cast
      linarith

/-- **Sharpness of the leading constant `2` (under standard Lean axioms).** For every `c < 2`, no
prime in
`frobeniusPrimeSet ℚ ℚ 1` satisfies `N(𝔭) ≤ c |d_ℚ|^1`, since `|d_ℚ| = 1` and the least prime
norm is `2`. -/
theorem not_exists_mem_frobeniusPrimeSet_rat_absNorm_lt_two {c : ℝ} (hc : c < 2) :
    ¬ ∃ v ∈ frobeniusPrimeSet ℚ ℚ 1,
        (Ideal.absNorm v.asIdeal : ℝ) ≤ c * ((NumberField.discr ℚ).natAbs : ℝ) ^ (1 : ℝ) := by
  rintro ⟨v, _, hle⟩
  rw [NumberField.discr_rat] at hle
  norm_num at hle
  have h2 : (2 : ℝ) ≤ (Rat.HeightOneSpectrum.natGenerator v : ℝ) := by
    exact_mod_cast (Rat.HeightOneSpectrum.prime_natGenerator v).two_le
  linarith

/-- **Ramification exclusion at `p = 2` in `ℚ(i) / ℚ` (under standard Lean axioms).** Because `2`
ramifies in
`CyclotomicField 4 ℚ`, no conjugacy class `C` of `Gal(CyclotomicField 4 ℚ / ℚ)` contains a
height-one prime of `𝓞 ℚ` with absolute norm at most `2`. -/
theorem not_exists_mem_frobeniusPrimeSet_cyclotomicFour_absNorm_le_two
    (C : ConjClasses (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)) :
    ¬ ∃ v ∈ frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) C, Ideal.absNorm v.asIdeal ≤ 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rintro ⟨v, hv, hle⟩
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  set a : (ZMod 4)ˣ := IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ) σ
  have hσ : σ = (IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).symm a :=
    ((IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).symm_apply_apply σ).symm
  rw [hσ, frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq
    (CyclotomicField 4 ℚ) 4 (by decide) a, Set.mem_ofPred_eq] at hv
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  have hp2 : Ideal.absNorm v.asIdeal = 2 := le_antisymm hle hp.two_le
  rw [hp2] at hv
  have hunit : IsUnit ((2 : ℕ) : ZMod 4) := hv.symm ▸ a.isUnit
  exact absurd hunit (by decide)

/-- **Sharpness beyond `|d_{ℚ(i)}| = 4` for complete splitting (under standard Lean axioms).** In
`CyclotomicField 4 ℚ / ℚ`, the least prime in the trivial Frobenius class `C = 1` is `p = 5`, so
no prime in `frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) 1` has absolute norm at most
`4 = |d_{ℚ(i)}|`. In particular, dropping the factor `2` (or lowering the exponent below
`log 5 / log 4`) fails. -/
theorem not_exists_mem_frobeniusPrimeSet_cyclotomicFour_one_absNorm_le_four :
    ¬ ∃ v ∈ frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) 1, Ideal.absNorm v.asIdeal ≤ 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rintro ⟨v, hv, hle⟩
  have h1 : (1 : ConjClasses (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)) =
      ConjClasses.mk ((IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).symm 1) := by
    rw [map_one]
    rfl
  rw [h1, frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq
    (CyclotomicField 4 ℚ) 4 (by decide) 1, Set.mem_ofPred_eq, Units.val_one] at hv
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := hp.two_le
  interval_cases h : Ideal.absNorm v.asIdeal
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact absurd hp (by decide)

end StandardAxiomsWitnesses

/-! ### 2. Effective Chebotarev least-prime theorem (Lagarias–Montgomery–Odlyzko 1979) -/

/-- **Effective Chebotarev least-prime theorem** (Lagarias–Montgomery–Odlyzko 1979,
*Invent. Math.* 54, 271–296): there exists an absolute constant `A > 0` such that for
every finite Galois extension `L / K` of algebraic number fields and every conjugacy class `C` in
`Gal(L / K)`, there exists a height-one prime ideal `v ∈ frobeniusPrimeSet K L C` of `𝓞 K`
(unramified in `L` with Artin symbol `C`) whose absolute norm `Ideal.absNorm v.asIdeal` is a
rational prime (equivalently, `v` has residue degree `1` over `ℚ`) satisfying
`Ideal.absNorm v.asIdeal ≤ 2 * |d_L|^A`. -/
theorem lagariasMontgomeryOdlyzko_least_prime.{u, v} :
  ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)),
      ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
        Nat.Prime (Ideal.absNorm v.asIdeal) ∧
        (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * ((NumberField.discr L).natAbs : ℝ) ^ A :=
  lagariasMontgomeryOdlyzko_least_prime_proved.{u, v}

/-! ### 3. Corollaries for complete splitting and quadratic fields -/

/-- **Effective least completely split prime ideal.** There exists an absolute constant `A > 0`
such that for every finite Galois extension `L / K` of number fields, there exists a height-one
prime `v` of `𝓞 K` that splits completely in `L` (`(v.asIdeal.primesOver (𝓞 L)).ncard = [L : K]`),
has prime absolute norm, and satisfies `N(v) ≤ 2 |d_L|^A`. -/
theorem exists_splitCompletely_absNorm_le.{u, v} :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsGalois K L],
        ∃ v : HeightOneSpectrum (𝓞 K),
          (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L ∧
          Nat.Prime (Ideal.absNorm v.asIdeal) ∧
          (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * ((NumberField.discr L).natAbs : ℝ) ^ A := by
  obtain ⟨A, hA, hLMO⟩ := lagariasMontgomeryOdlyzko_least_prime.{u, v}
  refine ⟨A, hA, fun K L _ _ _ _ _ _ ↦ ?_⟩
  obtain ⟨v, hv, hprime, hle⟩ := hLMO K L 1
  exact ⟨v, mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp hv, hprime, hle⟩

/-- **Effective least inert rational prime in a quadratic field.** There exists an absolute
constant `A > 0` such that every quadratic number field `K` (`[K : ℚ] = 2`) admits a rational
prime `p ≤ 2 |d_K|^A` that remains inert in `K` (meaning `p 𝓞 K = Ideal.span {(p : 𝓞 K)}` is a
prime ideal of `𝓞 K`). -/
theorem exists_prime_inert_quadratic_le.{u} :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
        ∃ p : ℕ, p.Prime ∧ (Ideal.span {(p : 𝓞 K)}).IsPrime ∧
          (p : ℝ) ≤ 2 * ((NumberField.discr K).natAbs : ℝ) ^ A := by
  classical
  obtain ⟨A, hA, hLMO⟩ := lagariasMontgomeryOdlyzko_least_prime.{0, u}
  refine ⟨A, hA, fun K _ _ hK ↦ ?_⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hK]
  have hnt : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hord : orderOf σ = 2 := by
    have hsq : σ ^ 2 = 1 := by
      rw [← hcard]
      exact pow_card_eq_one'
    exact orderOf_eq_prime hsq hσ
  obtain ⟨v, hv, hp, hle⟩ := hLMO ℚ K (ConjClasses.mk σ)
  set p := Ideal.absNorm v.asIdeal
  obtain ⟨⟨Q, hQprime, hQover⟩, hFrob⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have : Q.IsPrime := hQprime
  have : Q.LiesOver v.asIdeal := hQover
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hf : Q.inertiaDeg ℤ = 2 := by
    rw [Ideal.inertiaDeg_eq_orderOf Q ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hFrob),
      hord]
  have hncard : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1 := by
    have hmul := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt
      (K := K) (p := p) Q
    rw [hf, hK] at hmul
    omega
  have hprimes : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) = {Q} := by
    obtain ⟨Q', hQ'⟩ := Set.ncard_eq_one.mp hncard
    have hmem : Q ∈ ({Q'} : Set (Ideal (𝓞 K))) := hQ' ▸ ⟨hQprime, inferInstance⟩
    rw [← Set.mem_singleton_iff.mp hmem] at hQ'
    exact hQ'
  have he : Q.ramificationIdx ℤ = 1 := by
    rw [← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int Q]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hmap : (Ideal.span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) = Q := by
    have : Fact p.Prime := ⟨hp⟩
    have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simpa using hp.ne_zero
    rw [Ideal.map_algebraMap_eq_finsetProd_pow hp0, Set.toFinset_congr hprimes]
    simp [he]
  have hspan : Ideal.span {(p : 𝓞 K)} = Q := by
    simpa [Ideal.map_span] using hmap
  exact ⟨p, hp, hspan ▸ hQprime, hle⟩

/-- **Effective least split rational prime in a quadratic field.** There exists an absolute
constant `A > 0` such that every quadratic number field `K` (`[K : ℚ] = 2`) admits a rational
prime `p ≤ 2 |d_K|^A` that splits completely in `K` (there are two distinct prime ideals of `𝓞 K`
lying over `(p)`). -/
theorem exists_prime_split_quadratic_le.{u} :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
        ∃ p : ℕ, p.Prime ∧
          ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2 ∧
          (p : ℝ) ≤ 2 * ((NumberField.discr K).natAbs : ℝ) ^ A := by
  obtain ⟨A, hA, hsplit⟩ := exists_splitCompletely_absNorm_le.{0, u}
  refine ⟨A, hA, fun K _ _ hK ↦ ?_⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨v, hncard, hp, hle⟩ := hsplit ℚ K
  set p := Ideal.absNorm v.asIdeal
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 K)))
  have : Q.IsPrime := hQprime
  have : Q.LiesOver v.asIdeal := hQover
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hunder : Q.under (𝓞 ℚ) = v.asIdeal := (Q.over_def v.asIdeal).symm
  have heq : v.asIdeal.primesOver (𝓞 K) = (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
    rw [← hunder]
    exact Ideal.primesOver_under_ringOfIntegers_rat_eq Q
  rw [heq, hK] at hncard
  exact ⟨p, hp, hncard, hle⟩

end NumberField.Chebotarev

namespace TauCeti.ClassFieldTheory

open TauCeti.GlobalNumberFields

/-! ### 4. standard Lean axioms Hilbert and narrow Hilbert discriminant identities -/

section ClassFieldDiscriminant

variable {K : Type} [Field K] [NumberField K]

attribute [local instance] FractionRing.liftAlgebra in
private lemma natAbs_discr_of_relDiscr_eq_one {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (hrel : TauCeti.relDiscr (𝓞 K) (𝓞 L) = 1) :
    (NumberField.discr L).natAbs = (NumberField.discr K).natAbs ^ Module.finrank K L := by
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 L)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers K,
    ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, hrel, Ideal.one_eq_top,
    Ideal.relNorm_top, ← Ideal.one_eq_top, mul_one] at htower
  have habs := congrArg Ideal.absNorm htower
  simpa only [map_pow, Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply,
    Int.natAbs_natCast] using habs

/-- **The relative discriminant of the narrow Hilbert class field `H_K^+ / K` is the unit ideal
`1` (`⊤`)** (under standard Lean axioms): since `H_K^+ = rayClassField (narrowModulus K)` is
unramified at all finite
places, every character conductor at `narrowModulus K` has trivial finite part. -/
@[simp]
theorem relDiscr_narrowHilbertClassField :
    TauCeti.relDiscr (𝓞 K) (𝓞 (narrowHilbertClassField K)) = 1 := by
  change TauCeti.relDiscr (𝓞 K) (𝓞 (rayClassField (narrowModulus K))) = 1
  rw [relDiscr_rayClassField_eq_finprod_finitePart_conductor]
  refine finprod_eq_one_of_forall_eq_one fun η ↦ ?_
  have hdvd : η.conductor.finitePart ∣ (narrowModulus K).finitePart := η.conductor_dvd.1
  rw [narrowModulus_finitePart] at hdvd
  rw [Ideal.one_eq_top]
  exact top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd)

/-- **Absolute discriminant of the Hilbert class field** (under standard Lean axioms):
`|d_{H_K}| = |d_K|^{h_K}`. -/
theorem natAbs_discr_hilbertClassField :
    (NumberField.discr (hilbertClassField K)).natAbs =
      (NumberField.discr K).natAbs ^ NumberField.classNumber K := by
  have hdeg : Module.finrank K (hilbertClassField K) = NumberField.classNumber K := by
    rw [← IsGalois.card_aut_eq_finrank,
      Nat.card_congr (hilbertClassArtinEquiv K).symm.toEquiv,
      NumberField.classNumber, Nat.card_eq_fintype_card]
  rw [natAbs_discr_of_relDiscr_eq_one (relDiscr_hilbertClassField K), hdeg]

/-- **Absolute discriminant of the narrow Hilbert class field** (under standard Lean axioms):
`|d_{H_K^+}| = |d_K|^{h_K^+}` where `h_K^+ = Nat.card (NarrowClassGroup K)`. -/
theorem natAbs_discr_narrowHilbertClassField :
    (NumberField.discr (narrowHilbertClassField K)).natAbs =
      (NumberField.discr K).natAbs ^ Nat.card (NarrowClassGroup K) := by
  have hdeg : Module.finrank K (narrowHilbertClassField K) = Nat.card (NarrowClassGroup K) := by
    rw [← IsGalois.card_aut_eq_finrank,
      Nat.card_congr (narrowHilbertClassArtinEquiv K).symm.toEquiv]
  rw [natAbs_discr_of_relDiscr_eq_one relDiscr_narrowHilbertClassField, hdeg]

end ClassFieldDiscriminant

/-! ### 5. Effective least prime ideals in ideal classes and narrow ideal classes -/

/-- **Effective least prime ideal in an ideal class.** There exists an absolute constant `A > 0`
such that for every number field `K` and every ideal class `c : ClassGroup (𝓞 K)`, there exists
a height-one prime ideal `v ∈ classGroupPrimeSet K c` with prime absolute norm satisfying
`N(v) ≤ 2 |d_K|^{A h_K}`. -/
theorem exists_mem_classGroupPrimeSet_absNorm_le :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type) [Field K] [NumberField K] (c : ClassGroup (𝓞 K)),
        ∃ v ∈ classGroupPrimeSet K c,
          Nat.Prime (Ideal.absNorm v.asIdeal) ∧
          (Ideal.absNorm v.asIdeal : ℝ) ≤
            2 * ((NumberField.discr K).natAbs : ℝ) ^ (A * (NumberField.classNumber K : ℝ)) := by
  obtain ⟨A, hA, hLMO⟩ := NumberField.Chebotarev.lagariasMontgomeryOdlyzko_least_prime.{0, 0}
  refine ⟨A, hA, fun K _ _ c ↦ ?_⟩
  obtain ⟨v, hv, hp, hle⟩ :=
    hLMO K (hilbertClassField K) (ConjClasses.mk (hilbertClassArtinEquiv K c))
  rw [← classGroupPrimeSet_eq_frobeniusPrimeSet] at hv
  refine ⟨v, hv, hp, ?_⟩
  rw [natAbs_discr_hilbertClassField, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (NumberField.classNumber K : ℝ) A] at hle
  exact hle

/-- **Effective least prime ideal in a narrow ideal class.** There exists an absolute constant
`A > 0` such that for every number field `K` and every narrow ideal class `c : NarrowClassGroup K`,
there exists a height-one prime ideal `v ∈ narrowClassGroupPrimeSet K c` with prime absolute norm
satisfying `N(v) ≤ 2 |d_K|^{A h_K^+}` where `h_K^+ = Nat.card (NarrowClassGroup K)`. -/
theorem exists_mem_narrowClassGroupPrimeSet_absNorm_le :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type) [Field K] [NumberField K] (c : NarrowClassGroup K),
        ∃ v ∈ narrowClassGroupPrimeSet K c,
          Nat.Prime (Ideal.absNorm v.asIdeal) ∧
          (Ideal.absNorm v.asIdeal : ℝ) ≤
            2 * ((NumberField.discr K).natAbs : ℝ) ^
              (A * (Nat.card (NarrowClassGroup K) : ℝ)) := by
  obtain ⟨A, hA, hLMO⟩ := NumberField.Chebotarev.lagariasMontgomeryOdlyzko_least_prime.{0, 0}
  refine ⟨A, hA, fun K _ _ c ↦ ?_⟩
  obtain ⟨v, hv, hp, hle⟩ :=
    hLMO K (narrowHilbertClassField K) (ConjClasses.mk (narrowHilbertClassArtinEquiv K c))
  rw [← narrowClassGroupPrimeSet_eq_frobeniusPrimeSet] at hv
  refine ⟨v, hv, hp, ?_⟩
  rw [natAbs_discr_narrowHilbertClassField, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (Nat.card (NarrowClassGroup K) : ℝ) A] at hle
  exact hle

end TauCeti.ClassFieldTheory

end
