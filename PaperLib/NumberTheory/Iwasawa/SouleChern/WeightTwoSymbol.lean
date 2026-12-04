/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction

/-!
# Unramified Weight-Two Galois Symbols, Tame Inflation, and Coprime Cokernel Transfer

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems) the weight-$2$ Galois symbol
surjectivity, prime-locus residue coprimality, higher-weight $S$-ramified inflation injectivity, and
untensored `HasFactorialCoker` descent infrastructure for cyclotomic étale Chern characters:

1. **Prime-Above-$r$ Ramification Locus Bounds and Residue Power Coprimality**:
   combines `primeAboveLocus_finite_and_card_le` with `primeAboveLocus_eq_primesAboveSet` to
   establish finiteness and
   `[E : ℚ]`-cardinality bounds on `primesAboveSet E r`, prime-to-$r$ coprimality of
   `(Nat.card (𝓞 E ⧸ v.asIdeal)) ^ k - 1` at primes $v \mid r$, and invertibility of `(r ^ m : E)`
   in every number field `E`.
2. **All-Prime-Power Weight-$2$ Galois Symbol Surjectivity and Higher-Weight Inflation**:
   exposes unconditional surjectivity of `algebraicK2ModGaloisSymbol E (r ^ m)` and
   `dwyerFriedlanderWeightTwoChernMod E (r ^ m)`
   (`surjective_weightTwo_galois_and_dwyerFriedlander`)
   across all levels `m : ℕ` for odd primes `r ≠ 2`,
   together with unconditional injectivity and Lagrange cardinality divisibility of $S$-ramified
   place inflation for all weights `2 ≤ i`.
3. **Untensored Weight-$2$ Surjectivity and Coprime-Image Transfer to `MinLocusPadicH2`**:
   upgrades any surjective $\mathbb{Z}_r$-tensored tame-kernel Chern map onto
   `MinLocusPadicH2 E r 2` (given finite $K_2(\mathcal{O}_E)$ and integral-to-tame-kernel
   exactness) to a surjective untensored homomorphism `Additive (AlgebraicK2 (𝓞 E)) →+
   MinLocusPadicH2 E r 2` satisfying `HasFactorialCoker M` for all `2 ≤ M`, and proves transfer of
   `HasFactorialCoker` along any homomorphism `f : K' →+ K` hitting `d`-multiples for
   `Nat.Coprime d r`.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
open scoped BigOperators NumberField TensorProduct Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoSymbol
open PaperLib.Algebra.KTheory (AlgebraicK2)

universe u

/-! ### 1. Prime-Above-$r$ Ramification Locus and Residue Power Coprimality -/

/-- Finiteness and `[E : ℚ]`-cardinality bound on `primesAboveSet E r`
(`\label{prop:sc-wts-primes}`). -/
theorem primesAboveSet_finite_and_card_le
    (E : Type) [Field E] [NumberField E] (r : ℕ) [Fact r.Prime] :
    (primesAboveSet E r).Finite ∧ Nat.card (primesAboveSet E r) ≤ Module.finrank ℚ E := by
  rw [← primeAboveLocus_eq_primesAboveSet]
  exact primeAboveLocus_finite_and_card_le E r

/-- Prime-to-$r$ coprimality of `(Nat.card (𝓞 E ⧸ v.asIdeal)) ^ k - 1` for `v ∈ primesAboveSet E r`
and `1 ≤ k` (`\label{prop:sc-wts-primes}`). -/
theorem residue_pow_sub_one_coprime
    (E : Type) [Field E] [NumberField E] (r : ℕ) [Fact r.Prime]
    (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ primesAboveSet E r) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (Nat.card (𝓞 E ⧸ v.asIdeal)) ^ k - 1 ∧
      Nat.Coprime ((Nat.card (𝓞 E ⧸ v.asIdeal)) ^ k - 1) r := by
  rw [← primeAboveLocus_eq_primesAboveSet] at hv
  exact coprime_pow_sub_one_of_mem_primeAboveLocus E r v hv hk

/-- Every prime power `(r ^ m : ℕ)` casts to a unit in any characteristic-zero number field `E`
(`\label{prop:sc-wts-primes}`). -/
theorem isUnit_primePow_in_field (E : Type u) [Field E] [NumberField E]
    (r : ℕ) [hr : Fact r.Prime] (m : ℕ) :
    IsUnit ((r ^ m : ℕ) : E) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero m hr.out.ne_zero))

/-! ### 2. All-Prime-Power Weight-$2$ Galois Symbol Surjectivity and Tame Inflation -/

/-- **Unconditional All-Prime-Power Weight-$2$ Galois Symbol and Dwyer–Friedlander Surjectivity**:
for every base-universe number field `E : Type`, odd prime `r ≠ 2`, and level `m : ℕ`, both
`algebraicK2ModGaloisSymbol E (r ^ m)` and `dwyerFriedlanderWeightTwoChernMod E (r ^ m)` are
surjective (`\label{thm:sc-wts-symbol-surj}`). -/
theorem surjective_weightTwo_galois_and_dwyerFriedlander
    (E : Type) [Field E] [NumberField E] (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (m : ℕ) :
    Function.Surjective (QuillenChernSurjection.algebraicK2ModGaloisSymbol E (r ^ m)
        (isUnit_primePow_in_field E r m)) ∧
      Function.Surjective (QuillenChernSurjection.dwyerFriedlanderWeightTwoChernMod E (r ^ m)
        (isUnit_primePow_in_field E r m)) :=
  Iwasawa.surjective_algebraicK2ModGaloisSymbol_oddPrimePow E hr2 m
    (isUnit_primePow_in_field E r m)

/-- **Unconditional Higher-Weight ($2 \le i$) $S$-Ramified Inflation Injectivity**:
for every number field `E : Type u`, prime `r`, weight `2 ≤ i`, and place set
`S ⊇ primesAboveSet E r`, both `sRamifiedPlaceInflation` (into `S`) and `sRamifiedPadicInflation`
(into `Field.absoluteGaloisGroup E`) are injective at weight `(i : ℤ)`
(`\label{thm:sc-wts-symbol-surj}`). -/
theorem injective_higherWeight_sRamifiedInflation
    (E : Type u) [Field E] [NumberField E] (r : ℕ) [Fact r.Prime] {i : ℕ} (hi : 2 ≤ i)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSr : primesAboveSet E r ⊆ S) :
    Function.Injective
        (InverseLimitChern.sRamifiedPlaceInflation r E Set.Subset.rfl hSr (i : ℤ)) ∧
      Function.Injective
        (InverseLimitChern.sRamifiedPadicInflation r E (primesAboveSet E r)
          Set.Subset.rfl (i : ℤ)) := by
  have hne1 : (i : ℤ) ≠ 1 := by omega
  have hinj :=
    Iwasawa.injective_and_dvd_card_sRamifiedPlaceInflation r E Set.Subset.rfl hSr hne1
  exact ⟨hinj.1, hinj.2.1⟩

/-! ### 3. Untensored Weight-$2$ `HasFactorialCoker` Descent and Coprime-Image Transfer -/

/-- **Untensored Weight-$2$ Surjectivity and `HasFactorialCoker` Synthesis**:
when `PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 E)` is finite with integral-to-tame-kernel
surjectivity and
`Φ₀ : (ℤ_[r] ⊗[ℤ] algebraicK2TameKernel (𝓞 E) E) →+ MinLocusPadicH2 E r 2` is surjective,
`MinLocusPadicH2 E r 2` is finite and receives a surjective homomorphism `ch₂` from
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 E))` satisfying `HasFactorialCoker M ch₂` for
every `2 ≤ M`
(`\label{thm:sc-wts-untensored}`). -/
theorem exists_untensored_weightTwo_factorialCoker
    (E : Type u) [Field E] [NumberField E] (r : ℕ) [Fact r.Prime]
    (hFinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 E)))
    (hLoc : (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 E) E).range =
      QuillenChernSurjection.algebraicK2TameKernel (𝓞 E) E)
    (Φ₀ : (ℤ_[r] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 E) E) →+
      MinLocusPadicH2 E r 2)
    (hSurjΦ₀ : Function.Surjective Φ₀) :
    Finite (MinLocusPadicH2 E r 2) ∧
      ∃ ch₂ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 E)) →+ MinLocusPadicH2 E r 2,
        Function.Surjective ch₂ ∧ ∀ {M : ℕ}, 2 ≤ M → HasFactorialCoker M ch₂ := by
  obtain ⟨hFinH2, ch₂, hSurj⟩ :=
    (Iwasawa.surjective_etaleChern_and_untensored_descent r E).2 hFinK2 hLoc Φ₀ hSurjΦ₀
  exact ⟨hFinH2, ch₂, hSurj, fun {M} hM ↦ ⟨hM, fun y ↦ hSurj (M.factorial • y)⟩⟩

/-- **Coprime-Image Pullback Transfer of `HasFactorialCoker` into `MinLocusPadicH2`**:
if `f : K' →+ K` hits every `d`-multiple in `K` for `Nat.Coprime d r`, and
`ch : K →+ MinLocusPadicH2 F₀ r w` satisfies `HasFactorialCoker M ch`, then rescaling `ch.comp f`
by `(d : ℤ_[r])⁻¹` yields `ch' : K' →+ MinLocusPadicH2 F₀ r w` satisfying `d • ch' z = ch (f z)`
and `HasFactorialCoker M ch'` (`\label{thm:sc-wts-untensored}`). -/
theorem exists_pullback_factorialCoker_of_coprime_coker
    {K' K : Type*} [AddCommGroup K'] [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {d M : ℕ} (hcop : Nat.Coprime d r) (f : K' →+ K) (hf : ∀ x : K, d • x ∈ f.range)
    (ch : K →+ MinLocusPadicH2 F₀ r w) (hcoker : HasFactorialCoker M ch) :
    ∃ ch' : K' →+ MinLocusPadicH2 F₀ r w,
      (∀ z : K', d • ch' z = ch (f z)) ∧ HasFactorialCoker M ch' := by
  obtain ⟨hM, hrange⟩ := (hasFactorialCoker_iff M ch).mp hcoker
  refine exists_rescaled_chern_of_coprime_multiple F₀ r w hcop hM (ch.comp f) fun y ↦ ?_
  obtain ⟨x, hx⟩ := hrange y
  obtain ⟨z, hz⟩ := hf x
  refine ⟨z, ?_⟩
  change ch (f z) = (d * M.factorial) • y
  rw [hz, map_nsmul, hx, mul_nsmul']

/-! ### 4. Concrete Ground Producers over `ℚ` at `r = 3` -/

/-- Concrete ground verification over `ℚ` at `r = 3` exercising
`surjective_weightTwo_galois_and_dwyerFriedlander` and `injective_higherWeight_sRamifiedInflation`
(`\label{prop:sc-wts-ground}`). -/
theorem ground_unramified_weight_two :
    Function.Surjective (QuillenChernSurjection.algebraicK2ModGaloisSymbol ℚ (3 ^ 2)
        (isUnit_primePow_in_field ℚ 3 2)) ∧
      Function.Surjective (QuillenChernSurjection.dwyerFriedlanderWeightTwoChernMod ℚ (3 ^ 2)
        (isUnit_primePow_in_field ℚ 3 2)) ∧
      Function.Injective (InverseLimitChern.sRamifiedPadicInflation 3 ℚ
        (primesAboveSet ℚ 3) Set.Subset.rfl 3) :=
  ⟨(surjective_weightTwo_galois_and_dwyerFriedlander ℚ 3 (by omega) 2).1,
    (surjective_weightTwo_galois_and_dwyerFriedlander ℚ 3 (by omega) 2).2,
    (injective_higherWeight_sRamifiedInflation ℚ 3 (by omega : 2 ≤ 3) Set.Subset.rfl).2⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoSymbol
