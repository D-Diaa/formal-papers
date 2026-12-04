/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent

import PaperLib.NumberTheory.Iwasawa.SouleChern.UnramifiedSymbolLimit

/-!
# Odd-Prime Weight-Two Étale Chern Descent and Factorial Cokernel Synthesis

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the weight-`2` odd-prime Tate–Soulé étale Chern character on algebraic $K_2$ of number-field rings
of integers:

1. **Integral-to-Tame $\mathbb{Z}_r$-Tensor Comparison (`intToTamePadicTensor`)**:
   maps `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` canonically into
   `ℤ_[r] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` via `x ↦ (1 : ℤ_[r]) ⊗ₜ[ℤ] intTameHom (𝓞 F) F x`,
   and proves surjectivity whenever `PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)` is finite and
   `(algebraicK2IntegralMap (𝓞 F) F).range = algebraicK2TameKernel (𝓞 F) F`.
2. **Topological Nakayama Finite Generation and Factorial Cokernel Transfer
   (`moduleFinite_minLocusPadicH2`, `nakayama_coker_minLocusPadicH2`,
   `hasFactorialCoker_of_surjective`)**:
   establishes `Module.Finite ℤ_[r] (MinLocusPadicH2 F r i)` across `Type u`, specializes
   `nakayama_coker_descent` to `MinLocusPadicH2 F₀ r i`, and upgrades any surjective additive
   homomorphism to `HasFactorialCoker M` (`2 ≤ M`).
3. **Odd-Prime Weight-Two Étale Chern Synthesis (`oddPrime_surjective_tameTensor_chern`,
   `oddPrime_weightTwo_chern_of_tameRange`, `oddPrime_weightTwo_chern_of_isTameExact`)**:
   combines `surjective_tmul_and_card` and `UnramifiedSymbolLimit.unramified_symbol_limit` to
   construct for every odd prime `r ≠ 2` a surjective homomorphism
   `ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2`
   satisfying
   `HasFactorialCoker 4 ch`.
-/

public noncomputable section

open IsDedekindDomain NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open scoped BigOperators NumberField TensorProduct
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoChern
open PaperLib.Algebra.KTheory (AlgebraicK2)

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

universe u

/-- Scoped primality witness for `r = 2` (`\label{prop:sc-wtc-ground}`). -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Scoped primality witness for `r = 3` (`\label{prop:sc-wtc-ground}`). -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨Nat.prime_three⟩

/-! ### 1. Integral-to-Tame $\mathbb{Z}_r$-Tensor Comparison and Surjective Cokernel Upgrade -/

/-- Canonical additive homomorphism from `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))`
into
`ℤ_[r] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` sending `x` to
`(1 : ℤ_[r]) ⊗ₜ[ℤ] intTameHom (𝓞 F) F x` (`\label{def:sc-wtc-tensor-map}`). -/
@[expose] def intToTamePadicTensor (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+
      (ℤ_[r] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
  (TensorProduct.mk ℤ ℤ_[r]
      (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) 1).toAddMonoidHom.comp
    (intTameHom (𝓞 F) F)

/-- Pointwise evaluation of `intToTamePadicTensor F r` (`\label{def:sc-wtc-tensor-map}`). -/
@[simp]
theorem intToTamePadicTensor_apply (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime]
    (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) :
    intToTamePadicTensor F r x = (1 : ℤ_[r]) ⊗ₜ[ℤ] intTameHom (𝓞 F) F x :=
  rfl

/-- Every surjective additive homomorphism `ch : K →+ H` satisfies `HasFactorialCoker M ch` for
all `2 ≤ M` (`\label{prop:sc-wtc-coker-surj}`). -/
theorem hasFactorialCoker_of_surjective {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    {M : ℕ} (hM : 2 ≤ M) {ch : K →+ H} (hsurj : Function.Surjective ch) :
    HasFactorialCoker M ch := by
  rw [hasFactorialCoker_iff]
  refine ⟨hM, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (M.factorial • y)
  exact ⟨x, hx⟩

/-- Surjectivity of `intToTamePadicTensor F r` when `PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)` is
finite and
`algebraicK2IntegralMap (𝓞 F) F` has range `algebraicK2TameKernel (𝓞 F) F`
(`\label{prop:sc-wtc-coker-surj}`). -/
theorem surjective_intToTamePadicTensor_of_finite_and_range (F : Type u) [Field F] [NumberField F]
    (r : ℕ) [Fact r.Prime] (hFinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)))
    (hRange : (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 F) F).range =
      QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :
    Function.Surjective (intToTamePadicTensor F r) := by
  have hSurjInt : Function.Surjective (intTameHom (𝓞 F) F) := by
    rintro ⟨y, hy⟩
    have hyRange : y ∈ (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 F) F).range :=
      hRange.symm ▸ hy
    obtain ⟨x, hx⟩ := hyRange
    exact ⟨x, Subtype.ext hx⟩
  have hFinAdd : Finite (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) :=
    Additive.toMul.finite_iff.mpr hFinK2
  have hFinTame : Finite (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    @Finite.of_surjective _ _ hFinAdd (intTameHom (𝓞 F) F) hSurjInt
  have hSurjTmul : Function.Surjective
      (fun t : QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F ↦ (1 : ℤ_[r]) ⊗ₜ[ℤ] t) :=
    (@surjective_tmul_and_card.{u} r _
      (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) _ hFinTame).1
  exact hSurjTmul.comp hSurjInt

/-! ### 2. Topological Nakayama Finite Generation on `MinLocusPadicH2` -/

/-- Unconditional finite generation of `MinLocusPadicH2 F r i` as a `ℤ_[r]`-module across every
number field `F : Type u`, prime `r`, and integer weight `i : ℤ`
(`\label{thm:sc-wtc-nakayama}`). -/
theorem moduleFinite_minLocusPadicH2 (F : Type u) [Field F] [NumberField F] (r : ℕ)
    [Fact r.Prime] (i : ℤ) :
    Module.Finite ℤ_[r] (MinLocusPadicH2 F r i) := by
  let χ := unramifiedOutsideCyclotomicChar r F (primesAboveSet F r) Set.Subset.rfl
  have hFinMod : Finite (MinLocusModOneH2 F r i) :=
    (finite_and_natCard_modQuot_padicH2_le F r i).1
  exact moduleFinite_h2_of_finite_mod χ i hFinMod

/-- Specialization of `nakayama_coker_descent` to `MinLocusPadicH2 F₀ r i` from any finite additive
group `K`: mod-`r^m` factorial surjectivity across all `m : ℕ` yields finiteness of
`MinLocusPadicH2 F₀ r i`, `HasFactorialCoker M ch`, and surjectivity for `M < r`
(`\label{thm:sc-wtc-nakayama}`). -/
theorem nakayama_coker_minLocusPadicH2 (F₀ : Type) [Field F₀]
    [NumberField F₀] (r : ℕ) [Fact r.Prime] (i : ℤ) {K : Type} [AddCommGroup K] [Finite K]
    {M : ℕ} (ch : K →+ MinLocusPadicH2 F₀ r i) (hM : 2 ≤ M)
    (hMod : ∀ (m : ℕ) (y : MinLocusPadicH2 F₀ r i),
      ∃ (x : K) (z : MinLocusPadicH2 F₀ r i), M.factorial • y = ch x + (r ^ m) • z) :
    Finite (MinLocusPadicH2 F₀ r i) ∧
      HasFactorialCoker M ch ∧
      (M < r → Function.Surjective ch ∧
        (Nat.Coprime r (Nat.card K) → Subsingleton (MinLocusPadicH2 F₀ r i))) := by
  have _ : Module.Finite ℤ_[r] (MinLocusPadicH2 F₀ r i) :=
    moduleFinite_minLocusPadicH2 F₀ r i
  obtain ⟨hFinH, hCoker⟩ := nakayama_coker_descent r ch hM hMod
  exact ⟨hFinH, hCoker, fun hlt ↦ surj_vanish_of_lt r ch hCoker hlt⟩

/-! ### 3. Odd-Prime Weight-Two Étale Chern Surjection and Factorial Cokernel Synthesis -/

/-- Surjective additive homomorphism from `ℤ_[r] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` onto
`MinLocusPadicH2 F r 2` for every `F : Type u` and odd prime `r ≠ 2`
(`\label{thm:sc-wtc-odd-chern}`). -/
theorem oddPrime_surjective_tameTensor_chern
    (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) :
    ∃ Φ₀ : (ℤ_[r] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) →+
        MinLocusPadicH2 F r 2,
      Function.Surjective Φ₀ :=
  UnramifiedSymbolLimit.unramified_symbol_limit F r hr2

/-- **Odd-Prime Weight-Two Étale Chern Synthesis from Tame-Kernel Range**:
given `Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))` and
`(algebraicK2IntegralMap (𝓞 F₀) F₀).range = algebraicK2TameKernel (𝓞 F₀) F₀`, every odd prime
`r ≠ 2` admits finiteness of `MinLocusPadicH2 F₀ r 2` and an untensored surjective homomorphism
`ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2` satisfying
`HasFactorialCoker 4 ch` (`\label{thm:sc-wtc-odd-chern}`). -/
theorem oddPrime_weightTwo_chern_of_tameRange
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (hFinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)))
    (hTameRange : (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 F₀) F₀).range =
      QuillenChernSurjection.algebraicK2TameKernel (𝓞 F₀) F₀)
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) :
    Finite (MinLocusPadicH2 F₀ r 2) ∧
      ∃ ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2,
        Function.Surjective ch ∧ HasFactorialCoker 4 ch := by
  obtain ⟨Φ₀, hSurjΦ₀⟩ := oddPrime_surjective_tameTensor_chern F₀ r hr2
  let ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2 :=
    Φ₀.comp (intToTamePadicTensor F₀ r)
  have hSurjCh : Function.Surjective ch :=
    hSurjΦ₀.comp (surjective_intToTamePadicTensor_of_finite_and_range F₀ r hFinK2 hTameRange)
  have _ : Finite (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))) :=
    Additive.toMul.finite_iff.mpr hFinK2
  have hMod : ∀ (m : ℕ) (y : MinLocusPadicH2 F₀ r 2),
      ∃ (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))) (z : MinLocusPadicH2 F₀ r 2),
        (4 : ℕ).factorial • y = ch x + (r ^ m) • z := fun _ y ↦ by
    obtain ⟨x, hx⟩ := hSurjCh ((4 : ℕ).factorial • y)
    exact ⟨x, 0, by rw [hx, smul_zero, add_zero]⟩
  obtain ⟨hFinH2, hCoker, -⟩ :=
    nakayama_coker_minLocusPadicH2 F₀ r 2 ch (by norm_num : 2 ≤ 4) hMod
  exact ⟨hFinH2, ch, hSurjCh, hCoker⟩

/-- **Odd-Prime Weight-Two Étale Chern Synthesis from `IsTameExact`**:
combines `IsTameExact (𝓞 F₀) F₀ ∅` and `Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))` with
`oddPrime_weightTwo_chern_of_tameRange` across all odd primes `r ≠ 2`
(`\label{thm:sc-wtc-odd-chern}`). -/
theorem oddPrime_weightTwo_chern_of_isTameExact
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (hFinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)))
    (hEx : IsTameExact (𝓞 F₀) F₀ ∅)
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) :
    Finite (MinLocusPadicH2 F₀ r 2) ∧
      ∃ ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2,
        Function.Surjective ch ∧ HasFactorialCoker 4 ch :=
  oddPrime_weightTwo_chern_of_tameRange F₀ hFinK2
    (range_integralMap_of_isTameExact hEx) r hr2

/-! ### 4. Concrete Rational Ground Verification (`F₀ = ℚ`, `r = 3` and `r = 2`) -/

/-- Closed ground verification over `ℚ` exercising `3`-adic annihilation vs dyadic nontriviality of
`intToTamePadicTensor ℚ` on `ratIntGen`, surjectivity of `intToTamePadicTensor ℚ 3`, and
`hasFactorialCoker_of_surjective` (`\label{prop:sc-wtc-ground}`). -/
theorem ground_weightTwo_chern :
    intToTamePadicTensor ℚ 3 ratIntGen = 0 ∧
      intToTamePadicTensor ℚ 2 ratIntGen ≠ 0 ∧
      Function.Surjective (intToTamePadicTensor ℚ 3) ∧
      HasFactorialCoker 4 (0 : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)) →+ PUnit) := by
  have hSub3 : Subsingleton
      (ℤ_[3] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    (QuillenChernSurjection.oddPrime_subsingleton_rat_tameKernel_completions
      3 (by norm_num) 1).2.2.2.1
  have hZero3 : intToTamePadicTensor ℚ 3 ratIntGen = 0 :=
    @Subsingleton.elim _ hSub3 _ _
  have hNe2 : intToTamePadicTensor ℚ 2 ratIntGen ≠ 0 := by
    intro h0
    have hEq : intToTamePadicTensor ℚ 2 ratIntGen =
        QuillenChernSurjection.ratDyadicPadicTensorProducer :=
      rfl
    exact QuillenChernSurjection.dyadic_nontrivial_and_card_padicTensor_rat_tameKernel.2.1
      (hEq.symm.trans h0)
  have hFinTameQ : Finite (QuillenChernSurjection.algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Nat.finite_of_card_ne_zero (by
      rw [(QuillenChernSurjection.oddPrime_subsingleton_rat_tameKernel_completions
        3 (by norm_num) 1).1]
      norm_num)
  have hFinK2Q : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)) :=
    (finite_card_fg_of_isTameExact isTameExact_ratInt_empty).1.mpr hFinTameQ
  have hSurj3 : Function.Surjective (intToTamePadicTensor ℚ 3) :=
    surjective_intToTamePadicTensor_of_finite_and_range ℚ 3 hFinK2Q
      (range_integralMap_of_isTameExact isTameExact_ratInt_empty)
  have hCoker : HasFactorialCoker 4 (0 : Additive (AlgebraicK2 (𝓞 ℚ)) →+ PUnit) :=
    hasFactorialCoker_of_surjective (by norm_num : 2 ≤ 4) fun u ↦ ⟨0, Subsingleton.elim _ u⟩
  exact ⟨hZero3, hNe2, hSurj3, hCoker⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoChern

end
