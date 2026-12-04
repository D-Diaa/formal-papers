/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringSieve
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.MellinShift
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.SelbergRatio
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StarkBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum
import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Explicit-Exponent Quadratic Deuring--Selberg Dyadic Prime Sieve

Packages the global Hecke--Tate analytic continuation specification (`HeckeTateSpec`), its
unconditional ray class realization (`rayClassLFunctionData_heckeTateSpec`) under standard Lean
axioms, explicit `544` / `1632` conductor exponents in the Deuring--Selberg dyadic prime upper
bound for Dedekind zeta functions and real ray class characters over arbitrary number fields and
`ℚ`, and full `(0, 1)` negativity and nonvanishing of `dedekindZetaC ℚ`.

## Main definitions

- `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeTateSpec`: bundled global Hecke--Tate
  analytic continuation, functional equation, polar divisor, and finite-order specification.

## Main results

- `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.rayClassLFunctionData_heckeTateSpec`:
  unconditional realization of `HeckeTateSpec` for `rayClassLFunctionData χ`.
- `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.dedekind_prime_dyadic_bound`: explicit
  `544 * log Q_E + C_Y` cutoff exponent for Dedekind zeta functions with `β₁ ∈ (3 / 4, 1)`.
- `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.deuring_prime_dyadic_bound`,
  `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.deuring_prime_dyadic_bound_conductor`,
  `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.deuring_prime_dyadic_bound_rat`:
  arbitrary-field (`544` / `1632`) and `ℚ`-specialized (`544`) Deuring--Selberg dyadic bounds.
- `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.dedekindZetaC_rat_lt_zero_of_mem_Ioo`,
  `PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.dedekindZetaC_rat_ne_zero_of_mem_Ioo`:
  real negativity and nonvanishing of `dedekindZetaC ℚ` on `Set.Ioo (0 : ℝ) 1`.

## References

- A. Weiss, *J. reine angew. Math.* **338** (1983), 56--94, DOI `10.1515/crll.1983.338.56`.
- S. W. Graham, *J. Number Theory* **10** (1978), 83--94, DOI `10.1016/0022-314x(78)90010-0`.
- D. R. Heath-Brown, *Proc. London Math. Soc.* (3) **64** (1992), 265--338,
  DOI `10.1112/plms/s3-64.2.265`.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS (2004), DOI `10.1090/coll/053`;
  J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS (2010), DOI `10.1090/coll/057`;
  A. C. Cojocaru and M. R. Murty, Cambridge (2005), DOI `10.1017/cbo9780511615993`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Set Topology UniqueFactorizationMonoid
open PaperLib.LSeries TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic

/-- Bundled global Hecke--Tate analytic continuation, functional equation, polar divisor, and
finite-order specification for an `AnalyticLFunctionData` record attached to a primitive ray class
character `χ : PrimitiveRayClassCharacter K`. -/
structure HeckeTateSpec {K : Type*} [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop where
  /-- The degree of `d` equals `[K : ℚ]`. -/
  degree_eq : d.degree = Module.finrank ℚ K
  /-- The analytic conductor of `d` equals `|d_K| * N(𝔣_χ)`. -/
  conductor_eq :
    (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart
  /-- The Dirichlet coefficients of `d` equal the norm-ideal coefficients of `χ`. -/
  coeff_eq :
    d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  /-- Every real Gamma shift of `d` lies in `{0, 1}`. -/
  gammaR_mem : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1
  /-- Every complex Gamma shift of `d` equals `0`. -/
  gammaC_mem : ∀ ν ∈ d.gammaC, ν = 0
  /-- For nontrivial `χ`, the polar order divisor of `d` vanishes identically. -/
  polarOrder_ne_one : χ.character ≠ 1 → d.polarOrder = 0
  /-- For trivial `χ`, `d` has simple poles at `0` and `1`. -/
  polarOrder_eq_one : χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1
  /-- The uncompleted `L`-function of `d` agrees with `LSeries d.coeff` on `Re s > 1`. -/
  hasDirichletAgreement : d.HasDirichletAgreement
  /-- The completed `L`-function of `d` admits global meromorphic continuation to `ℂ`. -/
  hasMeromorphicContinuation : d.HasMeromorphicContinuation
  /-- The completed `L`-function of `d` satisfies the global functional equation. -/
  hasFunctionalEquation : d.HasFunctionalEquation
  /-- The entire completion of `d` has finite order. -/
  isFiniteOrder : d.IsFiniteOrder
  /-- For nontrivial `χ`, the uncompleted `L`-function `lFunction d` is entire. -/
  differentiable_ne_one : χ.character ≠ 1 → Differentiable ℂ (lFunction d)
  /-- For trivial `χ`, `lFunction d` is analytic on `ℂ \ {1}`. -/
  analyticAt_eq_one : χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s

/-- The canonical `rayClassLFunctionData χ` satisfies `HeckeTateSpec χ` unconditionally under
standard Lean axioms. -/
theorem rayClassLFunctionData_heckeTateSpec {K : Type*} [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) :
    HeckeTateSpec χ (rayClassLFunctionData χ) where
  degree_eq := rayClassLFunctionData_degree χ
  conductor_eq := rayClassLFunctionData_conductor χ
  coeff_eq := rayClassLFunctionData_coeff χ
  gammaR_mem μ hμ := by
    rw [rayClassLFunctionData_gammaR, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate] at hμ
    rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  gammaC_mem ν hν := by
    rw [rayClassLFunctionData_gammaC, Multiset.mem_replicate] at hν; exact hν.2
  polarOrder_ne_one hne := by simp [(primitive_character_eq_one_iff χ).not.mp hne]
  polarOrder_eq_one heq := by simp [(primitive_character_eq_one_iff χ).mp heq]
  hasDirichletAgreement := rayClassLFunctionData_hasDirichletAgreement χ
  hasMeromorphicContinuation := rayClassLFunctionData_hasMeromorphicContinuation χ
  hasFunctionalEquation := rayClassLFunctionData_hasFunctionalEquation χ
  isFiniteOrder := rayClassLFunctionData_isFiniteOrder χ
  differentiable_ne_one hne := differentiable_rayClassLFunctionData_lFunction hne
  analyticAt_eq_one heq s hs := by
    have h1 : χ = 1 := (primitive_character_eq_one_iff χ).mp heq
    subst h1; exact analyticAt_rayClassLFunctionData_lFunction_one hs

example : HeckeTateSpec (1 : PrimitiveRayClassCharacter ℚ)
    (rayClassLFunctionData (1 : PrimitiveRayClassCharacter ℚ)) :=
  rayClassLFunctionData_heckeTateSpec _

private lemma HeckeTateSpec.toTuple
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) :=
  fun K _ _ χ ↦ by
    obtain ⟨d, hd⟩ := hHT K χ
    exact ⟨d, hd.degree_eq, hd.conductor_eq, hd.coeff_eq, hd.gammaR_mem, hd.gammaC_mem,
      hd.polarOrder_ne_one, hd.polarOrder_eq_one, hd.hasDirichletAgreement,
      hd.hasMeromorphicContinuation, hd.hasFunctionalEquation, hd.isFiniteOrder,
      hd.differentiable_ne_one, hd.analyticAt_eq_one⟩

private lemma heckeLFunctionC_one_eq_dedekindZetaC (K : Type) [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    heckeLFunctionC (PrimitiveRayClassCharacter.of (1 : RayClassCharacter 𝔪)).character =
      dedekindZetaC K := by
  rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one,
    heckeLFunctionC_def, dedekindZetaC_def,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private lemma heckeLFunctionC_eq_lFunction {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpec ψ d) : heckeLFunctionC ψ.character = lFunction d := by
  have hp_gt (s : ℂ) (hs : 1 < s.re) : d.polarOrder s = 0 := by
    by_cases h1 : ψ.character = 1
    · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
      simp [hspec.polarOrder_eq_one h1, Ne.symm hs0, Ne.symm hs1]
    · simp [hspec.polarOrder_ne_one h1]
  have hγ_gt (s : ℂ) (hs : 1 < s.re) : d.gammaFactor s ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos hspec.gammaR_mem hspec.gammaC_mem (zero_lt_one.trans hs)
  rw [heckeLFunctionC_def, ← hspec.coeff_eq]
  exact (HasDirichletAgreement.lFunction_eq_meromorphicContinuation hspec.hasDirichletAgreement
    hspec.hasMeromorphicContinuation hp_gt hγ_gt).symm

private lemma dedekindZetaC_eq_lFunction {K : Type} [Field K] [NumberField K]
    {d : AnalyticLFunctionData} (hspec : HeckeTateSpec (1 : PrimitiveRayClassCharacter K) d) :
    dedekindZetaC K = lFunction d := by
  have h := heckeLFunctionC_eq_lFunction hspec
  rwa [← PrimitiveRayClassCharacter.of_one (𝔪 := Modulus.one K),
    heckeLFunctionC_one_eq_dedekindZetaC] at h

private lemma dedekindZeta_eq_lFunction_of_one_lt_re {K : Type} [Field K] [NumberField K]
    {d : AnalyticLFunctionData} (hspec : HeckeTateSpec (1 : PrimitiveRayClassCharacter K) d)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC K s = NumberField.dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hpol : d.polarOrder s = 0 := by
    simp [hspec.polarOrder_eq_one PrimitiveRayClassCharacter.character_one,
      Ne.symm hs0, Ne.symm hs1]
  rw [dedekindZetaC_eq_lFunction hspec,
    HasDirichletAgreement.lFunction_eq_LSeries hspec.hasDirichletAgreement
      hspec.hasMeromorphicContinuation hs hpol
      (gammaFactor_ne_zero_of_re_pos hspec.gammaR_mem hspec.gammaC_mem (by linarith)),
    hspec.coeff_eq, PrimitiveRayClassCharacter.character_one,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma primeOver_absNorm_eq_of_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : Modulus K} (hadm : TauCeti.ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hcp : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support)
    (hsplit : TauCeti.ClassFieldTheory.rayClassArtinMap 𝔪 hadm (idealClass 𝔪
      ⟨𝔭.asIdeal, TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hcp)⟩) = 1)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Ideal.absNorm Q = Ideal.absNorm 𝔭.asIdeal := by
  let I : integralIdealsPrimeTo 𝔪 :=
    ⟨𝔭.asIdeal, TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      (Ideal.isPrimeTo_iff.mp hcp)⟩
  have hord : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [← TauCeti.ClassFieldTheory.orderOf_rayClassArtinMap_idealClass hadm I Q, hsplit,
      orderOf_one]
  have hpow := Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal Q
  rw [hord, pow_one] at hpow; exact hpow.symm

private lemma card_primesOver_eq_two_of_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : Modulus K} (hadm : TauCeti.ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    (hfinKE : Module.finrank K E = 2)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hcp : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support)
    (hsplit : TauCeti.ClassFieldTheory.rayClassArtinMap 𝔪 hadm (idealClass 𝔪
      ⟨𝔭.asIdeal, TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hcp)⟩) = 1)
    {U : ℝ} (hlo : U < (Ideal.absNorm 𝔭.asIdeal : ℝ))
    (hhi : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U) :
    2 ≤ ((TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
      U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭).card := by
  let I : integralIdealsPrimeTo 𝔪 :=
    ⟨𝔭.asIdeal, TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      (Ideal.isPrimeTo_iff.mp hcp)⟩
  have hncard : (𝔭.asIdeal.primesOver (𝓞 E)).ncard = 2 :=
    ((TauCeti.ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      hadm I).mpr hsplit).trans hfinKE
  have hfin : (𝔭.asIdeal.primesOver (𝓞 E)).Finite := Set.finite_of_ncard_ne_zero (by omega)
  let T : Finset (Ideal (𝓞 E)) := hfin.toFinset
  have hTcard : T.card = 2 := by rw [Set.ncard_eq_toFinset_card _ hfin] at hncard; exact hncard
  let target : Finset (HeightOneSpectrum (𝓞 E)) :=
    (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
      U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭
  have hsub : T ⊆ target.image (fun 𝔓 ↦ 𝔓.asIdeal) := fun Q hQ ↦ by
    have ⟨hQprime, hQlies⟩ := hfin.mem_toFinset.mp hQ
    have hQne : Q ≠ ⊥ := fun hbot ↦ 𝔭.ne_bot (by
      rw [hQlies.over, hbot]; exact Ideal.under_bot (A := 𝓞 K) (B := 𝓞 E))
    let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨Q, hQprime, hQne⟩
    have hnorm : Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm 𝔭.asIdeal :=
      @primeOver_absNorm_eq_of_split K E _ _ _ _ _ _ 𝔪 hadm 𝔭 hcp hsplit Q hQprime hQlies
    refine Finset.mem_image.mpr ⟨𝔓, Finset.mem_filter.mpr
      ⟨by rw [TauCeti.primesLE, TauCeti.mem_normLE]; simpa [hnorm] using hhi,
       by rw [hnorm]; exact hlo, HeightOneSpectrum.ext hQlies.over.symm⟩, rfl⟩
  exact hTcard ▸ (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma dyadic_dom_of_quadratic_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : Modulus K} (hadm : TauCeti.ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {χ₁ : RayClassCharacter 𝔪} (hsq : χ₁ ^ 2 = 1)
    (ψ₁ : Gal(E/K) →* ℂˣ) (hψ₁_inj : Function.Injective ψ₁)
    (hartin_eq : TauCeti.ClassFieldTheory.artinRayClassCharacter hadm ψ₁ = χ₁)
    (hfinKE : Module.finrank K E = 2) {U : ℝ} (hUm : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
    ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
      (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) := by
  let PK := (TauCeti.primesLE K (2 * U)).filter fun 𝔭 ↦ U < (Ideal.absNorm 𝔭.asIdeal : ℝ)
  let PE := (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦ U < (Ideal.absNorm 𝔓.asIdeal : ℝ)
  have hmemK (𝔭 : HeightOneSpectrum (𝓞 K)) :
      𝔭 ∈ TauCeti.primesLE K (2 * U) ↔ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U := by
    rw [TauCeti.primesLE, TauCeti.mem_normLE]
  have hmemE (𝔓 : HeightOneSpectrum (𝓞 E)) :
      𝔓 ∈ TauCeti.primesLE E (2 * U) ↔ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U := by
    rw [TauCeti.primesLE, TauCeti.mem_normLE]
  have hlhs_fin : ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) =
      ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) := by
    rw [tsum_eq_sum (s := PK) fun 𝔭 h𝔭 ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
      h𝔭 (Finset.mem_filter.mpr ⟨(hmemK 𝔭).mpr h2, h1⟩)]
    exact Finset.sum_congr rfl fun 𝔭 h𝔭 ↦
      ite_eq_left ⟨(Finset.mem_filter.mp h𝔭).2, (hmemK 𝔭).mp (Finset.mem_filter.mp h𝔭).1⟩
  have hrhs_fin : ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
        (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
          (1 : ℝ) else 0) = (PE.card : ℝ) := by
    rw [tsum_eq_sum (s := PE) fun 𝔓 h𝔓 ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
        h𝔓 (Finset.mem_filter.mpr ⟨(hmemE 𝔓).mpr h2, h1⟩),
      Finset.sum_congr rfl fun 𝔓 h𝔓 ↦
        ite_eq_left ⟨(Finset.mem_filter.mp h𝔓).2, (hmemE 𝔓).mp (Finset.mem_filter.mp h𝔓).1⟩,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_fin, hrhs_fin]
  have hprimeTo (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : 𝔭 ∈ PK) :
      Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support := by
    rw [Ideal.isPrimeTo_asIdeal_iff]; intro hmem
    have hle : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ (Ideal.absNorm 𝔪.finitePart : ℝ) := by
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
        (map_dvd Ideal.absNorm ((𝔪.mem_support_iff 𝔭).mp hmem))
    linarith [(Finset.mem_filter.mp h𝔭).2]
  let PS := PK.filter fun 𝔭 ↦ χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal = 1
  have hlhs_PS : ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) =
      2 * (PS.card : ℝ) := by
    have hsum_eq : ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) =
        ∑ _𝔭 ∈ PS, (2 : ℝ) := by
      conv_rhs => dsimp only [PS]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
      have hcp := hprimeTo 𝔭 h𝔭
      have hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
        TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hcp)
      have hval : χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal =
          ((χ₁ (idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) : ℂˣ) : ℂ) := by
        rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hcp,
          RayClassCharacter.onIdeals_apply]
      have hsq_val : (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal) ^ 2 = 1 := by
        rw [hval]; simpa [MonoidHom.pow_apply] using congrArg (fun f : RayClassCharacter 𝔪 ↦
          ((f (idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) : ℂˣ) : ℂ)) hsq
      rcases sq_eq_one_iff.mp hsq_val with h1 | hneg <;> [rw [h1]; rw [hneg]] <;> norm_num
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs_PS]
  let fib (𝔭 : HeightOneSpectrum (𝓞 K)) := PE.filter fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭
  have hdisj : (PS : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint fib := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub_PE : PS.biUnion fib ⊆ PE := fun _ h𝔓 ↦
    (Finset.mem_filter.mp (Finset.mem_biUnion.mp h𝔓).choose_spec.2).1
  have hcard_le : 2 * PS.card ≤ PE.card := by
    calc 2 * PS.card = ∑ _𝔭 ∈ PS, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ 𝔭 ∈ PS, (fib 𝔭).card := Finset.sum_le_sum fun 𝔭 h𝔭 ↦ by
          rcases Finset.mem_filter.mp h𝔭 with ⟨hPK, hχval⟩; have hcp := hprimeTo 𝔭 hPK
          have hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
            TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
              (Ideal.isPrimeTo_iff.mp hcp)
          have hsplit : TauCeti.ClassFieldTheory.rayClassArtinMap 𝔪 hadm
              (idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) = 1 := by
            apply hψ₁_inj; rw [map_one, ← TauCeti.ClassFieldTheory.artinRayClassCharacter_apply
              hadm ψ₁, hartin_eq]; apply Units.ext
            rw [← RayClassCharacter.onIdeals_apply,
              ← RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hcp, hχval]; rfl
          have hle2 := card_primesOver_eq_two_of_split hadm hfinKE hcp hsplit
            (Finset.mem_filter.mp hPK).2 ((hmemK 𝔭).mp (Finset.mem_filter.mp hPK).1)
          rwa [show fib 𝔭 = (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
              U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭 by
            ext 𝔓; simp only [fib, PE, Finset.mem_filter, and_assoc]]
      _ = (PS.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ PE.card := Finset.card_le_card hsub_PE
  exact_mod_cast hcard_le

private lemma quadratic_extension_of_realChar_aux
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d)
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : Modulus K} (hadm : TauCeti.ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {χ₁ : RayClassCharacter 𝔪} (hχ₁ : χ₁ ≠ 1) (hsq : χ₁ ^ 2 = 1)
    (ψ₁ : Gal(E/K) →* ℂˣ) (hψ₁_inj : Function.Injective ψ₁)
    (hψ₁_sq : ψ₁ ^ 2 = 1) (hψ₁_ne : ψ₁ ≠ 1)
    (hartin_eq : TauCeti.ClassFieldTheory.artinRayClassCharacter hadm ψ₁ = χ₁)
    (hprim_eq : TauCeti.ClassFieldTheory.primitiveArtinCharacter K E ψ₁ =
      PrimitiveRayClassCharacter.of χ₁)
    {β₁ : ℝ} (hβ1 : β₁ < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    Module.finrank ℚ E = 2 * Module.finrank ℚ K ∧
    (NumberField.discr E).natAbs ≤ (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart ∧
    dedekindZetaC E (β₁ : ℂ) = 0 ∧
    ∀ U : ℝ, (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U →
      ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
      ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
        (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
          (1 : ℝ) else 0) := by
  have hψ₁_pm : ∀ g : Gal(E/K), ψ₁ g = 1 ∨ ψ₁ g = -1 := fun g ↦ by
    have h2 : ((ψ₁ g : ℂˣ) : ℂ) ^ 2 = 1 := by
      simpa [MonoidHom.pow_apply] using
        congrArg (fun f : Gal(E/K) →* ℂˣ ↦ ((f g : ℂˣ) : ℂ)) hψ₁_sq
    exact (sq_eq_one_iff.mp h2).imp Units.ext Units.ext
  obtain ⟨g₀, hg₀_ne⟩ : ∃ g₀ : Gal(E/K), ψ₁ g₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hψ₁_ne (MonoidHom.ext hall)
  have hg₀_neg : ψ₁ g₀ = -1 := (hψ₁_pm g₀).resolve_left hg₀_ne
  have hgal_eq : ∀ g : Gal(E/K), g = 1 ∨ g = g₀ := fun g ↦
    (hψ₁_pm g).imp (fun h1 ↦ hψ₁_inj (h1.trans (map_one ψ₁).symm))
      (fun hneg ↦ hψ₁_inj (hneg.trans hg₀_neg.symm))
  have hg₀_ne1 : g₀ ≠ 1 := fun h ↦ hg₀_ne (h ▸ map_one ψ₁)
  have hcard_gal : Fintype.card Gal(E/K) = 2 := by
    have hu : (Finset.univ : Finset Gal(E/K)) = {1, g₀} := by ext g; simp [hgal_eq g]
    rw [← Finset.card_univ, hu, Finset.card_pair hg₀_ne1.symm]
  have hfinKE : Module.finrank K E = 2 := by
    rw [← IsGalois.card_aut_eq_finrank K E, Nat.card_eq_fintype_card, hcard_gal]
  have hfinQE : Module.finrank ℚ E = 2 * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K E, hfinKE, mul_comm]
  have hg₀_sq : g₀ ^ 2 = 1 := hψ₁_inj (by rw [map_pow, hg₀_neg, map_one]; norm_num)
  have hchar_eq : ∀ ξ : Gal(E/K) →* ℂˣ, ξ = 1 ∨ ξ = ψ₁ := fun ξ ↦ by
    have h2 : ((ξ g₀ : ℂˣ) : ℂ) ^ 2 = 1 := by
      have h := congrArg (fun x : ℂˣ ↦ (x : ℂ)) (map_pow ξ g₀ 2)
      rw [hg₀_sq, map_one] at h; simpa using h.symm
    rcases sq_eq_one_iff.mp h2 with h1 | hneg
    · left; ext g; rcases hgal_eq g with rfl | rfl <;> [simp; simpa using h1]
    · right; ext g; rcases hgal_eq g with rfl | rfl <;> [simp; (rw [hg₀_neg]; simpa using hneg)]
  have hchar_univ : (Finset.univ : Finset (Gal(E/K) →* ℂˣ)) = {1, ψ₁} := by
    ext ξ; simp [hchar_eq ξ]
  have hdiscrE : (NumberField.discr E).natAbs ≤
      (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart := by
    rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K E, hfinKE]
    refine Nat.mul_le_mul_left _ ?_
    have hrel :=
      TauCeti.ClassFieldTheory.relDiscr_eq_prod_finiteConductor_artinHeckeCharacter
        (K := K) (L := E)
    rw [hchar_univ, Finset.prod_pair hψ₁_ne.symm, map_one,
      HeckeCharacter.finiteConductor_one, ← Ideal.one_eq_top, one_mul] at hrel
    have hcond_eq : (TauCeti.ClassFieldTheory.artinHeckeCharacter K E ψ₁).finiteConductor =
        χ₁.conductor.finitePart := by
      have h2 := congrArg (fun p : PrimitiveRayClassCharacter K ↦ p.conductor.finitePart) hprim_eq
      rw [TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter,
        PrimitiveRayClassCharacter.conductor_of] at h2
      exact (TauCeti.ClassFieldTheory.finiteConductor_artinHeckeCharacter ψ₁).trans h2
    rw [hrel, hcond_eq]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
      (map_dvd Ideal.absNorm (Modulus.dvd_iff.mp χ₁.conductor_dvd).1)
  obtain ⟨dE, hspecE⟩ := hHT E 1; obtain ⟨dK, hspecK⟩ := hHT K 1
  obtain ⟨d1, hspec1⟩ := hHT K (PrimitiveRayClassCharacter.of χ₁)
  have hψχ₁_ne : (PrimitiveRayClassCharacter.of χ₁).character ≠ 1 := fun h1 ↦
    hχ₁ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ₁, h1, map_one])
  have hanaE : AnalyticOnNhd ℂ (dedekindZetaC E) ({(1 : ℂ)}ᶜ) := fun s hs ↦ by
    rw [dedekindZetaC_eq_lFunction hspecE]
    exact hspecE.analyticAt_eq_one PrimitiveRayClassCharacter.character_one s hs
  have hanaK : AnalyticOnNhd ℂ (dedekindZetaC K) ({(1 : ℂ)}ᶜ) := fun s hs ↦ by
    rw [dedekindZetaC_eq_lFunction hspecK]
    exact hspecK.analyticAt_eq_one PrimitiveRayClassCharacter.character_one s hs
  have hana1 : AnalyticOnNhd ℂ
      (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) ({(1 : ℂ)}ᶜ) := fun s _ ↦ by
    rw [heckeLFunctionC_eq_lFunction hspec1]
    exact (hspec1.differentiable_ne_one hψχ₁_ne).analyticAt s
  have heq_gt1 : Set.EqOn (dedekindZetaC E) (fun s ↦ dedekindZetaC K s *
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s) {s : ℂ | 1 < s.re} := by
    intro s hs; have hs' : 1 < s.re := hs
    have h1_eq : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s =
        LSeries (TauCeti.normCoeff K
          ((PrimitiveRayClassCharacter.of χ₁).character.toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)) s := by
      rw [heckeLFunctionC_eq_lFunction hspec1,
        HasDirichletAgreement.lFunction_eq_LSeries hspec1.hasDirichletAgreement
          hspec1.hasMeromorphicContinuation hs' (by rw [hspec1.polarOrder_ne_one hψχ₁_ne]; simp)
          (gammaFactor_ne_zero_of_re_pos hspec1.gammaR_mem hspec1.gammaC_mem (by linarith)),
        hspec1.coeff_eq]
    have hfac :=
      TauCeti.ClassFieldTheory.dedekindZeta_eq_prod_LSeries_primitiveArtinCharacter K E hs'
    rw [hchar_univ, Finset.prod_pair hψ₁_ne.symm,
      TauCeti.ClassFieldTheory.primitiveArtinCharacter_one,
      PrimitiveRayClassCharacter.character_one,
      RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, hprim_eq] at hfac
    dsimp only
    rw [dedekindZeta_eq_lFunction_of_one_lt_re hspecE hs',
      dedekindZeta_eq_lFunction_of_one_lt_re hspecK hs', h1_eq, hfac]
  have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hident : Set.EqOn (dedekindZetaC E) (fun s ↦ dedekindZetaC K s *
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s) ({(1 : ℂ)}ᶜ) :=
    hanaE.eqOn_of_preconnected_of_eventuallyEq (hanaK.mul hana1) hpre
      (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) by norm_num)
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)) heq_gt1)
  have hzeroE : dedekindZetaC E (β₁ : ℂ) = 0 := by
    have hval := hident (show (β₁ : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) from fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith)
    dsimp only at hval; rw [hval, hzero, mul_zero]
  exact ⟨hfinQE, hdiscrE, hzeroE,
    fun U hUm ↦ dyadic_dom_of_quadratic_split hadm hsq ψ₁ hψ₁_inj hartin_eq hfinKE hUm⟩

private lemma quadratic_extension_of_realChar
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d)
    {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K}
    {χ₁ : RayClassCharacter 𝔪} (hχ₁ : χ₁ ≠ 1) (hsq : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ1 : β₁ < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      Module.finrank ℚ E = 2 * Module.finrank ℚ K ∧
      (NumberField.discr E).natAbs ≤ (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart ∧
      dedekindZetaC E (β₁ : ℂ) = 0 ∧
      ∀ U : ℝ, (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U →
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
          (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
            1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
        ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
          (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
            (1 : ℝ) else 0) := by
  let L := TauCeti.ClassFieldTheory.rayClassField 𝔪
  let ψ_L : Gal(L/K) →* ℂˣ := (TauCeti.ClassFieldTheory.rayClassFieldCharEquiv 𝔪).symm χ₁
  let E := IntermediateField.fixedField ψ_L.ker
  let ψ₁ : Gal(E/K) →* ℂˣ := TauCeti.ClassFieldTheory.descendToFixedFieldKer ψ_L
  have hcomp_eq : ψ₁.comp (AlgEquiv.restrictNormalHom E) = ψ_L :=
    TauCeti.ClassFieldTheory.descendToFixedFieldKer_comp_restrictNormalHom ψ_L
  have hcomp_val : ψ₁.comp E.val.restrictNormalHom = ψ_L := by
    rw [IntermediateField.restrictNormalHom_val]; exact hcomp_eq
  have hψ₁_inj : Function.Injective ψ₁ :=
    TauCeti.ClassFieldTheory.descendToFixedFieldKer_injective ψ_L
  have hψL_sq : ψ_L ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hψ₁_sq : ψ₁ ^ 2 = 1 := MonoidHom.ext fun τ ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
    have h1 : ψ₁ (AlgEquiv.restrictNormalHom E σ) = ψ_L σ :=
      TauCeti.ClassFieldTheory.descendToFixedFieldKer_restrictNormalHom_apply ψ_L σ
    simp only [MonoidHom.pow_apply, h1, MonoidHom.one_apply]
    exact congrArg (fun f : Gal(L/K) →* ℂˣ ↦ f σ) hψL_sq
  have hψ₁_ne : ψ₁ ≠ 1 := fun h1 ↦ hχ₁ <| by
    have hL1 : ψ_L = 1 := by rw [← hcomp_eq, h1]; rfl
    exact (TauCeti.ClassFieldTheory.rayClassFieldCharEquiv 𝔪).symm.injective
      (hL1.trans (map_one _).symm)
  have hadm_E : TauCeti.ClassFieldTheory.IsAdmissibleModulus K E 𝔪 :=
    (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪).of_algHom E.val
  have hartin_eq : TauCeti.ClassFieldTheory.artinRayClassCharacter hadm_E ψ₁ = χ₁ := by
    have h1 := TauCeti.ClassFieldTheory.artinRayClassCharacter_comp_restrictNormalHom
      E.val (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪) ψ₁
    rw [hcomp_val,
      ← TauCeti.ClassFieldTheory.rayClassFieldCharEquiv_eq_artinRayClassCharacter] at h1
    rw [← h1]; exact (TauCeti.ClassFieldTheory.rayClassFieldCharEquiv 𝔪).apply_symm_apply χ₁
  have hprim_eq : TauCeti.ClassFieldTheory.primitiveArtinCharacter K E ψ₁ =
      PrimitiveRayClassCharacter.of χ₁ := by
    rw [TauCeti.ClassFieldTheory.primitiveArtinCharacter_descendToFixedFieldKer ψ_L,
      TauCeti.ClassFieldTheory.primitiveArtinCharacter_rayClassFieldCharEquiv_symm 𝔪 χ₁]
  exact ⟨E, inferInstance, inferInstance,
    quadratic_extension_of_realChar_aux hHT hadm_E hχ₁ hsq ψ₁ hψ₁_inj hψ₁_sq hψ₁_ne
      hartin_eq hprim_eq hβ1 hzero⟩

private lemma normCoeff_one_im (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).im = 0 := by
  rw [normCoeff_one_eq_natCast, Complex.natCast_im]

private lemma normCoeff_one_nonneg (K : Type) [Field K] [NumberField K] (m : ℕ) :
    0 ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
  rw [normCoeff_one_eq_natCast, Complex.natCast_re]; exact Nat.cast_nonneg _

private lemma tsum_ideal_one_eq_tsum_normCoeff {K : Type} [Field K] [NumberField K]
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hsumN : Summable fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * F m) :
    Summable (fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K)))) ∧
    ∑' A : (Ideal (𝓞 K))⁰, F (Ideal.absNorm (A : Ideal (𝓞 K))) =
      ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * F m := by
  have hsumA : Summable fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K))) := by
    refine summable_of_sum_le
      (f := fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K))))
      (c := ∑' n : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n)
      (fun _ ↦ hF _) fun s ↦ ?_
    let ns : Finset ℕ := s.image fun A : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (A : Ideal (𝓞 K))
    have hsub : s ⊆ ns.biUnion (TauCeti.normFiber K) := fun A hA ↦
      Finset.mem_biUnion.mpr ⟨Ideal.absNorm (A : Ideal (𝓞 K)),
        Finset.mem_image_of_mem _ hA, (TauCeti.mem_normFiber K).mpr rfl⟩
    have hdisj : (ns : Set ℕ).PairwiseDisjoint (TauCeti.normFiber K) := fun _ _ _ _ hmn ↦
      Finset.disjoint_left.mpr fun _ hAm hAn ↦
        hmn (((TauCeti.mem_normFiber K).mp hAm).symm.trans ((TauCeti.mem_normFiber K).mp hAn))
    calc ∑ A ∈ s, F (Ideal.absNorm (A : Ideal (𝓞 K)))
        ≤ ∑ A ∈ ns.biUnion (TauCeti.normFiber K), F (Ideal.absNorm (A : Ideal (𝓞 K))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hF _
      _ = ∑ n ∈ ns, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n := by
          rw [Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [TauCeti.normCoeff_eq_sum_normFiber, Complex.re_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun A hA ↦ by rw [(TauCeti.mem_normFiber K).mp hA]; simp
      _ ≤ ∑' n : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n :=
          hsumN.sum_le_tsum ns fun n _ ↦ mul_nonneg (normCoeff_one_nonneg K n) (hF n)
  refine ⟨hsumA, ?_⟩
  have hfib := hsumA.hasSum.tsum_fiberwise
    (fun A : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (A : Ideal (𝓞 K)))
  rw [← hfib.tsum_eq]; refine tsum_congr fun n ↦ ?_
  rw [← TauCeti.coe_normFiber,
    Finset.tsum_subtype' (TauCeti.normFiber K n) (fun A ↦ F (Ideal.absNorm (A : Ideal (𝓞 K)))),
    TauCeti.normCoeff_eq_sum_normFiber, Complex.re_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [(TauCeti.mem_normFiber K).mp hA]; simp

private lemma tsum_dvd_one_exp_eq {K : Type} [Field K] [NumberField K]
    {𝔩 : Ideal (𝓞 K)} (h𝔩0 : 𝔩 ≠ ⊥) {Y : ℝ} (hY : 0 < Y) :
    ∑' A : (Ideal (𝓞 K))⁰, (if 𝔩 ∣ (A : Ideal (𝓞 K)) then
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Y) else 0) =
      ∑' A : (Ideal (𝓞 K))⁰,
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / (Y / (Ideal.absNorm 𝔩 : ℝ))) := by
  let L : (Ideal (𝓞 K))⁰ := ⟨𝔩, mem_nonZeroDivisors_of_ne_zero h𝔩0⟩
  have hmul_inj : Function.Injective (fun C : (Ideal (𝓞 K))⁰ ↦ L * C) := fun _ _ h ↦
    Subtype.ext (mul_left_cancel₀ h𝔩0 (congrArg Subtype.val h))
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦ if 𝔩 ∣ (A : Ideal (𝓞 K)) then
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Y) else 0) ⊆
      Set.range (fun C ↦ L * C) := fun A hA ↦ by
    have hdvd : 𝔩 ∣ (A : Ideal (𝓞 K)) := by by_contra hnot; exact hA (ite_eq_right hnot)
    obtain ⟨I, hI⟩ := hdvd
    have hI0 : I ≠ ⊥ := fun h ↦ nonZeroDivisors.coe_ne_zero A (by rw [hI, h, Ideal.mul_bot]; rfl)
    exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, Subtype.ext hI.symm⟩
  rw [← Function.Injective.tsum_eq hmul_inj hsupp]; refine tsum_congr fun C ↦ ?_
  rw [ite_eq_left ⟨(C : Ideal (𝓞 K)), rfl⟩]
  have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔩 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔩0))
  congr 1; simp only [L, Submonoid.coe_mul, map_mul, Nat.cast_mul]; field_simp [hY.ne', hNpos.ne']

private lemma one_div_three_mul_le_real_Gamma {x : ℝ} (hx0 : 0 < x) :
    (3 * x)⁻¹ ≤ Real.Gamma x := by
  have hG : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have h13 : (1 / 3 : ℝ) ≤ Real.Gamma (x + 1) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (x + 1 - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (by linarith)
    have hsub : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi
    have hle1 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) ≤
        ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) :=
      setIntegral_mono_on hsub (hint.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
        fun t ht ↦ by
          rw [add_sub_cancel_right]
          exact le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_rpow (le_of_lt ht) hx0.le)
    have hle2 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt ht) _))
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    have heval : ∫ t in Ioi (1 : ℝ), Real.exp (-t) = Real.exp (-1) := by
      simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)
    have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
    linarith
  have hGpos := Real.Gamma_pos_of_pos hx0
  rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith

private lemma dedekind_ratio_le_eighteen_mul_sub {K : Type} [Field K] [NumberField K]
    {β₁ z R E : ℝ} (hβ1 : β₁ < 1) (h1β24 : 1 - β₁ < 1 / 24)
    (hz1 : 1 ≤ z) (hz_pow : z ^ (1 - β₁) ≤ 2) (hRnn : 0 ≤ R)
    (hE_le : E * z ^ (1 / 2 - β₁) ≤ 1 / 4)
    (hSumZ : Summable fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * Real.exp (-(m : ℝ) / z))
    (hBdZ : (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / z)) ≤ R * z + E * z ^ (1 / 2 : ℝ))
    (hSumβ : Summable fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z))
    (hBdβ : R * Real.Gamma (1 - β₁) * z ^ (1 - β₁) - 1 / 4 ≤
      ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z)) :
    R / selbergG K z ≤ 18 * (1 - β₁) := by
  have hzpos : 0 < z := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  let Nz : ℕ := Nat.floor z
  have hlo : ∑ m ∈ Finset.range (Nz + 1),
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) ≤ 2 * selbergG K z := by
    have hterm_le (m : ℕ) (hm : m ∈ Finset.range (Nz + 1)) :
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) ≤
          2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hm_le_z : (m : ℝ) ≤ z := (Nat.cast_le.mpr
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le hzpos.le)
        have hmpow : (m : ℝ) ^ (-β₁) ≤ 2 * (m : ℝ)⁻¹ := by
          have h1 : (m : ℝ) ^ (1 - β₁) ≤ 2 :=
            (Real.rpow_le_rpow hmpos.le hm_le_z h1β_pos.le).trans hz_pow
          rw [show (m : ℝ) ^ (-β₁) = (m : ℝ) ^ (1 - β₁) * (m : ℝ)⁻¹ by
            rw [Real.rpow_sub hmpos, Real.rpow_one, Real.rpow_neg hmpos.le]; field_simp [hmpos.ne']]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hexp1 : Real.exp (-(m : ℝ) / z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith [div_nonneg hmpos.le hzpos.le])
        calc _ ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                (m : ℝ) ^ (-β₁) * 1 := mul_le_mul_of_nonneg_left hexp1
              (mul_nonneg (normCoeff_one_nonneg K m) (by positivity))
          _ ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                (2 * (m : ℝ)⁻¹) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hmpow (normCoeff_one_nonneg K m)
          _ = _ := by ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hdisj : (Finset.range (Nz + 1) : Set ℕ).PairwiseDisjoint (TauCeti.normFiber K) :=
      fun _ _ _ _ hmk ↦ Finset.disjoint_left.mpr fun _ hm hk ↦
        hmk (((TauCeti.mem_normFiber K).mp hm).symm.trans ((TauCeti.mem_normFiber K).mp hk))
    have hsum_bi : ∑ m ∈ Finset.range (Nz + 1),
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ =
        ∑ A ∈ (Finset.range (Nz + 1)).biUnion (TauCeti.normFiber K),
          (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹ := by
      rw [Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [TauCeti.normCoeff_eq_sum_normFiber, Complex.re_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun A hA ↦ by rw [(TauCeti.mem_normFiber K).mp hA]; simp
    have hfiber_eq : ∑ A ∈ (Finset.range (Nz + 1)).biUnion (TauCeti.normFiber K),
          (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹ =
        ∑ 𝔞 ∈ idealNormLeFinset K z, (Ideal.absNorm 𝔞 : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun A _ ↦ (A : Ideal (𝓞 K))) ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
        ?_ (fun _ _ ↦ rfl)
      · intro A hA; obtain ⟨m, hm, hAm⟩ := Finset.mem_biUnion.mp hA
        refine mem_idealNormLeFinset.mpr ⟨nonZeroDivisors.coe_ne_zero A, ?_⟩
        rw [(TauCeti.mem_normFiber K).mp hAm]
        exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          (Nat.floor_le hzpos.le)
      · intro 𝔞 h𝔞; have ⟨h𝔞0, h𝔞z⟩ := mem_idealNormLeFinset.mp h𝔞
        exact ⟨⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞0⟩, Finset.mem_biUnion.mpr ⟨Ideal.absNorm 𝔞,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h𝔞z)),
          (TauCeti.mem_normFiber K).mpr rfl⟩, rfl⟩
    rw [hsum_bi, hfiber_eq]; exact sum_inv_absNorm_le_selbergG hz1
  have hhi : ∑' m : ℕ, (if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) ≤ R * z ^ (1 - β₁) + 1 / 4 := by
    have hpt (m : ℕ) : (if Nz + 1 ≤ m then
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) ≤
        z ^ (-β₁) * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / z)) := by
      split_ifs with hm
      · have hz_lt : z < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one z) (by exact_mod_cast hm)
        rw [show (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) = (m : ℝ) ^ (-β₁) *
            ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              Real.exp (-(m : ℝ) / z)) by ring]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hzpos hz_lt.le (by linarith))
          (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_nonneg _))
      · exact mul_nonneg (by positivity) (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_nonneg _))
    have hsum_hi : Summable fun m : ℕ ↦ if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0 :=
      (hSumZ.mul_left (z ^ (-β₁))).of_nonneg_of_le (fun m ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (by positivity))
            (Real.exp_nonneg _)
        · exact le_rfl) hpt
    calc _ ≤ ∑' m, z ^ (-β₁) * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / z)) := hsum_hi.tsum_le_tsum hpt (hSumZ.mul_left _)
      _ = z ^ (-β₁) * ∑' m, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / z) := tsum_mul_left
      _ ≤ z ^ (-β₁) * (R * z + E * z ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hBdZ (by positivity)
      _ = R * z ^ (1 - β₁) + E * z ^ (1 / 2 - β₁) := by
          have h1 : z ^ (-β₁) * z = z ^ (1 - β₁) := by rw [← Real.rpow_add_one hzpos.ne']; ring_nf
          have h2 : z ^ (-β₁) * z ^ (1 / 2 : ℝ) = z ^ (1 / 2 - β₁) := by
            rw [← Real.rpow_add hzpos]; ring_nf
          linear_combination R * h1 + E * h2
      _ ≤ R * z ^ (1 - β₁) + 1 / 4 := by linarith
  have hdecomp : ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) =
      (∑ m ∈ Finset.range (Nz + 1),
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z)) +
      ∑' m : ℕ, (if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) := by
    rw [← hSumβ.sum_add_tsum_compl (s := Finset.range (Nz + 1))]; congr 1
    rw [(tsum_subtype_eq_of_support_subset (s := (Finset.range (Nz + 1) : Set ℕ)ᶜ) fun m hm ↦ by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      by_contra h; exact hm (ite_eq_right h)).symm]
    refine tsum_congr fun m ↦ (ite_eq_left (by
      have hm := m.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hm
      exact hm)).symm
  have hGamma_ge : (6 * (1 - β₁))⁻¹ ≤ Real.Gamma (1 - β₁) - 1 := by
    have h1 := one_div_three_mul_le_real_Gamma h1β_pos
    have h2 : (1 : ℝ) ≤ (6 * (1 - β₁))⁻¹ := by rw [one_le_inv₀ (by positivity)]; linarith
    have h3 : (3 * (1 - β₁))⁻¹ = 2 * (6 * (1 - β₁))⁻¹ := by field_simp [h1β_pos.ne']; ring
    linarith
  have hG1 : 1 ≤ selbergG K z := one_le_selbergG hz1
  have hz_ge1 : 1 ≤ z ^ (1 - β₁) := Real.one_le_rpow hz1 h1β_pos.le
  have hR_le : R / (6 * (1 - β₁)) ≤ 3 * selbergG K z := by
    calc R / (6 * (1 - β₁)) = R * (6 * (1 - β₁))⁻¹ * 1 := by ring
      _ ≤ R * (Real.Gamma (1 - β₁) - 1) * z ^ (1 - β₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGamma_ge hRnn) hz_ge1 zero_le_one
            (mul_nonneg hRnn (le_trans (by positivity) hGamma_ge))
      _ ≤ 3 * selbergG K z := by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith [(div_le_iff₀ (by positivity : 0 < 6 * (1 - β₁))).mp hR_le]

private lemma dedekind_selberg_dyadic_bound {K : Type} [Field K] [NumberField K]
    {z U R E : ℝ} (hz1 : 1 ≤ z) (hzU : z ≤ U) (hUpos : 0 < U) (hEnn : 0 ≤ E)
    (hMel_one : ∀ Y : ℝ, 0 < Y →
      Summable (fun m : ℕ ↦ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) ∧
      |(∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y)) - R * Y| ≤ E * Y ^ (1 / 2 : ℝ)) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) ≤
    8 * (R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ))) := by
  obtain ⟨hsumA, _⟩ := tsum_ideal_one_eq_tsum_normCoeff
    (fun m ↦ Real.exp (-(m : ℝ) / U)) (fun _ ↦ Real.exp_nonneg _) (hMel_one U hUpos).1
  have hinj : Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 K))⁰)) :=
    fun _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hsum_pr : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ if z < (Ideal.absNorm 𝔭.asIdeal : ℝ)
      then Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0 :=
    (hsumA.comp_injective hinj).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by
      dsimp only [Function.comp_apply]; split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
  let S_wt : (Ideal (𝓞 K))⁰ → ℝ := fun A ↦
    (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2
  have hS_bd (A : (Ideal (𝓞 K))⁰) : S_wt A ≤ ((selbergDivisors K z).card : ℝ) ^ 2 := by
    have habs : |∑ 𝔡 ∈ selbergDivisors K z,
          if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0| ≤
        ((selbergDivisors K z).card : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun 𝔡 _ ↦ by
        split_ifs <;> [exact abs_selbergWeight_le_one hz1 𝔡; simp]).trans (by simp)
    dsimp only [S_wt]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum_Swt : Summable fun A : (Ideal (𝓞 K))⁰ ↦
      S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) :=
    (hsumA.mul_left (((selbergDivisors K z).card : ℝ) ^ 2)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (fun A ↦ mul_le_mul_of_nonneg_right (hS_bd A) (Real.exp_nonneg _))
  have hpr_le_all : (∑' 𝔭 : HeightOneSpectrum (𝓞 K), if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) ≤
      ∑' A : (Ideal (𝓞 K))⁰, S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) := by
    refine (hsum_pr.tsum_le_tsum (fun 𝔭 ↦ by
      split_ifs with hgt
      · dsimp only [Function.comp_apply, S_wt]
        rw [selbergSieveWeight_prime_eq_one hz1 hgt, one_pow, one_mul]
      · exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (hsum_Swt.comp_injective hinj)).trans
      ?_
    let fA : (Ideal (𝓞 K))⁰ → ℝ := fun A ↦
      S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U)
    have h2 : (∑' A : Set.range (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
          (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 K))⁰)), fA A.1) ≤
        ∑' A : (Ideal (𝓞 K))⁰, fA A := Summable.tsum_subtype_le fA _
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hsum_Swt
    rwa [tsum_range fA hinj] at h2
  have hexp_expand : ∑' A : (Ideal (𝓞 K))⁰,
      S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) =
    ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
      selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
        ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) := by
    have hpt (A : (Ideal (𝓞 K))⁰) : S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) =
        ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ * (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
            Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) := by
      dsimp only [S_wt]; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ ?_
      have hiff : 𝔡₁ ∣ (A : Ideal (𝓞 K)) ∧ 𝔡₂ ∣ (A : Ideal (𝓞 K)) ↔
          𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) := by simp only [Ideal.dvd_iff_le, le_inf_iff]
      by_cases h1 : 𝔡₁ ∣ (A : Ideal (𝓞 K)) <;> by_cases h2 : 𝔡₂ ∣ (A : Ideal (𝓞 K))
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2)]; ring
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]; ring
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]; ring
    have hterm_sum (𝔡₁ 𝔡₂ : Ideal (𝓞 K)) : Summable fun A : (Ideal (𝓞 K))⁰ ↦
        if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0 :=
      hsumA.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
    rw [tsum_congr hpt, Summable.tsum_finsetSum (fun 𝔡₁ _ ↦
      summable_sum fun 𝔡₂ _ ↦ (hterm_sum 𝔡₁ 𝔡₂).mul_left _)]
    refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun 𝔡₂ _ ↦ (hterm_sum 𝔡₁ 𝔡₂).mul_left _)]
    exact Finset.sum_congr rfl fun 𝔡₂ _ ↦ tsum_mul_left
  have hquad_bd : ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
      selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
        ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) ≤
    R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
    have hterm_bd (𝔡₁ : Ideal (𝓞 K)) (h1 : 𝔡₁ ∈ selbergDivisors K z) (𝔡₂ : Ideal (𝓞 K))
        (h2 : 𝔡₂ ∈ selbergDivisors K z) : selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
          ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
            Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) ≤
        R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
          (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) + E * U ^ (1 / 2 : ℝ) := by
      have hinf0 : 𝔡₁ ⊓ 𝔡₂ ≠ ⊥ := fun hbot ↦ mul_ne_zero (mem_selbergDivisors.mp h1).1
        (mem_selbergDivisors.mp h2).1 (le_bot_iff.mp (hbot ▸ Ideal.mul_le_inf))
      have hNne : Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hinf0
      have hNpos : (0 : ℝ) < (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNne)
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNne)
      obtain ⟨hsumN', hbd'⟩ := hMel_one (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) (div_pos hUpos hNpos)
      obtain ⟨_, htsumA'⟩ := tsum_ideal_one_eq_tsum_normCoeff
        (fun m ↦ Real.exp (-(m : ℝ) / (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))))
        (fun _ ↦ Real.exp_nonneg _) hsumN'
      rw [tsum_dvd_one_exp_eq hinf0 hUpos, htsumA']
      have herr_le := hbd'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hUpos.le hNpos.le) (div_le_self hUpos.le hN1) (by norm_num))
        hEnn)
      have hwt : |selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (abs_selbergWeight_le_one hz1 𝔡₁)
          (abs_selbergWeight_le_one hz1 𝔡₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hdiff : selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
            ((∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              Real.exp (-(m : ℝ) / (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)))) -
              R * (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) ≤ E * U ^ (1 / 2 : ℝ) :=
        (le_abs_self _).trans <| by
          rw [abs_mul]
          exact (mul_le_mul hwt herr_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [show selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
          (R * (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) =
        R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
          (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) by ring]
    calc _ ≤ ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            (R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
              (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) + E * U ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun 𝔡₁ h1 ↦ Finset.sum_le_sum fun 𝔡₂ h2 ↦ hterm_bd 𝔡₁ h1 𝔡₂ h2
      _ = R * U * (∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) +
          ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
          rw [sum_selbergWeight_sq_div_absNorm_inf hz1]; ring
  have he1 : Real.exp 1 ≤ (28 / 10 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_le_mul he1 he1 (Real.exp_nonneg 1) (by norm_num)).trans (by norm_num)
  have hpt (𝔭 : HeightOneSpectrum (𝓞 K)) : (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then (1 : ℝ) else 0) ≤ Real.exp 2 *
      (if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U)
        else 0) := by
    split_ifs with h1 h2
    · rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hdiv : (Ideal.absNorm 𝔭.asIdeal : ℝ) / U ≤ 2 := (div_le_iff₀ hUpos).mpr h1.2
      rw [neg_div]; linarith
    · exact absurd (lt_of_le_of_lt hzU h1.1) h2
    · exact mul_nonneg (Real.exp_nonneg 2) (Real.exp_nonneg _)
    · simp
  have hsum_dyad : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0 :=
    (hsum_pr.mul_left (Real.exp 2)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> norm_num) hpt
  have hnn : 0 ≤ ∑' 𝔭 : HeightOneSpectrum (𝓞 K), if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
      Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]
  have h1 : (∑' 𝔭 : HeightOneSpectrum (𝓞 K), if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then (1 : ℝ) else 0) ≤
      Real.exp 2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) := by
    rw [← tsum_mul_left]; exact hsum_dyad.tsum_le_tsum hpt (hsum_pr.mul_left _)
  exact h1.trans (mul_le_mul he2 (hpr_le_all.trans (hexp_expand.le.trans hquad_bd)) hnn
    (by norm_num))

private lemma stark_poly_lower_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∃ c_eff : ℝ, 0 < c_eff ∧
      ∀ (E : Type) [Field E] [NumberField E] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC E (β₁ : ℂ) = 0 →
        c_eff * (((NumberField.discr E).natAbs *
          (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 - β₁ := by
  obtain ⟨c_Stark, hc_pos, hStark⟩ := stark_effective_siegel_bound.{0} (HeckeTateSpec.toTuple hHT)
  refine ⟨c_Stark / 3, by positivity, fun E _ _ β₁ hβ0 hβ1 hzero ↦ ?_⟩
  set nE : ℕ := Module.finrank ℚ E; set dE : ℕ := (NumberField.discr E).natAbs
  set QE : ℕ := dE * nE ^ nE
  have hd1 : (1 : ℝ) ≤ (dE : ℝ) :=
    Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have hn1 : (1 : ℝ) ≤ (nE : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hQpos : (0 : ℝ) < (QE : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) (Nat.pow_pos Module.finrank_pos))
  have hfac : (Nat.factorial nE : ℝ) ≤ ((nE ^ nE : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le_pow nE
  have hrpow : (dE : ℝ) ^ (1 / (nE : ℝ)) ≤ (dE : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hd1 (div_le_one_of_le₀ hn1 (by positivity))).trans_eq
      (Real.rpow_one _)
  have hlog : Real.log (max (dE : ℝ) 3) ≤ 3 * (dE : ℝ) :=
    ((Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).trans
      (by linarith)).trans (max_le (by linarith) (by linarith))
  have hden_le : (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) *
      Real.log (max (dE : ℝ) 3) ≤ 3 * (QE : ℝ) ^ 2 := by
    have hQE_eq : (QE : ℝ) = (dE : ℝ) * ((nE ^ nE : ℕ) : ℝ) := by push_cast [QE]; ring
    have hd_le_Q : (dE : ℝ) ≤ (QE : ℝ) := by
      rw [hQE_eq]; exact le_mul_of_one_le_right (by linarith)
        (by exact_mod_cast Nat.one_le_pow nE nE Module.finrank_pos)
    calc (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) * Real.log (max (dE : ℝ) 3)
        ≤ ((nE ^ nE : ℕ) : ℝ) * (dE : ℝ) * (3 * (dE : ℝ)) := by
          gcongr; exact Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      _ = 3 * (QE : ℝ) * (dE : ℝ) := by rw [hQE_eq]; ring
      _ ≤ 3 * (QE : ℝ) * (QE : ℝ) := by gcongr
      _ = 3 * (QE : ℝ) ^ 2 := by ring
  have hden_pos : 0 < (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) *
      Real.log (max (dE : ℝ) 3) := by
    have h1 : 0 < Real.log (max (dE : ℝ) 3) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    positivity
  refine le_trans ?_ (hStark E β₁ hβ0 hβ1 hzero)
  rw [show c_Stark / 3 * (QE : ℝ) ^ (-(2 : ℝ)) = c_Stark / (3 * (QE : ℝ) ^ 2) by
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQpos.le, Real.rpow_natCast]
    ring]
  exact div_le_div_of_nonneg_left hc_pos.le hden_pos hden_le

private lemma dedekind_dyadic_params {C_mel C_card c_eff Q β₁ : ℝ}
    (hCmel1 : 1 ≤ C_mel) (hCcard1 : 1 ≤ C_card) (hceff_pos : 0 < c_eff)
    (hQ2 : 2 ≤ Q) (hβ34 : 3 / 4 < β₁) (hβ1 : β₁ < 1)
    (heff : c_eff * Q ^ (-(2 : ℝ)) ≤ 1 - β₁)
    (hsmall : (1 - β₁) * Real.log Q ≤
      Real.log 2 / (24 + 4 * Real.log (108 * C_mel) / Real.log 2)) :
    ∃ z Y₀ : ℝ, 1 ≤ z ∧ 2 ≤ Y₀ ∧ Q ≤ Y₀ ∧ z ≤ Y₀ ∧
      z ^ (1 - β₁) ≤ 2 ∧ z ^ (1 / 2 - β₁) ≤ (108 * C_mel * Q ^ 6)⁻¹ ∧
      Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
      Real.log Y₀ ≤ 544 * Real.log Q +
        max 0 (8 * Real.log (((27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8) / c_eff)) ∧
      27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ (1 - β₁) * Real.sqrt Y₀ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hQ1, hQpos⟩ : 1 ≤ Q ∧ 0 < Q := ⟨by linarith, by linarith⟩
  have h1β_pos : 0 < 1 - β₁ := by linarith
  have hlogQ_ge : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2
  let Cz : ℝ := 24 + 4 * Real.log (108 * C_mel) / Real.log 2
  have hCz_pos : 0 < Cz := by
    have hnn : 0 ≤ Real.log (108 * C_mel) := Real.log_nonneg (by linarith); positivity
  let K₀ : ℝ := (27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8
  have hK₀_ge : 100 ≤ K₀ := by
    have h1 : (1 : ℝ) ≤ (108 * C_mel) ^ 8 := one_le_pow₀ (by linarith)
    nlinarith [show 0 ≤ 27 * C_mel * C_card ^ 2 by positivity]
  let z : ℝ := (108 * C_mel * Q ^ 6) ^ 4
  have hz1 : 1 ≤ z := one_le_pow₀ (by nlinarith [one_le_pow₀ hQ1 (n := 6)])
  have hzpos : 0 < z := by linarith
  have hlogz_le : Real.log z ≤ Cz * Real.log Q := by
    have hlz : Real.log z = 4 * (Real.log (108 * C_mel) + 6 * Real.log Q) := by
      dsimp only [z]; rw [Real.log_pow, Real.log_mul (by linarith) (pow_pos hQpos 6).ne',
        Real.log_pow]; push_cast; ring
    have hrat : Real.log (108 * C_mel) ≤ (Real.log (108 * C_mel) / Real.log 2) * Real.log Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogQ_ge (Real.log_nonneg (by linarith))
    have heq : 4 * (Real.log (108 * C_mel) / Real.log 2 * Real.log Q) =
        4 * Real.log (108 * C_mel) / Real.log 2 * Real.log Q := by ring
    rw [hlz]; dsimp only [Cz]; linarith
  have hz_pow_le2 : z ^ (1 - β₁) ≤ 2 := by
    rw [Real.rpow_def_of_pos hzpos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log z * (1 - β₁) = (1 - β₁) * Real.log z := mul_comm _ _
      _ ≤ (1 - β₁) * (Cz * Real.log Q) := mul_le_mul_of_nonneg_left hlogz_le h1β_pos.le
      _ = Cz * ((1 - β₁) * Real.log Q) := by ring
      _ ≤ Cz * (Real.log 2 / Cz) := mul_le_mul_of_nonneg_left hsmall hCz_pos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hCz_pos.ne'
  have hz_half_sub : z ^ (1 / 2 - β₁) ≤ (108 * C_mel * Q ^ 6)⁻¹ := by
    refine (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith : 1 / 2 - β₁ ≤ -(1 / 4 : ℝ))).trans ?_
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast; rw [show (4 : ℝ) * -(1 / 4) = -1 by norm_num, Real.rpow_neg_one]
  let B₀ : ℝ := K₀ * Q ^ 66 / (1 - β₁); let Y₀ : ℝ := B₀ ^ 8
  have hB₀_ge : 100 * Q ^ 66 ≤ B₀ := by
    dsimp only [B₀]; rw [le_div_iff₀ h1β_pos]
    nlinarith [pow_pos hQpos 66, mul_le_of_le_one_right (show 0 ≤ 100 * Q ^ 66 by positivity)
      (by linarith : 1 - β₁ ≤ 1)]
  have hB₀_ge1 : 1 ≤ B₀ := le_trans (by nlinarith [one_le_pow₀ hQ1 (n := 66)]) hB₀_ge
  have hY₀_ge2 : 2 ≤ Y₀ := le_trans (le_trans (by nlinarith [one_le_pow₀ hQ1 (n := 66)]) hB₀_ge)
    (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_geQ : Q ≤ Y₀ := le_trans (le_trans
    (by nlinarith [le_self_pow₀ hQ1 (show 66 ≠ 0 by norm_num)]) hB₀_ge)
    (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_ge_z : z ≤ Y₀ := by
    have hK_ge : (108 * C_mel) ^ 4 ≤ K₀ := by
      have h4_8 : (108 * C_mel) ^ 4 ≤ (108 * C_mel) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      dsimp only [K₀]; nlinarith [pow_pos (show 0 < 108 * C_mel by linarith) 4,
        show 0 ≤ 27 * C_mel * C_card ^ 2 by positivity]
    have hb : z ≤ B₀ := by
      rw [show z = (108 * C_mel) ^ 4 * Q ^ 24 by dsimp only [z]; ring]
      dsimp only [B₀]; rw [le_div_iff₀ h1β_pos]
      nlinarith [mul_le_mul hK_ge (pow_le_pow_right₀ hQ1 (show 24 ≤ 66 by norm_num))
        (by positivity) (by positivity)]
    exact le_trans hb (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_m8 : Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ := by
    dsimp only [Y₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast; rw [show (8 : ℝ) * -(1 / 8) = -1 by norm_num, Real.rpow_neg_one]
    dsimp only [B₀]; rw [inv_div]
    exact div_le_self h1β_pos.le (by nlinarith [one_le_pow₀ hQ1 (n := 66)])
  have hlogY₀ : Real.log Y₀ ≤ 544 * Real.log Q + max 0 (8 * Real.log (K₀ / c_eff)) := by
    have hB₀_le : B₀ ≤ (K₀ / c_eff) * Q ^ 68 := by
      dsimp only [B₀]; rw [div_le_iff₀ h1β_pos]
      have h2 : Q ^ (-(2 : ℝ)) * Q ^ 68 = Q ^ 66 := by
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQpos.le, Real.rpow_natCast]
        field_simp [hQpos.ne']
      calc K₀ * Q ^ 66 = (K₀ / c_eff) * (c_eff * (Q ^ (-(2 : ℝ)) * Q ^ 68)) := by
            rw [h2]; field_simp [hceff_pos.ne']
        _ = (K₀ / c_eff) * Q ^ 68 * (c_eff * Q ^ (-(2 : ℝ))) := by ring
        _ ≤ (K₀ / c_eff) * Q ^ 68 * (1 - β₁) := mul_le_mul_of_nonneg_left heff (by positivity)
    dsimp only [Y₀]; rw [Real.log_pow]; push_cast
    have hlog_le := Real.log_le_log (by linarith) hB₀_le
    rw [Real.log_mul (div_pos (by linarith) hceff_pos).ne' (pow_pos hQpos _).ne',
      Real.log_pow] at hlog_le
    push_cast at hlog_le; linarith [le_max_right (0 : ℝ) (8 * Real.log (K₀ / c_eff))]
  have hY₀_sqrt : 27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ (1 - β₁) * Real.sqrt Y₀ := by
    have hz2 : z ^ 2 = (108 * C_mel) ^ 8 * Q ^ 48 := by dsimp only [z]; ring
    have hsqrt_ge : B₀ ≤ Real.sqrt Y₀ := by
      dsimp only [Y₀]; rw [show B₀ ^ 8 = (B₀ ^ 4) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg (by linarith) 4)]; exact le_self_pow₀ hB₀_ge1 (by norm_num)
    have h1 : 27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ K₀ * Q ^ 66 := by
      rw [hz2, show 27 * C_mel * C_card ^ 2 * Q ^ 18 * ((108 * C_mel) ^ 8 * Q ^ 48) =
          (27 * C_mel * C_card ^ 2) * ((108 * C_mel) ^ 8 * Q ^ 66) by ring,
        show K₀ * Q ^ 66 = (27 * C_mel * C_card ^ 2 + 100) * ((108 * C_mel) ^ 8 * Q ^ 66) by
          dsimp only [K₀]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ K₀ * Q ^ 66 := h1
      _ = (1 - β₁) * B₀ := by dsimp only [B₀]; field_simp [h1β_pos.ne']
      _ ≤ (1 - β₁) * Real.sqrt Y₀ := mul_le_mul_of_nonneg_left hsqrt_ge h1β_pos.le
  exact ⟨z, Y₀, hz1, hY₀_ge2, hY₀_geQ, hY₀_ge_z, hz_pow_le2, hz_half_sub, hY₀_m8, hlogY₀, hY₀_sqrt⟩

/-- **Explicit-exponent Deuring--Selberg dyadic prime upper bound for Dedekind zeta**:
assuming global Hecke--Tate analytic continuation (`hHT`), there exist absolute constants
`c₀ > 0` and `C_Y ≥ 0` such that whenever `dedekindZetaC E` has a real zero `β₁ ∈ (3 / 4, 1)`
with `1 - β₁ < 1 / 24` and `(1 - β₁) * log Q_E ≤ c₀` (`Q_E = |d_E| * [E : ℚ]^[E : ℚ]`), there is
a cutoff `Y₀ ≥ max 2 Q_E` with `Y₀ ^ (-1 / 8) ≤ 1 - β₁` and `log Y₀ ≤ 544 * log Q_E + C_Y` such
that for all `U ≥ Y₀`, `∑_{U < N(𝔓) ≤ 2 U} 1 ≤ 160 * (1 - β₁) * U`. -/
theorem dedekind_prime_dyadic_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∃ (c₀ C_Y : ℝ), 0 < c₀ ∧ 0 ≤ C_Y ∧
      ∀ (E : Type) [Field E] [NumberField E] (β₁ : ℝ),
        3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 → dedekindZetaC E (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log (((NumberField.discr E).natAbs *
          (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          (((NumberField.discr E).natAbs *
            (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ 544 * Real.log (((NumberField.discr E).natAbs *
            (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
              (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧
                  (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
                (1 : ℝ) else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨C_mel0, hCmel0_pos, hMel⟩ := hecke_mellin_bounds (HeckeTateSpec.toTuple hHT)
  have hMel1_hyp : MellinPart1Hyp C_mel0 := fun K _ _ 𝔪 ↦ (hMel K 𝔪).1
  obtain ⟨C_card0, _, hCard⟩ := idealNormLeFinset_card_le hCmel0_pos hMel1_hyp
  obtain ⟨c_eff, hceff_pos, hEff⟩ := stark_poly_lower_bound hHT
  let C_mel : ℝ := max C_mel0 1; let C_card : ℝ := max C_card0 1
  have hCmel1 : 1 ≤ C_mel := le_max_right _ _; have hCmel_ge : C_mel0 ≤ C_mel := le_max_left _ _
  have hCcard1 : 1 ≤ C_card := le_max_right _ _
  have hCcard_ge : C_card0 ≤ C_card := le_max_left _ _
  have hCz_pos : 0 < 24 + 4 * Real.log (108 * C_mel) / Real.log 2 := by
    have hnn : 0 ≤ Real.log (108 * C_mel) := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  refine ⟨Real.log 2 / (24 + 4 * Real.log (108 * C_mel) / Real.log 2),
    max 0 (8 * Real.log (((27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8) / c_eff)),
    div_pos (Real.log_pos (by norm_num)) hCz_pos, le_max_left _ _,
    fun E _ _ β₁ hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  let n : ℕ := Module.finrank ℚ E; let Q : ℕ := (NumberField.discr E).natAbs * n ^ n
  have hQ2 : 2 ≤ Q := by
    simpa [Modulus.one_finitePart, Ideal.absNorm_top, Q, n] using
      two_le_modulusAnalyticConductor_of_real_zero E (Modulus.one E) 1 β₁ (by linarith) hβ1
        (by rwa [heckeLFunctionC_one_eq_dedekindZetaC])
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  obtain ⟨hQ1r, hQpos, h1β_pos⟩ :
      (1 : ℝ) ≤ (Q : ℝ) ∧ (0 : ℝ) < (Q : ℝ) ∧ 0 < 1 - β₁ :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨z, Y₀, hz1, hY₀_ge2, hY₀_geQ, hY₀_ge_z, hz_pow_le2, hz_half_sub, hY₀_m8, hlogY₀,
      hY₀_sqrt⟩ := dedekind_dyadic_params hCmel1 hCcard1 hceff_pos hQ2r hβ34 hβ1
        (hEff E β₁ (by linarith) hβ1 hzero) hsmall
  have hzpos : 0 < z := by linarith
  have hsq_card : ((selbergDivisors E z).card : ℝ) ^ 2 ≤ C_card ^ 2 * (Q : ℝ) ^ 12 * z ^ 2 := by
    have hsub : selbergDivisors E z ⊆ idealNormLeFinset E z := fun 𝔡 h𝔡 ↦ by
      obtain ⟨h𝔡0, _, h𝔡z⟩ := mem_selbergDivisors.mp h𝔡; exact mem_idealNormLeFinset.mpr ⟨h𝔡0, h𝔡z⟩
    have hcard : ((selbergDivisors E z).card : ℝ) ≤ C_card * (Q : ℝ) ^ 6 * z :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans <| (hCard E z hz1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCcard_ge (pow_nonneg hQpos.le 6))
          hzpos.le)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans_eq (by ring)
  let R : ℝ := NumberField.dedekindZeta_residue E
  have hRpos : 0 < R := NumberField.dedekindZeta_residue_pos E
  have hMel_one (Y : ℝ) (hY : 0 < Y) :
      Summable (fun m : ℕ ↦ (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        Real.exp (-(m : ℝ) / Y)) ∧
      |(∑' m : ℕ, (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
          Real.exp (-(m : ℝ) / Y)) - R * Y| ≤ 27 * C_mel * (Q : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ) := by
    obtain ⟨hsum, hbd⟩ := mellin_one_real_bound hMel1_hyp E Y hY
    exact ⟨hsum, hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCmel_ge (by norm_num)) (pow_nonneg hQpos.le 6))
      (Real.rpow_nonneg hY.le _))⟩
  have hQ_mod_eq : (NumberField.discr E).natAbs * Ideal.absNorm (Modulus.one E).finitePart * n ^ n =
      Q := by rw [Modulus.one_finitePart, Ideal.absNorm_top, mul_one]
  obtain ⟨_, _, hMel3, _⟩ := hMel E (Modulus.one E)
  obtain ⟨hsum3, hbd3⟩ := hMel3 β₁ z hβ34 hβ1 hzpos hzero
  have hfn3 (m : ℕ) : Complex.reCLM (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m *
        ((m : ℝ) ^ (-β₁) : ℝ) * (Real.exp (-(m : ℝ) / z) : ℂ)) =
      (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) := by
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      normCoeff_one_im E m, mul_zero, sub_zero]
  have hre3 := (Complex.abs_re_le_norm _).trans hbd3
  have hmain_re : ((R : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) * (z : ℂ) ^ (1 - (β₁ : ℂ))).re =
      R * Real.Gamma (1 - β₁) * z ^ (1 - β₁) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hzpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.sub_re, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum3,
    tsum_congr hfn3, hQ_mod_eq, hmain_re] at hre3
  have hsum3_re : Summable fun m : ℕ ↦
      (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) := by
    convert hsum3.map Complex.reCLM Complex.reCLM.continuous using 1; ext m; exact (hfn3 m).symm
  have hRG : R / selbergG E z ≤ 18 * (1 - β₁) :=
    dedekind_ratio_le_eighteen_mul_sub hβ1 h1β24 hz1 hz_pow_le2 hRpos.le
      (by calc 27 * C_mel * (Q : ℝ) ^ 6 * z ^ (1 / 2 - β₁)
            ≤ 27 * C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ :=
              mul_le_mul_of_nonneg_left hz_half_sub (by positivity)
          _ = 1 / 4 := by field_simp [hQpos.ne', (show 0 < C_mel by linarith).ne']; ring)
      (hMel_one z hzpos).1 (by linarith [(abs_le.mp (hMel_one z hzpos).2).2]) hsum3_re
      (by
        have h1 : C_mel0 * (Q : ℝ) ^ 5 * z ^ (1 / 2 - β₁) ≤
            C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ :=
          mul_le_mul (mul_le_mul hCmel_ge (pow_le_pow_right₀ hQ1r (by norm_num))
            (pow_nonneg hQpos.le 5) (by linarith)) hz_half_sub (Real.rpow_nonneg hzpos.le _)
            (by positivity)
        have h2 : C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ = 1 / 108 := by
          field_simp [hQpos.ne', (show 0 < C_mel by linarith).ne']
        linarith [(abs_le.mp hre3).1])
  refine ⟨Y₀, hY₀_ge2, hY₀_geQ, hY₀_m8, hlogY₀, fun U hU ↦ ?_⟩
  have hUpos : 0 < U := by linarith
  have hsel := dedekind_selberg_dyadic_bound hz1 (hY₀_ge_z.trans hU) hUpos (by positivity) hMel_one
  have hmain_bd : R * U / selbergG E z ≤ 18 * (1 - β₁) * U := by
    rw [show R * U / selbergG E z = (R / selbergG E z) * U by ring]
    exact mul_le_mul_of_nonneg_right hRG hUpos.le
  have herr_bd : ((selbergDivisors E z).card : ℝ) ^ 2 *
      (27 * C_mel * (Q : ℝ) ^ 6 * U ^ (1 / 2 : ℝ)) ≤ (1 - β₁) * U := by
    have hsqrtU : Real.sqrt Y₀ ≤ U ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith) hU (by norm_num)
    have hUeq : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by rw [← Real.rpow_add hUpos]; norm_num
    calc _ ≤ (C_card ^ 2 * (Q : ℝ) ^ 12 * z ^ 2) * (27 * C_mel * (Q : ℝ) ^ 6 * U ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_card (by positivity)
      _ = (27 * C_mel * C_card ^ 2 * (Q : ℝ) ^ 18 * z ^ 2) * U ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((1 - β₁) * U ^ (1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hY₀_sqrt.trans (mul_le_mul_of_nonneg_left hsqrtU h1β_pos.le))
            (by positivity)
      _ = (1 - β₁) * U := by rw [mul_assoc, hUeq]
  exact hsel.trans (by nlinarith [mul_pos h1β_pos hUpos])

private lemma log_max_le_of_le {a b c : ℝ} (hac : Real.log a ≤ c) (hbc : Real.log b ≤ c) :
    Real.log (max a b) ≤ c := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma quadratic_conductor_bound_le (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K)
    (hQ2 : 2 ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K)) :
    (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) ≤
      (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart *
        (2 * Module.finrank ℚ K) ^ (2 * Module.finrank ℚ K) ∧
    (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart *
        (2 * Module.finrank ℚ K) ^ (2 * Module.finrank ℚ K) ≤
      2 * ((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K)) ^ 3 := by
  set n : ℕ := Module.finrank ℚ K; set d : ℕ := (NumberField.discr K).natAbs
  set m : ℕ := Ideal.absNorm 𝔪.finitePart; set Q : ℕ := d * m * n ^ n
  have h2Q : 2 ≤ Q := hQ2
  have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have h2n : (2 * n) ^ (2 * n) = 4 ^ n * (n ^ n) ^ 2 := by
    rw [mul_pow, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm 2 n, pow_mul]
  have hQ_le : Q ≤ d ^ 2 * m * (2 * n) ^ (2 * n) := by
    have hdsq : d ≤ d ^ 2 := by nlinarith
    have hn2n : n ^ n ≤ (2 * n) ^ (2 * n) :=
      (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul_right m hdsq) hn2n
  have h4n : 4 ^ n ≤ 2 * Q := by
    by_cases hn1 : n = 1
    · rw [hn1, pow_one]; omega
    · by_cases h4 : 4 ≤ n
      · have h1 : 4 ^ n ≤ n ^ n := Nat.pow_le_pow_left h4 n
        have h2 : n ^ n ≤ Q := by
          dsimp only [Q]; calc n ^ n = 1 * 1 * n ^ n := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hd_pos hm_pos)
        exact (h1.trans h2).trans (Nat.le_mul_of_pos_left Q (by norm_num))
      · have hn_gt1 : 1 < n := by omega
        have h3d : 3 ≤ d :=
          TauCeti.ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank (K := K) hn_gt1
        have hQ_ge : 3 * n ^ n ≤ Q := by
          dsimp only [Q]; calc 3 * n ^ n = 3 * 1 * n ^ n := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h3d hm_pos)
        have h_cases : 4 ^ n ≤ 2 * (3 * n ^ n) := by
          have hn23 : n = 2 ∨ n = 3 := by omega
          rcases hn23 with h2 | h3 <;> [rw [h2]; rw [h3]] <;> norm_num
        exact h_cases.trans (Nat.mul_le_mul_left 2 hQ_ge)
  have hm_le_sq : d ^ 2 * m * (n ^ n) ^ 2 ≤ Q ^ 2 := by
    have h1 : d ^ 2 * m * (n ^ n) ^ 2 = (d ^ 2 * (n ^ n) ^ 2) * (m * 1) := by ring
    have h2 : Q ^ 2 = (d ^ 2 * (n ^ n) ^ 2) * (m * m) := by dsimp only [Q]; ring
    rw [h1, h2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m hm_pos)
  refine ⟨hQ_le, ?_⟩
  calc d ^ 2 * m * (2 * n) ^ (2 * n) = 4 ^ n * (d ^ 2 * m * (n ^ n) ^ 2) := by rw [h2n]; ring
    _ ≤ (2 * Q) * Q ^ 2 := Nat.mul_le_mul h4n hm_le_sq
    _ = 2 * Q ^ 3 := by ring

/-- **Explicit-exponent Deuring--Selberg dyadic prime upper bound over arbitrary number fields**:
assuming global Hecke--Tate analytic continuation (`hHT`), there exist absolute constants
`c₀ > 0` and `C_Y ≥ 0` such that whenever a real ray class character `χ₁` modulo `𝔪` over a
number field `K` (`χ₁ ^ 2 = 1`) has a real zero `β₁ ∈ (3 / 4, 1)` with `1 - β₁ < 1 / 24` and
`(1 - β₁) * log Q_K ≤ c₀` (`Q_K = |d_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ]`), there is a cutoff
`Y₀ ≥ max 2 Q_K` with `Y₀ ^ (-1 / 8) ≤ 1 - β₁` and
`log Y₀ ≤ 544 * log (|d_K|^2 * N(𝔪_f) * (2 * [K : ℚ]) ^ (2 * [K : ℚ])) + C_Y` above which
every dyadic prime sum satisfies `∑_{U < N(𝔭) ≤ 2 U} r(𝔭) ≤ 160 * (1 - β₁) * U`. -/
theorem deuring_prime_dyadic_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∃ (c₀ C_Y : ℝ), 0 < c₀ ∧ 0 ≤ C_Y ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K)
        (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ),
        χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ 544 * Real.log (((NumberField.discr K).natAbs ^ 2 *
            Ideal.absNorm 𝔪.finitePart *
            (2 * Module.finrank ℚ K) ^ (2 * Module.finrank ℚ K) : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
              (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
                  (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
                (if χ₁ = 1 then (1 : ℝ)
                  else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re)
              else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨c₀_D, C_D, hcD_pos, hCD0, hDed⟩ := dedekind_prime_dyadic_bound hHT
  refine ⟨c₀_D / 4, C_D, by positivity, hCD0,
    fun K _ _ 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  let n : ℕ := Module.finrank ℚ K
  let Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  let B : ℕ := (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart * (2 * n) ^ (2 * n)
  have hQ2 : 2 ≤ Q :=
    two_le_modulusAnalyticConductor_of_real_zero K 𝔪 χ₁ β₁ (by linarith) hβ1 hzero
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  obtain ⟨hQpos, hlogQ_nn, h1β_pos⟩ :
      (0 : ℝ) < (Q : ℝ) ∧ 0 ≤ Real.log (Q : ℝ) ∧ 0 < 1 - β₁ :=
    ⟨by linarith, Real.log_nonneg (by linarith), by linarith⟩
  have hd_pos : 1 ≤ (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm_pos : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hnn_pos : 1 ≤ n ^ n := Nat.one_le_pow n n Module.finrank_pos
  obtain ⟨hQ_le_B, hB_le_2Q3⟩ := quadratic_conductor_bound_le K 𝔪 hQ2
  have hlogQ_le_B : Real.log (Q : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log hQpos (by exact_mod_cast hQ_le_B)
  by_cases hχ1 : χ₁ = 1
  · subst hχ1; simp only [↓reduceIte]; rw [heckeLFunctionC_one_eq_dedekindZetaC] at hzero
    let QK : ℕ := (NumberField.discr K).natAbs * n ^ n
    have hQK_le : QK ≤ Q :=
      Nat.mul_le_mul_right (n ^ n) (Nat.le_mul_of_pos_right _ hm_pos)
    have hlogQK_le : Real.log (QK : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd_pos hnn_pos)) (by exact_mod_cast hQK_le)
    obtain ⟨Y₀K, hY2, _, hYm8, hlogYK, hbdK⟩ := hDed K β₁ hβ34 hβ1 h1β24 hzero
      (by nlinarith [mul_le_mul_of_nonneg_left hlogQK_le h1β_pos.le])
    exact ⟨max Y₀K (Q : ℝ), le_trans hY2 (le_max_left _ _), le_max_right _ _,
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by norm_num)).trans hYm8,
      log_max_le_of_le (by linarith) (by linarith),
      fun U hU ↦ hbdK U (le_trans (le_max_left _ _) hU)⟩
  · simp only [ite_eq_right hχ1]
    obtain ⟨E, _, _, hfinQE, hdiscrE, hzeroE, hdom⟩ :=
      quadratic_extension_of_realChar hHT hχ1 hsq hβ1 hzero
    let QE : ℕ := (NumberField.discr E).natAbs * Module.finrank ℚ E ^ Module.finrank ℚ E
    have hQE_pos : (0 : ℝ) < (QE : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) (Nat.pow_pos Module.finrank_pos))
    have hQE_le_B : QE ≤ B := by
      dsimp only [QE, B]; rw [hfinQE]; exact Nat.mul_le_mul_right _ hdiscrE
    have hQE_le_Q4 : QE ≤ Q ^ 4 :=
      hQE_le_B.trans (hB_le_2Q3.trans ((Nat.mul_le_mul_right (Q ^ 3) hQ2).trans_eq (by ring)))
    have hlogQE_le_B : Real.log (QE : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hQE_pos (by exact_mod_cast hQE_le_B)
    have hlogQE_le_4Q : Real.log (QE : ℝ) ≤ 4 * Real.log (Q : ℝ) := by
      simpa [Real.log_pow] using
        Real.log_le_log hQE_pos (by exact_mod_cast hQE_le_Q4 : (QE : ℝ) ≤ (Q : ℝ) ^ 4)
    obtain ⟨Y₀E, hY2, _, hYm8, hlogYE, hbdE⟩ := hDed E β₁ hβ34 hβ1 h1β24 hzeroE
      (by nlinarith [mul_le_mul_of_nonneg_left hlogQE_le_4Q h1β_pos.le])
    have hm_le_Q : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hd_pos).trans (Nat.le_mul_of_pos_right _ hnn_pos)
    exact ⟨max Y₀E (Q : ℝ), le_trans hY2 (le_max_left _ _), le_max_right _ _,
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by norm_num)).trans hYm8,
      log_max_le_of_le (by linarith) (by linarith),
      fun U hU ↦ (hdom U (hm_le_Q.trans ((le_max_right Y₀E (Q : ℝ)).trans hU))).trans
        (hbdE U (le_trans (le_max_left _ _) hU))⟩

/-- **Conductor-normalized Deuring--Selberg dyadic prime upper bound over arbitrary number
fields**: immediate corollary of `deuring_prime_dyadic_bound` expressing the cutoff as
`log Y₀ ≤ 1632 * log Q_K + C_Y` (`Q_K = |d_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ]`). -/
theorem deuring_prime_dyadic_bound_conductor
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∃ (c₀ C_Y : ℝ), 0 < c₀ ∧ 0 ≤ C_Y ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K)
        (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ),
        χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ 1632 * Real.log (((NumberField.discr K).natAbs *
            Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
              (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
                  (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
                (if χ₁ = 1 then (1 : ℝ)
                  else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re)
              else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀0, hBound⟩ := deuring_prime_dyadic_bound hHT
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨c₀, C₀ + 544 * Real.log 2, hc₀_pos, by positivity,
    fun K _ _ 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  obtain ⟨Y₀, hY2, hYQ, hYm8, hlogY, hbd⟩ :=
    hBound K 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero hsmall
  let n : ℕ := Module.finrank ℚ K
  let Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  let B : ℕ := (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart * (2 * n) ^ (2 * n)
  have hQ2 : 2 ≤ Q :=
    two_le_modulusAnalyticConductor_of_real_zero K 𝔪 χ₁ β₁ (by linarith) hβ1 hzero
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  obtain ⟨hQ_le_B, hB_le_2Q3⟩ := quadratic_conductor_bound_le K 𝔪 hQ2
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hQpos (by exact_mod_cast hQ_le_B)
  have hlogB_le : Real.log (B : ℝ) ≤ Real.log 2 + 3 * Real.log (Q : ℝ) := by
    calc Real.log (B : ℝ) ≤ Real.log (2 * (Q : ℝ) ^ 3) :=
          Real.log_le_log hB_pos (by exact_mod_cast hB_le_2Q3)
      _ = Real.log 2 + Real.log ((Q : ℝ) ^ 3) := Real.log_mul (by norm_num) (pow_pos hQpos 3).ne'
      _ = Real.log 2 + 3 * Real.log (Q : ℝ) := by rw [Real.log_pow]; push_cast; ring
  exact ⟨Y₀, hY2, hYQ, hYm8, by linarith, hbd⟩

/-- **Real negativity of `dedekindZetaC ℚ` on `(0, 1)`**: for every `β ∈ Set.Ioo (0 : ℝ) 1`,
`(dedekindZetaC ℚ (β : ℂ)).re < 0` and `(dedekindZetaC ℚ (β : ℂ)).im = 0`. -/
theorem dedekindZetaC_rat_lt_zero_of_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (dedekindZetaC ℚ (β : ℂ)).re < 0 ∧ (dedekindZetaC ℚ (β : ℂ)).im = 0 := by
  have hs1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.2.ne
  rw [dedekindZetaC_rat_eq_riemannZeta hs1]
  open scoped ComplexOrder in
  have hlt := Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hβ.1 hβ.2)
  rw [Complex.zero_re, Complex.zero_im] at hlt; exact hlt

/-- **Base-case nonvanishing over `ℚ`**: for every `β ∈ Set.Ioo (0 : ℝ) 1`,
`dedekindZetaC ℚ (β : ℂ) ≠ 0`. -/
theorem dedekindZetaC_rat_ne_zero_of_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    dedekindZetaC ℚ (β : ℂ) ≠ 0 := by
  have hlt := dedekindZetaC_rat_lt_zero_of_mem_Ioo hβ
  intro h0; rw [h0, Complex.zero_re] at hlt; exact lt_irrefl (0 : ℝ) hlt.1

example :
    (dedekindZetaC ℚ ((1 / 2 : ℝ) : ℂ)).re < 0 ∧
      (dedekindZetaC ℚ ((1 / 2 : ℝ) : ℂ)).im = 0 ∧
      dedekindZetaC ℚ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt := dedekindZetaC_rat_lt_zero_of_mem_Ioo hmem
  exact ⟨hlt.1, hlt.2, dedekindZetaC_rat_ne_zero_of_mem_Ioo hmem⟩

/-- **Explicit-exponent Deuring--Selberg dyadic prime upper bound over `ℚ`**: assuming global
Hecke--Tate analytic continuation (`hHT`), there exist absolute constants `c₀ > 0` and `C_Y ≥ 0`
such that whenever a quadratic ray class character `χ₁` modulo `𝔪` over `ℚ` (`χ₁ ^ 2 = 1`) has a
real zero `β₁ ∈ (3 / 4, 1)` with `1 - β₁ < 1 / 24` and `(1 - β₁) * log N(𝔪_f) ≤ c₀`, there is a
cutoff `Y₀ ≥ max 2 N(𝔪_f)` with `Y₀ ^ (-1 / 8) ≤ 1 - β₁` and
`log Y₀ ≤ 544 * log N(𝔪_f) + C_Y` above which every dyadic prime sum satisfies
`∑_{U < N(𝔭) ≤ 2 U} (1 + Re(χ₁(𝔭))) ≤ 160 * (1 - β₁) * U` (`χ₁ = 1` is vacuous over `ℚ` since
`dedekindZetaC ℚ (β₁ : ℂ) ≠ 0` on `(0, 1)`). -/
theorem deuring_prime_dyadic_bound_rat
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpec χ d) :
    ∃ (c₀ C_Y : ℝ), 0 < c₀ ∧ 0 ≤ C_Y ∧
      ∀ (𝔪 : Modulus ℚ) (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ),
        χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ 544 * Real.log ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔭 : HeightOneSpectrum (𝓞 ℚ),
              (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
                  (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
                1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re
              else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀0, hBound⟩ := deuring_prime_dyadic_bound hHT
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨c₀, C₀ + 544 * Real.log 4, hc₀_pos, by positivity,
    fun 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  have hχ1 : χ₁ ≠ 1 := by
    intro h1; subst h1; rw [heckeLFunctionC_one_eq_dedekindZetaC] at hzero
    exact dedekindZetaC_rat_ne_zero_of_mem_Ioo ⟨by linarith, hβ1⟩ hzero
  have hQ_rat : (NumberField.discr ℚ).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ ℚ) ^ (Module.finrank ℚ ℚ) = Ideal.absNorm 𝔪.finitePart := by
    simp only [NumberField.discr_rat, Int.natAbs_one, Module.finrank_self, pow_one, one_mul,
      mul_one]
  have hB_rat : (NumberField.discr ℚ).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart *
      (2 * Module.finrank ℚ ℚ) ^ (2 * Module.finrank ℚ ℚ) = 4 * Ideal.absNorm 𝔪.finitePart := by
    simp only [NumberField.discr_rat, Int.natAbs_one, one_pow, one_mul, Module.finrank_self,
      mul_one]; ring
  obtain ⟨Y₀, hY2, hYN, hYm8, hlogY, hbd⟩ :=
    hBound ℚ 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero (by rw [hQ_rat]; exact hsmall)
  rw [hQ_rat] at hYN; rw [hB_rat] at hlogY
  have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔪.finitePart : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
  have hlog_4N : Real.log ((4 * Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) =
      Real.log 4 + Real.log ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) := by
    push_cast; exact Real.log_mul (by norm_num) hN_pos.ne'
  rw [hlog_4N] at hlogY
  refine ⟨Y₀, hY2, hYN, hYm8, by linarith, fun U hU ↦ ?_⟩
  have hbdU := hbd U hU; simp only [ite_eq_right hχ1] at hbdU; exact hbdU

end PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic
