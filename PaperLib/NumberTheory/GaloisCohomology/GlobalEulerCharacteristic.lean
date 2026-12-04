/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.ArchimedeanSignature
public import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
public import PaperLib.NumberTheory.GaloisCohomology.CharacterExactness
public import PaperLib.NumberTheory.GaloisCohomology.KummerSelmerCard
public import PaperLib.NumberTheory.GaloisCohomology.LocalTateBridge
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Tate's Global Euler--Poincaré Characteristic and Prime-Field Rank Formulas

Let `F` be an algebraic number field of finite degree `[F : ℚ] = r₁ + 2 r₂` over `ℚ`, with ring of
integers `𝓞 F` and archimedean locus `InfinitePlace F`. For a finite discrete Galois module `M`
unramified outside a finite nonempty set `S` of height-one primes containing all primes dividing
`#M`, Tate's global Euler--Poincaré characteristic theorem asserts that the alternating rational
cardinality ratio `(#H⁰ · #H²) / #H¹` depends solely on the archimedean signature of `F` and the
real-place invariants `M^{G_w}`.

This module synthesizes the Pontryagin nine-term cardinality calculus (`CharacterExactness`), the
`p`-adic local Euler--Poincaré product bridge (`LocalTateBridge`), the archimedean involution
signature theory (`ArchimedeanSignature`), the unconditional Dirichlet `$S$-unit` and unramified
Kummer--Selmer cardinality theorem (`KummerSelmer`), and the `$S$-supported` Brauer `$n$-torsion`
reciprocity sequence (`BrauerTorsion`) inside `namespace GaloisCohomology.GlobalEuler`:

1. **Multiplicative three-term Euler--Poincaré calculus and global local-factor synthesis**:
   `eulerCharacteristicRatio`, invariance under equivalences and Pontryagin duality, product
   multiplicativity, nine-term long-exact multiplicativity from `NineTermExact`, compatibility with
   `LocalTateBridge.localEulerPoincareRatio`, degree-weighted archimedean equivalence, and the
   global finite-times-archimedean local Euler--Poincaré product identity
   `archimedeanFixedProd_mul_prod_localEulerPoincareRatio`.
2. **Kummer--Brauer degree-two cohomology and Tate's global Euler--Poincaré theorem**:
   canonical minimal ramification locus `primesDividing F n`, the `$S$-class` cokernel
   `SClassQuotient F S n` and split Kummer--Brauer carrier `KummerBrauerH2 F S n` with short exact
   sequence `kummerBrauerInl` and `kummerBrauerSnd`, general short-exact `H²` cardinality for any
   extension `0 → Cl_S(𝓞_F)/n → H² → Br_S(F)[n] → 0` (Neukirch, Schmidt, and Wingberg 2008,
   Proposition 8.3.11), unconditional global Euler--Poincaré formulas
   `tate_global_euler_natCard_muN` and `tate_global_euler_characteristic_muN` (Milne 2006, Ch. I,
   Theorem 5.1, and Neukirch, Schmidt, and Wingberg 2008, Theorem 8.7.4), `$S$-enlargement`
   invariance `eulerCharacteristicRatio_muN_eq_of_subset`, minimal-locus evaluation
   `tate_global_euler_characteristic_minimal`, and specializations to totally imaginary,
   cyclotomic, and odd-modulus settings.
3. **Prime-field `𝔽_p`-rank comparison between `H¹` and `H²` (NSW Corollary 8.7.5)**:
   exact `ZMod p`-dimension identity `finrank_h1_eq_of_eulerCharacteristicRatio` expressing
   `dim H¹ - dim H² - dim H⁰` as the sum of real-place `1 - σ_w` codimensions plus `r₂ · dim M`,
   universal lower and upper rank bounds, totally imaginary and totally real trivial-action rank
   identities, and the concrete cyclotomic action `muNLinearAction` separating `p = 2` (`r₂` shift)
   from odd primes `p ≠ 2` (`|V_∞(F)|` shift).
4. **Concrete arithmetic evaluations over `ℚ` and `ℚ(i)` and hypothesis sharpness**:
   explicit evaluations on `ℚ` at `{ratPrimeTwo}` (`#H⁰ = 2, #H¹ = 4, #H² = 2, χ = 1`),
   `{ratPrimeTwo, ratPrimeThree}` (`#H⁰ = 2, #H¹ = 8, #H² = 4, χ = 1`), and `{ratPrimeThree}` for
   `n = 3` (`#H⁰ = 1, #H¹ = 3, #H² = 1, χ = 1/3`), totally imaginary evaluation `χ = 1/n` on the
   Gaussian field `CyclotomicField 4 ℚ`, and two sharpness counterexamples proving that omitting
   real-place conjugation (`1/3 ≠ 1`) or omitting primes dividing `n` (`S = ∅, n = 3` on `ℚ`,
   giving `1 ≠ 1/3`) falsifies the global Euler--Poincaré formula.

## References

* J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., BookSurge, Ch. I §4--§5
  (Theorem 5.1).
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften 323, Springer, Ch. VIII §3 & §7
  (Proposition 8.3.11, Theorem 8.7.4, Corollary 8.7.5).
-/

public section

namespace PaperLib.GaloisCohomology.GlobalEuler

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory
open PaperLib.GaloisCohomology.CharacterExactness
open PaperLib.GaloisCohomology.LocalTateBridge
open PaperLib.GaloisCohomology.ArchimedeanSignature
open PaperLib.GaloisCohomology.KummerSelmer
open PaperLib.GaloisCohomology.BrauerTorsion

attribute [local instance] Classical.propDecidable

/-! ### 1. Multiplicative Three-Term Euler--Poincaré Calculus and Global Product Bridge -/

section EulerRatioCalculus

/-- The multiplicative three-term Euler--Poincaré characteristic ratio
`((Nat.card H0 : ℚ) * (Nat.card H2 : ℚ)) / (Nat.card H1 : ℚ)` of a degree-`(0, 1, 2)` cohomology
triple `(H0, H1, H2)`. -/
@[expose] noncomputable def eulerCharacteristicRatio (H0 H1 H2 : Type*) : ℚ :=
  ((Nat.card H0 : ℚ) * (Nat.card H2 : ℚ)) / (Nat.card H1 : ℚ)

/-- Unfolding formula for `eulerCharacteristicRatio`. -/
theorem eulerCharacteristicRatio_def (H0 H1 H2 : Type*) :
    eulerCharacteristicRatio H0 H1 H2 =
      ((Nat.card H0 : ℚ) * (Nat.card H2 : ℚ)) / (Nat.card H1 : ℚ) :=
  rfl

/-- `eulerCharacteristicRatio` is invariant under arbitrary type equivalences in each degree. -/
theorem eulerCharacteristicRatio_congr {H0 H0' H1 H1' H2 H2' : Type*}
    (e0 : H0 ≃ H0') (e1 : H1 ≃ H1') (e2 : H2 ≃ H2') :
    eulerCharacteristicRatio H0 H1 H2 = eulerCharacteristicRatio H0' H1' H2' := by
  simp only [eulerCharacteristicRatio_def, Nat.card_congr e0, Nat.card_congr e1,
    Nat.card_congr e2]

/-- `eulerCharacteristicRatio` is invariant under additive group equivalences in each degree. -/
theorem eulerCharacteristicRatio_addEquiv_congr {H0 H0' H1 H1' H2 H2' : Type*}
    [Add H0] [Add H0'] [Add H1] [Add H1'] [Add H2] [Add H2']
    (e0 : H0 ≃+ H0') (e1 : H1 ≃+ H1') (e2 : H2 ≃+ H2') :
    eulerCharacteristicRatio H0 H1 H2 = eulerCharacteristicRatio H0' H1' H2' :=
  eulerCharacteristicRatio_congr e0.toEquiv e1.toEquiv e2.toEquiv

/-- Swapping `H0` and `H2` preserves `eulerCharacteristicRatio`. -/
theorem eulerCharacteristicRatio_swap (H0 H1 H2 : Type*) :
    eulerCharacteristicRatio H2 H1 H0 = eulerCharacteristicRatio H0 H1 H2 := by
  simp only [eulerCharacteristicRatio_def, mul_comm]

/-- For finite nonempty carriers `H0`, `H1`, `H2`, `eulerCharacteristicRatio H0 H1 H2` is strictly
positive. -/
theorem eulerCharacteristicRatio_pos (H0 H1 H2 : Type*)
    [Finite H0] [Nonempty H0] [Finite H1] [Nonempty H1] [Finite H2] [Nonempty H2] :
    0 < eulerCharacteristicRatio H0 H1 H2 := by
  rw [eulerCharacteristicRatio_def]
  exact div_pos
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))
    (Nat.cast_pos.mpr Nat.card_pos)

/-- When all three carriers are nonempty subsingletons, `eulerCharacteristicRatio` equals `1`. -/
theorem eulerCharacteristicRatio_subsingleton (H0 H1 H2 : Type*)
    [Subsingleton H0] [Nonempty H0] [Subsingleton H1] [Nonempty H1]
    [Subsingleton H2] [Nonempty H2] :
    eulerCharacteristicRatio H0 H1 H2 = 1 := by
  obtain ⟨x0⟩ := ‹Nonempty H0›
  obtain ⟨x1⟩ := ‹Nonempty H1›
  obtain ⟨x2⟩ := ‹Nonempty H2›
  rw [eulerCharacteristicRatio_def, Nat.card_of_subsingleton x0,
    Nat.card_of_subsingleton x1, Nat.card_of_subsingleton x2]
  norm_num

/-- `eulerCharacteristicRatio` is multiplicative with respect to Cartesian products in each
cohomological degree. -/
theorem eulerCharacteristicRatio_prod (A0 B0 A1 B1 A2 B2 : Type*) :
    eulerCharacteristicRatio (A0 × B0) (A1 × B1) (A2 × B2) =
      eulerCharacteristicRatio A0 A1 A2 * eulerCharacteristicRatio B0 B1 B2 := by
  simp only [eulerCharacteristicRatio_def, Nat.card_prod, Nat.cast_mul]
  rw [div_mul_div_comm, mul_mul_mul_comm]

/-- Pontryagin duality swaps degrees `0` and `2` while preserving `eulerCharacteristicRatio` for
discrete abelian groups. -/
theorem eulerCharacteristicRatio_characterModule (H0 H1 H2 : Type*)
    [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] :
    eulerCharacteristicRatio (CharacterModule H2) (CharacterModule H1) (CharacterModule H0) =
      eulerCharacteristicRatio H0 H1 H2 := by
  simp only [eulerCharacteristicRatio_def, TauCeti.natCard_characterModule, mul_comm]

/-- Over a finite compatible `p`-adic local extension `K / ℚ_[p]`, `eulerCharacteristicRatio` on
continuous Galois cohomology `(H⁰, H¹, H²)` coincides with `localEulerPoincareRatio`. -/
theorem eulerCharacteristicRatio_continuousCohomology_eq_localEulerPoincareRatio
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
    (n : ℕ) [NeZero n] (A : GalRep n K) [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    eulerCharacteristicRatio (continuousCohomology 0 A)
        (continuousCohomology 1 A) (continuousCohomology 2 A) =
      localEulerPoincareRatio A := by
  have _ := FinitePadicExtension.charZero K p
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have _ : Finite (continuousCohomology 0 A) := finite_H hnK A Fact.out (by omega)
  have _ : Finite (continuousCohomology 2 A) := finite_H hnK A Fact.out (by omega)
  have hnum_ne :
      (Nat.card (continuousCohomology 0 A) : ℚ) *
        (Nat.card (continuousCohomology 2 A) : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hec := eulerCharacteristic_mixed p K n (NeZero.ne n) A inferInstance
  rw [eulerCharacteristicRatio_def, localEulerPoincareRatio_eq p K n A, hec,
    Nat.cast_mul, Nat.cast_mul, div_mul_eq_div_div, div_self hnum_ne, one_div]

/-- **Division-free nine-term Euler--Poincaré cardinality identity**: for any nine-term exact
sequence `0 → A₀ → B₀ → C₀ → A₁ → B₁ → C₁ → A₂ → B₂ → C₂ → 0` of discrete abelian groups,
`(|B₀| * |B₂|) * (|A₁| * |C₁|) = (|A₀| * |A₂|) * (|C₀| * |C₂|) * |B₁|`. -/
theorem nineTerm_eulerCharacteristic_natCard_mul
    {A₀ B₀ C₀ A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    {f₀ : A₀ →+ B₀} {g₀ : B₀ →+ C₀} {h₀ : C₀ →+ A₁}
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₂}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    (hex : NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂) :
    (Nat.card B₀ * Nat.card B₂) * (Nat.card A₁ * Nat.card C₁) =
      (Nat.card A₀ * Nat.card A₂) * (Nat.card C₀ * Nat.card C₂) * Nat.card B₁ := by
  have halt := hex.natCard_alternating
  linarith [show Nat.card A₀ * Nat.card C₀ * Nat.card B₁ * Nat.card A₂ * Nat.card C₂ =
      (Nat.card A₀ * Nat.card A₂) * (Nat.card C₀ * Nat.card C₂) * Nat.card B₁ by ring,
    show Nat.card B₀ * Nat.card A₁ * Nat.card C₁ * Nat.card B₂ =
      (Nat.card B₀ * Nat.card B₂) * (Nat.card A₁ * Nat.card C₁) by ring]

/-- **Long-exact multiplicativity of `eulerCharacteristicRatio`**: in a nine-term exact sequence
`0 → A₀ → B₀ → C₀ → A₁ → B₁ → C₁ → A₂ → B₂ → C₂ → 0` with finite degree-one groups `A₁, B₁, C₁`,
the middle ratio equals the product of the outer ratios. -/
theorem nineTerm_eulerCharacteristicRatio_eq_mul
    {A₀ B₀ C₀ A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
    [AddCommGroup A₁] [Finite A₁] [AddCommGroup B₁] [Finite B₁]
    [AddCommGroup C₁] [Finite C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    {f₀ : A₀ →+ B₀} {g₀ : B₀ →+ C₀} {h₀ : C₀ →+ A₁}
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₂}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    (hex : NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂) :
    eulerCharacteristicRatio B₀ B₁ B₂ =
      eulerCharacteristicRatio A₀ A₁ A₂ * eulerCharacteristicRatio C₀ C₁ C₂ := by
  have hB1 : (Nat.card B₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hAC1 : (Nat.card A₁ : ℚ) * (Nat.card C₁ : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simp only [eulerCharacteristicRatio_def]
  rw [div_mul_div_comm, div_eq_div_iff hB1 hAC1]
  exact_mod_cast nineTerm_eulerCharacteristic_natCard_mul hex

/-- Unbundled nine-term long-exact multiplicativity of `eulerCharacteristicRatio`. -/
theorem eulerCharacteristicRatio_eq_mul_of_nineTerm_exact
    {A₀ B₀ C₀ A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
    [AddCommGroup A₁] [Finite A₁] [AddCommGroup B₁] [Finite B₁]
    [AddCommGroup C₁] [Finite C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    (f₀ : A₀ →+ B₀) (g₀ : B₀ →+ C₀) (h₀ : C₀ →+ A₁)
    (f₁ : A₁ →+ B₁) (g₁ : B₁ →+ C₁) (h₁ : C₁ →+ A₂)
    (f₂ : A₂ →+ B₂) (g₂ : B₂ →+ C₂)
    (hf₀ : Function.Injective f₀) (hfg₀ : Function.Exact f₀ g₀)
    (hgh₀ : Function.Exact g₀ h₀) (hhf₀ : Function.Exact h₀ f₁)
    (hfg₁ : Function.Exact f₁ g₁) (hgh₁ : Function.Exact g₁ h₁)
    (hhf₁ : Function.Exact h₁ f₂) (hfg₂ : Function.Exact f₂ g₂)
    (hg₂ : Function.Surjective g₂) :
    eulerCharacteristicRatio B₀ B₁ B₂ =
      eulerCharacteristicRatio A₀ A₁ A₂ * eulerCharacteristicRatio C₀ C₁ C₂ :=
  nineTerm_eulerCharacteristicRatio_eq_mul
    (NineTermExact.mk hf₀ hfg₀ hgh₀ hhf₀ hfg₁ hgh₁ hhf₁ hfg₂ hg₂)

/-- **Degree-weighted archimedean equivalence**: for any number field `F`, finite abelian group
`M`, and archimedean action `σ : InfinitePlace F → (M ≃+ M)`, `tateArchimedeanEulerRatio F σ`
equals `(archimedeanFixedProd F σ : ℚ) / (Nat.card M : ℚ) ^ Module.finrank ℚ F`, proved by
canceling `(Nat.card M) ^ nrComplexPlaces F` between `archimedeanFixedProd_eq_realProd_mul` and
`[F : ℚ] = |V_∞(F)| + nrComplexPlaces F`. -/
theorem tateArchimedeanEulerRatio_eq_archimedeanFixedProd_div
    (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] [Finite M]
    {σ : InfinitePlace F → (M ≃+ M)} (hσ : IsArchimedeanAction F σ) :
    tateArchimedeanEulerRatio F σ =
      (archimedeanFixedProd F σ : ℚ) / ((Nat.card M : ℚ) ^ Module.finrank ℚ F) := by
  rw [tateArchimedeanEulerRatio_eq_realProd_div F hσ,
    archimedeanFixedProd_eq_realProd_mul F hσ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  have hdeg : Module.finrank ℚ F =
      Fintype.card (InfinitePlace F) + InfinitePlace.nrComplexPlaces F := by
    have hsig := (nrRealPlaces_add_two_mul_nrComplexPlaces_eq F).1
    have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
    omega
  rw [hdeg, pow_add]
  have hpow_ne : ((Nat.card M : ℚ) ^ InfinitePlace.nrComplexPlaces F) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (mul_div_mul_right _ _ hpow_ne).symm

/-- **Global finite-times-archimedean local Euler--Poincaré product identity**: multiplying the
archimedean fixed-point product `archimedeanFixedProd F σ` by the product of nonarchimedean
`localEulerPoincareRatio (A p v)` over all primes `p ∣ #M` and places `v ∈ S p` above `p` (whose
local degrees `[K p v : ℚ_[p]]` sum to `[F : ℚ]`) yields `tateArchimedeanEulerRatio F σ`. -/
theorem archimedeanFixedProd_mul_prod_localEulerPoincareRatio
    (F : Type*) [Field F] [NumberField F]
    {M : Type*} [AddCommGroup M] [Finite M]
    {σ : InfinitePlace F → (M ≃+ M)} (hσ : IsArchimedeanAction F σ)
    (n : ℕ) [NeZero n] {ι : ℕ → Type*} (S : ∀ p, Finset (ι p))
    (K : ∀ p, ι p → Type)
    [∀ p v, Field (K p v)] [∀ p v, ValuativeRel (K p v)]
    [∀ p v, TopologicalSpace (K p v)] [∀ p v, IsNonarchimedeanLocalField (K p v)]
    [∀ p [Fact p.Prime] (v : ι p), FinitePadicExtension (K p v) p]
    (hdeg : ∀ p [Fact p.Prime], p ∈ (Nat.card M).primeFactors →
      ∑ v ∈ S p, Module.finrank ℚ_[p] (K p v) = Module.finrank ℚ F)
    (A : ∀ p v, GalRep n (K p v))
    [∀ p v, Finite (A p v).V]
    [∀ p v, Fact (IsSmoothDiscrete (ZMod n) (A p v))]
    (hcard : ∀ p ∈ (Nat.card M).primeFactors, ∀ v ∈ S p, Nat.card (A p v).V = Nat.card M) :
    (archimedeanFixedProd F σ : ℚ) *
        (∏ p ∈ (Nat.card M).primeFactors, ∏ v ∈ S p, localEulerPoincareRatio (A p v)) =
      tateArchimedeanEulerRatio F σ := by
  rw [prod_localEulerPoincareRatio_eq_inv_natCard_pow Nat.card_pos (Module.finrank ℚ F) n S K
      hdeg A hcard,
    Nat.cast_pow, ← div_eq_mul_inv,
    ← tateArchimedeanEulerRatio_eq_archimedeanFixedProd_div F hσ]

end EulerRatioCalculus

/-! ### 2. Minimal Ramification Locus, Kummer--Brauer `H²`, and Tate's Global Formula -/

section MinimalLocusAndCarrier

/-- Finiteness of the set of height-one primes `v` of `𝓞 F` containing `(n : 𝓞 F)` for `n ≠ 0`. -/
theorem finite_primesDividing_set (F : Type*) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] :
    ({v : HeightOneSpectrum (𝓞 F) | (n : 𝓞 F) ∈ v.asIdeal}).Finite := by
  have hmk_inj : Function.Injective (FinitePlace.mk (K := F)) := by
    intro u v huv
    simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal huv
  have hnF : algebraMap (𝓞 F) F (n : 𝓞 F) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ((FinitePlace.hasFiniteMulSupport hnF).preimage hmk_inj.injOn).subset fun v hv ↦ ?_
  change FinitePlace.mk v (algebraMap (𝓞 F) F (n : 𝓞 F)) ≠ 1
  rw [ne_eq, NumberField.FinitePlace.mk_apply_eq_one_iff, v.valuation_of_algebraMap]
  intro hval
  have hlt : v.intValuation (n : 𝓞 F) < 1 :=
    (v.intValuation_lt_one_iff_dvd (n : 𝓞 F)).mpr (Ideal.dvd_span_singleton.mpr hv)
  rw [hval] at hlt
  exact lt_irrefl 1 hlt

/-- Canonical finite set of height-one primes `v` of `𝓞 F` dividing a nonzero natural number `n`
(characterized by `(n : 𝓞 F) ∈ v.asIdeal`). -/
@[expose] noncomputable def primesDividing (F : Type*) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] : Finset (HeightOneSpectrum (𝓞 F)) :=
  (finite_primesDividing_set F n).toFinset

/-- Membership in `primesDividing F n` holds iff `(n : 𝓞 F) ∈ v.asIdeal`. -/
@[simp]
theorem mem_primesDividing_iff (F : Type*) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ primesDividing F n ↔ (n : 𝓞 F) ∈ v.asIdeal :=
  Set.Finite.mem_toFinset (finite_primesDividing_set F n)

/-- Every height-one prime outside `primesDividing F n` avoids `(n : 𝓞 F)`. -/
theorem notMem_asIdeal_of_notMem_primesDividing (F : Type*) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ primesDividing F n) :
    (n : 𝓞 F) ∉ v.asIdeal := by
  rwa [mem_primesDividing_iff] at hv

/-- A finite set `S` of height-one primes avoids `(n : 𝓞 F)` at all places outside `S` if and only
if `primesDividing F n ⊆ S`. -/
theorem forall_notMem_asIdeal_iff_primesDividing_subset (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) ↔
      primesDividing F n ⊆ S := by
  constructor
  · intro hSn v hv
    rw [mem_primesDividing_iff] at hv
    by_contra hvS
    exact hSn v hvS hv
  · intro hsub v hvS hmem
    exact hvS (hsub ((mem_primesDividing_iff F n v).mpr hmem))

/-- Whenever `2 ≤ n`, the minimal ramification locus `primesDividing F n` is nonempty over every
number field `F`. -/
theorem primesDividing_nonempty (F : Type) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (primesDividing F n).Nonempty :=
  nonempty_primes_dividing_of_two_le F hn (notMem_asIdeal_of_notMem_primesDividing F n)

/-- The additive `$n$-th` power cokernel `Additive (Cl_S(𝓞_F) ⧸ Cl_S(𝓞_F)ⁿ)` of the `$S$-class`
group of `F`, forming the left term of the Kummer--Brauer degree-two short exact sequence. -/
abbrev SClassQuotient (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) : Type :=
  Additive (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) ⧸
    (powMonoidHom n :
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).range)

/-- Cardinality of `SClassQuotient F S n` equals the `$n$-torsion` order `#Cl_S(𝓞_F)[n]`. -/
theorem natCard_sClassQuotient (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Nat.card (SClassQuotient F S n) =
      Nat.card (powMonoidHom n :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
  rw [Nat.card_congr Additive.toMul, natCard_sClassGroup_quotient_pow_eq_ker F S n]

/-- Canonical Kummer--Brauer degree-two carrier `SClassQuotient F S n × sBrauerTorsion F S n`
realizing the split algebraic model of the short exact sequence of Neukirch, Schmidt, and Wingberg
(2008), Proposition 8.3.11. -/
abbrev KummerBrauerH2 (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) : Type :=
  SClassQuotient F S n × sBrauerTorsion F S n

/-- Canonical left injection `SClassQuotient F S n →+ KummerBrauerH2 F S n`. -/
@[expose] noncomputable def kummerBrauerInl (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    SClassQuotient F S n →+ KummerBrauerH2 F S n :=
  AddMonoidHom.inl _ _

/-- Evaluating `kummerBrauerInl F S n` sends `c` to `(c, 0)`. -/
@[simp]
theorem kummerBrauerInl_apply (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (c : SClassQuotient F S n) :
    kummerBrauerInl F S n c = (c, 0) :=
  rfl

/-- Canonical right projection `KummerBrauerH2 F S n →+ sBrauerTorsion F S n`. -/
@[expose] noncomputable def kummerBrauerSnd (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    KummerBrauerH2 F S n →+ sBrauerTorsion F S n :=
  AddMonoidHom.snd _ _

/-- Evaluating `kummerBrauerSnd F S n` extracts the `sBrauerTorsion F S n` coordinate. -/
@[simp]
theorem kummerBrauerSnd_apply (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (x : KummerBrauerH2 F S n) :
    kummerBrauerSnd F S n x = x.2 :=
  rfl

/-- `kummerBrauerInl F S n` is injective. -/
theorem kummerBrauerInl_injective (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Function.Injective (kummerBrauerInl F S n) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- `kummerBrauerSnd F S n` is surjective. -/
theorem kummerBrauerSnd_surjective (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Function.Surjective (kummerBrauerSnd F S n) :=
  fun b ↦ ⟨(0, b), rfl⟩

/-- `kummerBrauerInl F S n` and `kummerBrauerSnd F S n` form an exact pair at
`KummerBrauerH2 F S n`. -/
theorem exact_kummerBrauerInl_kummerBrauerSnd (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Function.Exact (kummerBrauerInl F S n) (kummerBrauerSnd F S n) := by
  intro ⟨c, b⟩
  constructor
  · intro hb
    change b = 0 at hb
    exact ⟨c, Prod.ext rfl hb.symm⟩
  · rintro ⟨_, hc'⟩
    exact congrArg Prod.snd hc'.symm

end MinimalLocusAndCarrier

section KummerBrauerGeneral

private lemma natCard_shortExact_eq_mul {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {ι : A →+ B} {π : B →+ C}
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card B = Nat.card A * Nat.card C := by
  have hker : π.ker = ι.range := AddMonoidHom.exact_iff.mp hex
  have hA : Nat.card π.ker = Nat.card A := by
    rw [hker]
    exact (Nat.card_congr (AddMonoidHom.ofInjective hι).toEquiv).symm
  have hC : π.ker.index = Nat.card C := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  rw [← AddSubgroup.card_mul_index π.ker, hA, hC]

private lemma natCard_rootsOfUnity_pos (F : Type*) [Field F]
    (n : ℕ) [NeZero n] : 0 < Nat.card (rootsOfUnity n F) := by
  have hpoly : (Polynomial.X ^ n - 1 : Polynomial F) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (NeZero.pos n) 1
  have hfin_set : {x : F | x ^ n - 1 = 0}.Finite := by
    refine (Polynomial.roots (Polynomial.X ^ n - 1 : Polynomial F)).toFinset.finite_toSet.subset
      fun x hx ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact hx
  have _ : Finite {x : F | x ^ n - 1 = 0} := hfin_set.to_subtype
  let g : rootsOfUnity n F → {x : F | x ^ n - 1 = 0} := fun ζ ↦
    ⟨((ζ : Fˣ) : F), by
      change ((ζ : Fˣ) : F) ^ n - 1 = 0
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n (ζ : Fˣ)).mp ζ.2,
        Units.val_one, sub_self]⟩
  have _ : Finite (rootsOfUnity n F) :=
    Finite.of_injective g fun _ _ hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab))
  exact Nat.card_pos

variable (F : Type) [Field F] [NumberField F]
variable (τ : ∀ v : HeightOneSpectrum (𝓞 F),
  SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **General Kummer--Brauer degree-two cardinality (NSW Proposition 8.3.11)**: for any number
field `F`, nonempty finite set `S` of height-one primes, nonzero `n`, and discrete abelian group
`H2` fitting into a short exact sequence
`0 → SClassQuotient F S n →[ι] H2 →[π] sBrauerTorsion F S n → 0`, one has
`Nat.card H2 = #Cl_S(𝓞_F)[n] * n ^ (S.card - 1) * (Nat.gcd n 2) ^ nrRealPlaces F`. -/
theorem natCard_of_kummerBrauer_exact (n : ℕ) [NeZero n] (hS : S.Nonempty)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card H2 =
      Nat.card (powMonoidHom n :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker *
        n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  rw [natCard_shortExact_eq_mul hι hex hπ, natCard_sClassQuotient F S n,
    natCard_sBrauerTorsion F n hS, mul_assoc]

/-- Finiteness of any abelian group `H2` fitting into the NSW Proposition 8.3.11 Kummer--Brauer
short exact sequence when `S` is nonempty and `n ≠ 0`. -/
theorem finite_of_kummerBrauer_exact (n : ℕ) [NeZero n] (hS : S.Nonempty)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Finite H2 := by
  have _ : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    finite_sClassGroup F S
  have hn_pos : 0 < n := NeZero.pos n
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_of_kummerBrauer_exact F n hS ι π hι hex hπ]
  exact Nat.mul_ne_zero
    (Nat.mul_ne_zero Nat.card_pos.ne' (pow_ne_zero _ hn_pos.ne'))
    (pow_ne_zero _ (Nat.gcd_pos_of_pos_left 2 hn_pos).ne')

/-- Closed-form cardinality of `KummerBrauerH2 F S n` for nonempty `S` and `n ≠ 0`. -/
theorem natCard_kummerBrauerH2 (n : ℕ) [NeZero n] (hS : S.Nonempty) :
    Nat.card (KummerBrauerH2 F S n) =
      Nat.card (powMonoidHom n :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker *
        n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F :=
  natCard_of_kummerBrauer_exact F n hS (kummerBrauerInl F S n) (kummerBrauerSnd F S n)
    (kummerBrauerInl_injective F S n) (exact_kummerBrauerInl_kummerBrauerSnd F S n)
    (kummerBrauerSnd_surjective F S n)

/-- Finiteness of `KummerBrauerH2 F S n` for nonempty `S` and `n ≠ 0`. -/
theorem finite_kummerBrauerH2 (n : ℕ) [NeZero n] (hS : S.Nonempty) :
    Finite (KummerBrauerH2 F S n) :=
  finite_of_kummerBrauer_exact F n hS (kummerBrauerInl F S n) (kummerBrauerSnd F S n)
    (kummerBrauerInl_injective F S n) (exact_kummerBrauerInl_kummerBrauerSnd F S n)
    (kummerBrauerSnd_surjective F S n)

private lemma selmer_kummerBrauer_natCard_eq (n : ℕ) [NeZero n] (hS : S.Nonempty)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card (rootsOfUnity n F) * Nat.card H2 * n ^ Fintype.card (InfinitePlace F) =
      Nat.card (IsDedekindDomain.selmerGroup
          (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) *
        (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  rw [natCard_of_kummerBrauer_exact F n hS ι π hι hex hπ, natCard_selmerGroup_numberField F S n]
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hexp : S.card - 1 + Fintype.card (InfinitePlace F) =
      S.card + Fintype.card (InfinitePlace F) - 1 := by omega
  calc
    Nat.card (rootsOfUnity n F) *
        (Nat.card (powMonoidHom n :
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →* _).ker *
          n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F) *
        n ^ Fintype.card (InfinitePlace F)
      = Nat.card (rootsOfUnity n F) *
          (n ^ (S.card - 1) * n ^ Fintype.card (InfinitePlace F)) *
          Nat.card (powMonoidHom n :
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →* _).ker *
          (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by ring
    _ = Nat.card (rootsOfUnity n F) *
          n ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
          Nat.card (powMonoidHom n :
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →* _).ker *
          (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by rw [← pow_add, hexp]

/-- **Division-free Tate global Euler--Poincaré cardinality identity for `μₙ` (Milne Ch. I
Theorem 5.1 and NSW Theorem 8.7.4)**: for every number field `F`, nonempty finite set `S`
containing all finite places dividing `n ≠ 0`, local embeddings `τ`, and degree-two group `H2` in
the NSW Proposition 8.3.11 short exact sequence,
`#μₙ(F) * #H2 * n ^ |V_∞(F)| = #H¹_{ur ∉ S}(G_F, μₙ) * gcd(n, 2) ^ nrRealPlaces F`. -/
theorem tate_global_euler_natCard_muN (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card (rootsOfUnity n F) * Nat.card H2 * n ^ Fintype.card (InfinitePlace F) =
      Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n) *
        (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  rw [natCard_unramifiedOutsideKummerCohomology τ S n hSn,
    ← natCard_selmerGroup_numberField F S n]
  exact selmer_kummerBrauer_natCard_eq F n hS ι π hι hex hπ

/-- **Degree-weighted `Nat.card` form of Tate's global Euler--Poincaré formula for `μₙ`**:
`#μₙ(F) * #H2 * n ^ [F : ℚ]` equals `#H¹_{ur ∉ S}(G_F, μₙ)` times
`archimedeanFixedProd F (muNArchimedeanAction F n)`. -/
theorem tate_global_euler_natCard_finrank_muN (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card (rootsOfUnity n F) * Nat.card H2 * n ^ Module.finrank ℚ F =
      Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n) *
        archimedeanFixedProd F (muNArchimedeanAction F n) := by
  have hbase := tate_global_euler_natCard_muN F τ n hS hSn ι π hι hex hπ
  have hdeg : Module.finrank ℚ F =
      Fintype.card (InfinitePlace F) + InfinitePlace.nrComplexPlaces F := by
    have hsig := (nrRealPlaces_add_two_mul_nrComplexPlaces_eq F).1
    have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
    omega
  rw [hdeg, pow_add, ← mul_assoc _ (n ^ Fintype.card (InfinitePlace F)), hbase,
    archimedeanFixedProd_muN F n, mul_assoc]

/-- **Tate's Global Euler--Poincaré Characteristic Theorem for `μₙ` (Milne 2006, Ch. I,
Theorem 5.1, and Neukirch, Schmidt, and Wingberg 2008, Theorem 8.7.4)**: for every number field
`F`, nonempty finite set `S` containing all finite places dividing `n ≠ 0`, local embeddings `τ`,
and degree-two group `H2` in the NSW Proposition 8.3.11 Kummer--Brauer short exact sequence,
`eulerCharacteristicRatio (rootsOfUnity n F) (unramifiedOutsideKummerCohomology τ S n) H2` equals
`tateArchimedeanEulerRatio F (muNArchimedeanAction F n)`. -/
theorem tate_global_euler_characteristic_muN (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F n) := by
  have _ : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    finite_sClassGroup F S
  have hH1_pos : 0 < Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
      (S : Set (HeightOneSpectrum (𝓞 F))) n) := by
    rw [natCard_unramifiedOutsideKummerCohomology τ S n hSn]
    exact Nat.mul_pos
      (Nat.mul_pos (natCard_rootsOfUnity_pos F n) (pow_pos (NeZero.pos n) _))
      Nat.card_pos
  have hH1_ne : (Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
      (S : Set (HeightOneSpectrum (𝓞 F))) n) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hH1_pos.ne'
  have hpow_ne : ((n : ℚ) ^ Fintype.card (InfinitePlace F)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [eulerCharacteristicRatio_def, tateArchimedeanEulerRatio_muN F n,
    div_eq_div_iff hH1_ne hpow_ne, mul_comm ((Nat.gcd n 2 : ℚ) ^ InfinitePlace.nrRealPlaces F)]
  exact_mod_cast tate_global_euler_natCard_muN F τ n hS hSn ι π hι hex hπ

/-- Explicit closed-form signature evaluation of Tate's global Euler--Poincaré characteristic for
`μₙ` in terms of `nrRealPlaces F` and `Fintype.card (InfinitePlace F)`, together with the
degree-weighted `archimedeanFixedProd` form. -/
theorem tate_global_euler_characteristic_muN_forms (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      ((Nat.gcd n 2 : ℚ) ^ InfinitePlace.nrRealPlaces F) /
        ((n : ℚ) ^ Fintype.card (InfinitePlace F)) ∧
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      (archimedeanFixedProd F (muNArchimedeanAction F n) : ℚ) /
        ((n : ℚ) ^ Module.finrank ℚ F) := by
  have hmain := tate_global_euler_characteristic_muN F τ n hS hSn ι π hι hex hπ
  refine ⟨?_, ?_⟩
  · rw [hmain, tateArchimedeanEulerRatio_muN F n]
  · rw [hmain, tateArchimedeanEulerRatio_eq_archimedeanFixedProd_div F
      (isArchimedeanAction_muN F n), Nat.card_zmod]

/-- **Unconditional `2 ≤ n` corollary of Tate's global Euler--Poincaré theorem**: when `2 ≤ n` and
`S` contains every finite place dividing `n`, `S.Nonempty` holds automatically and the global
Euler--Poincaré characteristic equals `tateArchimedeanEulerRatio F (muNArchimedeanAction F n)`. -/
theorem tate_global_euler_characteristic_muN_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F n) := by
  let _ : NeZero n := ⟨by omega⟩
  exact tate_global_euler_characteristic_muN F τ n
    (nonempty_primes_dividing_of_two_le F hn hSn) hSn ι π hι hex hπ

/-- Concrete specialization of Tate's global Euler--Poincaré theorem to `KummerBrauerH2 F S n`. -/
theorem eulerCharacteristicRatio_kummerBrauerH2 (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        (KummerBrauerH2 F S n) =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F n) :=
  tate_global_euler_characteristic_muN F τ n hS hSn
    (kummerBrauerInl F S n) (kummerBrauerSnd F S n)
    (kummerBrauerInl_injective F S n) (exact_kummerBrauerInl_kummerBrauerSnd F S n)
    (kummerBrauerSnd_surjective F S n)

/-- Purely arithmetic Selmer--Kummer--Brauer Euler--Poincaré ratio: for any nonempty finite set `S`
of height-one primes and `n ≠ 0`, replacing `unramifiedOutsideKummerCohomology` by
`IsDedekindDomain.selmerGroup` gives `tateArchimedeanEulerRatio F (muNArchimedeanAction F n)`. -/
theorem eulerCharacteristicRatio_selmerGroup_kummerBrauerH2 (n : ℕ) [NeZero n]
    (hS : S.Nonempty) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (IsDedekindDomain.selmerGroup
          (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n))
        (KummerBrauerH2 F S n) =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F n) := by
  have _ : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    finite_sClassGroup F S
  have hsel_pos : 0 < Nat.card (IsDedekindDomain.selmerGroup
      (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) := by
    rw [natCard_selmerGroup_numberField F S n]
    exact Nat.mul_pos
      (Nat.mul_pos (natCard_rootsOfUnity_pos F n) (pow_pos (NeZero.pos n) _))
      Nat.card_pos
  have hsel_ne : (Nat.card (IsDedekindDomain.selmerGroup
      (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hsel_pos.ne'
  have hpow_ne : ((n : ℚ) ^ Fintype.card (InfinitePlace F)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [eulerCharacteristicRatio_def, tateArchimedeanEulerRatio_muN F n,
    div_eq_div_iff hsel_ne hpow_ne, mul_comm ((Nat.gcd n 2 : ℚ) ^ InfinitePlace.nrRealPlaces F)]
  exact_mod_cast selmer_kummerBrauer_natCard_eq F n hS
    (kummerBrauerInl F S n) (kummerBrauerSnd F S n)
    (kummerBrauerInl_injective F S n) (exact_kummerBrauerInl_kummerBrauerSnd F S n)
    (kummerBrauerSnd_surjective F S n)

/-- **Minimal-locus global Euler--Poincaré theorem**: for every number field `F` and integer
`2 ≤ n`, evaluated at the canonical minimal ramification set `primesDividing F n` and
`canonicalLocalEmbeddings F`, the global Euler--Poincaré characteristic of `μₙ` equals
`tateArchimedeanEulerRatio F (muNArchimedeanAction F n)` with zero auxiliary `S` hypotheses. -/
theorem tate_global_euler_characteristic_minimal (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings F)
          ((primesDividing F n : Set (HeightOneSpectrum (𝓞 F)))) n)
        (KummerBrauerH2 F (primesDividing F n) n) =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F n) :=
  eulerCharacteristicRatio_kummerBrauerH2 F (canonicalLocalEmbeddings F) n
    (primesDividing_nonempty F n hn) (notMem_asIdeal_of_notMem_primesDividing F n)

/-- **`$S$-enlargement` and local-embedding invariance**: whenever `2 ≤ n`, `S ⊆ T`, and `S`
contains all finite places of `F` dividing `n`, enlarging `S` to `T` and changing local embeddings
`τ₁` to `τ₂` preserves the global Euler--Poincaré characteristic of `μₙ`. -/
theorem eulerCharacteristicRatio_muN_eq_of_subset
    (τ₁ τ₂ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    {T : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ} (hn : 2 ≤ n)
    (hST : S ⊆ T)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ₁
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        (KummerBrauerH2 F S n) =
      eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ₂
          (T : Set (HeightOneSpectrum (𝓞 F))) n)
        (KummerBrauerH2 F T n) := by
  let _ : NeZero n := ⟨by omega⟩
  have hS : S.Nonempty := nonempty_primes_dividing_of_two_le F hn hSn
  have hTn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → (n : 𝓞 F) ∉ v.asIdeal :=
    fun v hvT ↦ hSn v fun hvS ↦ hvT (hST hvS)
  rw [eulerCharacteristicRatio_kummerBrauerH2 F τ₁ n hS hSn,
    eulerCharacteristicRatio_kummerBrauerH2 F τ₂ n (hS.mono hST) hTn]

/-- **Totally imaginary specialization**: when `InfinitePlace.nrRealPlaces F = 0`, Tate's global
Euler--Poincaré characteristic for `μₙ` equals `((n : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹`. -/
theorem tate_global_euler_characteristic_muN_of_nrRealPlaces_eq_zero
    (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    (hreal : InfinitePlace.nrRealPlaces F = 0)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      ((n : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ := by
  rw [tate_global_euler_characteristic_muN F τ n hS hSn ι π hι hex hπ,
    tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero F (isArchimedeanAction_muN F n) hreal,
    Nat.card_zmod]

/-- **Cyclotomic root-of-unity specialization**: if `F` contains a primitive `k`-th root of unity
with `2 < k`, then `F` is totally imaginary and the global Euler--Poincaré characteristic for `μₙ`
equals `((n : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹`. -/
theorem tate_global_euler_characteristic_muN_of_isPrimitiveRoot
    (n : ℕ) [NeZero n] (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {ζ : F} {k : ℕ} (hk : 2 < k) (hζ : IsPrimitiveRoot ζ k)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      ((n : ℚ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ :=
  tate_global_euler_characteristic_muN_of_nrRealPlaces_eq_zero F τ n hS hSn
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hk hζ) ι π hι hex hπ

/-- **Odd-modulus specialization**: when `Odd n`, real places contribute `gcd(n, 2) = 1` and Tate's
global Euler--Poincaré characteristic for `μₙ` equals `((n : ℚ) ^ Fintype.card (InfinitePlace F))⁻¹`
over every number field `F`. -/
theorem tate_global_euler_characteristic_muN_of_odd
    {n : ℕ} [NeZero n] (hodd : Odd n) (hS : S.Nonempty)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {H2 : Type*} [AddCommGroup H2]
    (ι : SClassQuotient F S n →+ H2) (π : H2 →+ sBrauerTorsion F S n)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    eulerCharacteristicRatio (rootsOfUnity n F)
        (TauCeti.unramifiedOutsideKummerCohomology τ
          (S : Set (HeightOneSpectrum (𝓞 F))) n)
        H2 =
      ((n : ℚ) ^ Fintype.card (InfinitePlace F))⁻¹ := by
  rw [(tate_global_euler_characteristic_muN_forms F τ n hS hSn ι π hι hex hπ).1]
  have hcop : Nat.Coprime 2 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
  rw [hcop.symm.gcd_eq_one, Nat.cast_one, one_pow, one_div]

end KummerBrauerGeneral

/-! ### 3. Prime-Field `𝔽_p`-Rank Comparison Between `H¹` and `H²` (NSW Corollary 8.7.5) -/

section PrimeFieldRankHelpers

/-- Converting a family of `R`-linear archimedean involutions trivial at complex places into
additive equivalences produces a valid `IsArchimedeanAction`. -/
theorem isArchimedeanAction_toAddEquiv (F : Type*) [Field F] {R M : Type*}
    [Semiring R] [AddCommGroup M] [Module R M]
    (σ : InfinitePlace F → (M ≃ₗ[R] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl R M) :
    IsArchimedeanAction F (fun w ↦ (σ w).toAddEquiv) := by
  refine ⟨hinv, fun w hw ↦ ?_⟩
  dsimp only
  rw [hcplx w hw]
  rfl

/-- Negation `x ↦ -x` on `ZMod n` as a `ZMod n`-linear equivalence. -/
@[expose] def negZModLinearEquiv (n : ℕ) : ZMod n ≃ₗ[ZMod n] ZMod n where
  toFun x := -x
  map_add' x y := neg_add x y
  map_smul' r x := (smul_neg r x).symm
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x

/-- Evaluating `negZModLinearEquiv n` negates its argument. -/
@[simp]
theorem negZModLinearEquiv_apply (n : ℕ) (x : ZMod n) :
    negZModLinearEquiv n x = -x :=
  rfl

/-- Canonical `ZMod n`-linear cyclotomic `μₙ`-conjugation action over a field `F`, acting by
`negZModLinearEquiv n` at real places and `LinearEquiv.refl` at complex places. -/
@[expose] noncomputable def muNLinearAction (F : Type*) [Field F] (n : ℕ)
    (w : InfinitePlace F) : ZMod n ≃ₗ[ZMod n] ZMod n :=
  if w.IsReal then negZModLinearEquiv n else LinearEquiv.refl (ZMod n) (ZMod n)

/-- At a real place `w`, `muNLinearAction F n w` equals `negZModLinearEquiv n`. -/
@[simp]
theorem muNLinearAction_of_isReal {F : Type*} [Field F] (n : ℕ) {w : InfinitePlace F}
    (hw : w.IsReal) :
    muNLinearAction F n w = negZModLinearEquiv n := by
  unfold muNLinearAction
  exact ite_eq_left hw

/-- At a complex place `w`, `muNLinearAction F n w` is `LinearEquiv.refl`. -/
@[simp]
theorem muNLinearAction_of_isComplex {F : Type*} [Field F] (n : ℕ) {w : InfinitePlace F}
    (hw : w.IsComplex) :
    muNLinearAction F n w = LinearEquiv.refl (ZMod n) (ZMod n) := by
  unfold muNLinearAction
  exact ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)

/-- Forgetting `ZMod n`-linearity on `muNLinearAction` recovers `muNArchimedeanAction`. -/
@[simp]
theorem toAddEquiv_muNLinearAction (F : Type*) [Field F] (n : ℕ) (w : InfinitePlace F) :
    (muNLinearAction F n w).toAddEquiv = muNArchimedeanAction F n w := by
  rcases InfinitePlace.isReal_or_isComplex w with hreal | hcplx
  · rw [muNLinearAction_of_isReal n hreal, muNArchimedeanAction_of_isReal n hreal]
    ext x
    rfl
  · rw [muNLinearAction_of_isComplex n hcplx, muNArchimedeanAction_of_isComplex n hcplx]
    rfl

/-- `muNLinearAction F n` is involutive at every infinite place of `F`. -/
theorem muNLinearAction_involutive (F : Type*) [Field F] (n : ℕ)
    (w : InfinitePlace F) (x : ZMod n) :
    muNLinearAction F n w (muNLinearAction F n w x) = x := by
  rcases InfinitePlace.isReal_or_isComplex w with hreal | hcplx
  · rw [muNLinearAction_of_isReal n hreal, negZModLinearEquiv_apply,
      negZModLinearEquiv_apply, neg_neg]
  · rw [muNLinearAction_of_isComplex n hcplx]
    rfl

end PrimeFieldRankHelpers

section PrimeFieldRankCorollary

variable (F : Type*) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
variable {M H0 H1 H2 : Type*}
variable [AddCommGroup M] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M]
variable [AddCommGroup H0] [Module (ZMod p) H0] [FiniteDimensional (ZMod p) H0]
variable [AddCommGroup H1] [Module (ZMod p) H1] [FiniteDimensional (ZMod p) H1]
variable [AddCommGroup H2] [Module (ZMod p) H2] [FiniteDimensional (ZMod p) H2]

private lemma sum_sub_finrank_real_places (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M)) :
    (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        (Module.finrank (ZMod p) M -
          Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)))) +
      (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) =
      InfinitePlace.nrRealPlaces F * Module.finrank (ZMod p) M := by
  have hadd :
      ∀ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
        (Module.finrank (ZMod p) M -
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) +
          Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)) =
          Module.finrank (ZMod p) M := fun _ _ ↦
    Nat.sub_add_cancel (Submodule.finrank_le _)
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hadd, Finset.sum_const,
    ← Fintype.card_subtype, smul_eq_mul]

/-- **Prime-field `𝔽_p`-rank formula from cross-multiplied cardinalities (NSW Corollary 8.7.5)**:
for finite-dimensional `ZMod p`-vector spaces `M, H0, H1, H2` and `ZMod p`-linear archimedean
involutions `σ` trivial at complex places, the cross-multiplied Euler--Poincaré identity
`#H0 * #H2 * (#M) ^ [F : ℚ] = #H1 * archimedeanFixedProd F σ` implies
`dim H1 = dim H2 + dim H0 + ∑_{w real} (dim M - dim ker(σ_w - id)) + r₂ * dim M`. -/
theorem finrank_h1_eq_of_natCard_euler
    (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M)
    (hcard : Nat.card H0 * Nat.card H2 * (Nat.card M) ^ Module.finrank ℚ F =
      Nat.card H1 * archimedeanFixedProd F (fun w ↦ (σ w).toAddEquiv)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
          (Module.finrank (ZMod p) M -
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)))) +
        InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M := by
  have hp : p.Prime := Fact.out
  have hσ : IsArchimedeanAction F (fun w ↦ (σ w).toAddEquiv) :=
    isArchimedeanAction_toAddEquiv F σ hinv hcplx
  have hM : Nat.card M = p ^ Module.finrank (ZMod p) M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h0 : Nat.card H0 = p ^ Module.finrank (ZMod p) H0 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h1 : Nat.card H1 = p ^ Module.finrank (ZMod p) H1 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h2 : Nat.card H2 = p ^ Module.finrank (ZMod p) H2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hprod_real :
      ∏ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
        Nat.card (involutionFixed (σ w).toAddEquiv) =
      p ^ (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) := by
    rw [Finset.prod_congr rfl fun w _ ↦ natCard_involutionFixed_toAddEquiv_eq_pow_finrank p (σ w),
      Finset.prod_pow_eq_pow_sum]
  have harch :
      archimedeanFixedProd F (fun w ↦ (σ w).toAddEquiv) =
        p ^ ((∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) +
          InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M) := by
    rw [archimedeanFixedProd_eq_realProd_mul F hσ, hprod_real, hM, ← pow_mul,
      mul_comm (Module.finrank (ZMod p) M), ← pow_add]
  have hpow_eq :
      p ^ (Module.finrank (ZMod p) H0 + Module.finrank (ZMod p) H2 +
          Module.finrank ℚ F * Module.finrank (ZMod p) M) =
        p ^ (Module.finrank (ZMod p) H1 +
          ((∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
              Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) +
            InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M)) := by
    calc
      p ^ (Module.finrank (ZMod p) H0 + Module.finrank (ZMod p) H2 +
          Module.finrank ℚ F * Module.finrank (ZMod p) M)
        = Nat.card H0 * Nat.card H2 * (Nat.card M) ^ Module.finrank ℚ F := by
          rw [h0, h2, hM, pow_add, pow_add, ← pow_mul, mul_comm (Module.finrank ℚ F)]
      _ = Nat.card H1 * archimedeanFixedProd F (fun w ↦ (σ w).toAddEquiv) := hcard
      _ = p ^ (Module.finrank (ZMod p) H1 +
          ((∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
              Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) +
            InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M)) := by
          rw [h1, harch, ← pow_add]
  have hexp_eq := Nat.pow_right_injective hp.one_lt hpow_eq
  have hreal_split := sum_sub_finrank_real_places F p σ
  have hsig : InfinitePlace.nrRealPlaces F * Module.finrank (ZMod p) M +
      2 * (InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M) =
      Module.finrank ℚ F * Module.finrank (ZMod p) M := by
    rw [← (nrRealPlaces_add_two_mul_nrComplexPlaces_eq F).1, add_mul, mul_assoc]
  omega

/-- **Prime-field `𝔽_p`-rank corollary from `eulerCharacteristicRatio` (Neukirch, Schmidt, and
Wingberg 2008, Corollary 8.7.5)**: whenever
`eulerCharacteristicRatio H0 H1 H2 = tateArchimedeanEulerRatio F (fun w ↦ (σ w).toAddEquiv)` for
finite-dimensional `ZMod p`-vector spaces `M, H0, H1, H2`, one has
`dim H1 = dim H2 + dim H0 + ∑_{w real} (dim M - dim ker(σ_w - id)) + r₂ * dim M`. -/
theorem finrank_h1_eq_of_eulerCharacteristicRatio
    (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun w ↦ (σ w).toAddEquiv)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
          (Module.finrank (ZMod p) M -
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id)))) +
        InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M := by
  have _ : Finite M := Module.finite_of_finite (ZMod p)
  have _ : Finite H1 := Module.finite_of_finite (ZMod p)
  have hσ : IsArchimedeanAction F (fun w ↦ (σ w).toAddEquiv) :=
    isArchimedeanAction_toAddEquiv F σ hinv hcplx
  rw [eulerCharacteristicRatio_def,
    tateArchimedeanEulerRatio_eq_archimedeanFixedProd_div F hσ] at heuler
  have hH1_ne : (Nat.card H1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hM_ne : ((Nat.card M : ℚ) ^ Module.finrank ℚ F) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [div_eq_div_iff hH1_ne hM_ne, mul_comm (archimedeanFixedProd F _ : ℚ)] at heuler
  have hcard : Nat.card H0 * Nat.card H2 * (Nat.card M) ^ Module.finrank ℚ F =
      Nat.card H1 * archimedeanFixedProd F (fun w ↦ (σ w).toAddEquiv) := by
    exact_mod_cast heuler
  exact finrank_h1_eq_of_natCard_euler F p σ hinv hcplx hcard

/-- Companion global-defect form of NSW Corollary 8.7.5 via `finrank_archimedean_defect_eq`:
`dim H1 = dim H2 + dim H0 + ([F : ℚ] * dim M - ∑_w dim ker(σ_w - id))`. -/
theorem finrank_h1_eq_h2_add_h0_add_defect
    (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun w ↦ (σ w).toAddEquiv)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        (Module.finrank ℚ F * Module.finrank (ZMod p) M -
          ∑ w : InfinitePlace F,
            Module.finrank (ZMod p) (LinearMap.ker ((σ w).toLinearMap - LinearMap.id))) := by
  rw [finrank_archimedean_defect_eq F p σ hcplx,
    finrank_h1_eq_of_eulerCharacteristicRatio F p σ hinv hcplx heuler]
  omega

/-- **Universal `𝔽_p`-rank lower and upper bounds**: under the hypotheses of NSW Corollary 8.7.5,
`r₂ * dim M + dim H0 ≤ dim H1` and `dim H1 ≤ dim H2 + dim H0 + |V_∞(F)| * dim M`. -/
theorem finrank_h1_bounds_of_eulerCharacteristicRatio
    (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun w ↦ (σ w).toAddEquiv)) :
    InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M +
        Module.finrank (ZMod p) H0 ≤
      Module.finrank (ZMod p) H1 ∧
    Module.finrank (ZMod p) H1 ≤
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        Fintype.card (InfinitePlace F) * Module.finrank (ZMod p) M := by
  have hmain := finrank_h1_eq_of_eulerCharacteristicRatio F p σ hinv hcplx heuler
  have hreal_split := sum_sub_finrank_real_places F p σ
  have hcard_mul : Fintype.card (InfinitePlace F) * Module.finrank (ZMod p) M =
      InfinitePlace.nrRealPlaces F * Module.finrank (ZMod p) M +
        InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F, add_mul]
  refine ⟨by omega, by omega⟩

/-- **Totally imaginary `𝔽_p`-rank formula**: when `InfinitePlace.nrRealPlaces F = 0`,
`dim H1 = dim H2 + dim H0 + nrComplexPlaces F * dim M`. -/
theorem finrank_h1_eq_of_nrRealPlaces_eq_zero
    (σ : InfinitePlace F → (M ≃ₗ[ZMod p] M))
    (hinv : ∀ w : InfinitePlace F, ∀ m : M, σ w (σ w m) = m)
    (hcplx : ∀ w : InfinitePlace F, w.IsComplex → σ w = LinearEquiv.refl (ZMod p) M)
    (hreal : InfinitePlace.nrRealPlaces F = 0)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun w ↦ (σ w).toAddEquiv)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        InfinitePlace.nrComplexPlaces F * Module.finrank (ZMod p) M := by
  rw [finrank_h1_eq_of_eulerCharacteristicRatio F p σ hinv hcplx heuler]
  have hemp : Finset.univ.filter (InfinitePlace.IsReal (K := F)) = ∅ := by
    rw [← Finset.card_eq_zero, ← Fintype.card_subtype]
    exact hreal
  rw [hemp, Finset.sum_empty, add_zero]

/-- **Totally real trivial-action `𝔽_p`-rank balance**: when `InfinitePlace.nrComplexPlaces F = 0`
and `σ` acts as `LinearEquiv.refl (ZMod p) V` at every infinite place,
`dim H1 = dim H2 + dim H0`. -/
theorem finrank_h1_eq_h2_add_h0_of_totallyReal_refl
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hcplx_zero : InfinitePlace.nrComplexPlaces F = 0)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun _ ↦ AddEquiv.refl V)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 := by
  have hmain := finrank_h1_eq_of_eulerCharacteristicRatio F p
    (fun _ ↦ LinearEquiv.refl (ZMod p) V) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) heuler
  have hsum0 :
      (∑ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
        (Module.finrank (ZMod p) V -
          Module.finrank (ZMod p)
            (LinearMap.ker ((LinearEquiv.refl (ZMod p) V).toLinearMap - LinearMap.id)))) = 0 := by
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    have hzero : (LinearEquiv.refl (ZMod p) V).toLinearMap - LinearMap.id = 0 :=
      sub_self LinearMap.id
    rw [hzero, LinearMap.ker_zero, finrank_top, Nat.sub_self]
  rw [hsum0, hcplx_zero, zero_mul, add_zero, add_zero] at hmain
  exact hmain

/-- **Odd-prime cyclotomic `𝔽_p`-rank formula (`p ≠ 2`)**: for an odd prime `p`, `-1 ≠ +1` in
`ZMod p`, so `ker(σ_w - id) = 0` at every real place and any `ZMod p`-cohomology triple with
`eulerCharacteristicRatio H0 H1 H2 = tateArchimedeanEulerRatio F (muNArchimedeanAction F p)`
satisfies `dim H1 = dim H2 + dim H0 + Fintype.card (InfinitePlace F)`. -/
theorem finrank_h1_muN_of_odd_prime (hp2 : p ≠ 2)
    (heuler : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (muNArchimedeanAction F p)) :
    Module.finrank (ZMod p) H1 =
      Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0 +
        Fintype.card (InfinitePlace F) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have heuler' : eulerCharacteristicRatio H0 H1 H2 =
      tateArchimedeanEulerRatio F (fun w ↦ (muNLinearAction F p w).toAddEquiv) := by
    simpa only [toAddEquiv_muNLinearAction] using heuler
  have hmain := finrank_h1_eq_of_eulerCharacteristicRatio F p (muNLinearAction F p)
    (muNLinearAction_involutive F p) (fun _ hw ↦ muNLinearAction_of_isComplex p hw) heuler'
  have hdimM : Module.finrank (ZMod p) (ZMod p) = 1 := Module.finrank_self (ZMod p)
  have hker_zero :
      ∀ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
        Module.finrank (ZMod p)
          (LinearMap.ker ((muNLinearAction F p w).toLinearMap - LinearMap.id)) = 0 := by
    intro w hw
    have hcard := natCard_involutionFixed_toAddEquiv_eq_pow_finrank p (muNLinearAction F p w)
    rw [toAddEquiv_muNLinearAction,
      muNArchimedeanAction_of_isReal p (Finset.mem_filter.mp hw).2,
      natCard_involutionFixed_neg_zmod p] at hcard
    have hcop : Nat.Coprime 2 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦
        Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
    rw [hcop.symm.gcd_eq_one] at hcard
    have hpow0 : p ^ 0 =
        p ^ Module.finrank (ZMod p)
          (LinearMap.ker ((muNLinearAction F p w).toLinearMap - LinearMap.id)) := by
      simpa only [pow_zero] using hcard
    exact (Nat.pow_right_injective hp.one_lt hpow0).symm
  have hsum :
      (∑ w ∈ Finset.univ.filter InfinitePlace.IsReal,
        (Module.finrank (ZMod p) (ZMod p) -
          Module.finrank (ZMod p)
            (LinearMap.ker ((muNLinearAction F p w).toLinearMap - LinearMap.id)))) =
        InfinitePlace.nrRealPlaces F := by
    have hterm :
        ∀ w ∈ Finset.univ.filter (InfinitePlace.IsReal (K := F)),
          Module.finrank (ZMod p) (ZMod p) -
            Module.finrank (ZMod p)
              (LinearMap.ker ((muNLinearAction F p w).toLinearMap - LinearMap.id)) = 1 := by
      intro w hw
      rw [hdimM, hker_zero w hw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Fintype.card_subtype, smul_eq_mul, mul_one]
  rw [hsum, hdimM, mul_one, add_assoc (Module.finrank (ZMod p) H2 + Module.finrank (ZMod p) H0),
    ← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F] at hmain
  exact hmain

end PrimeFieldRankCorollary

/-! ### 4. Concrete Evaluations Over `ℚ` and `ℚ(i)` and Indispensability Sharpness -/

section ConcreteWitnessesAndSharpness

/-- A height-one prime `v` of `𝓞 ℚ` contains `(3 : 𝓞 ℚ)` if and only if `v = ratPrimeThree`. -/
theorem three_mem_asIdeal_iff_eq_ratPrimeThree (v : HeightOneSpectrum (𝓞 ℚ)) :
    (3 : 𝓞 ℚ) ∈ v.asIdeal ↔ v = ratPrimeThree := by
  rw [show (3 : 𝓞 ℚ) = ((3 : ℕ) : 𝓞 ℚ) from rfl,
    Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
    Rat.HeightOneSpectrum.absNorm_asIdeal]
  have hp : (Rat.HeightOneSpectrum.natGenerator v).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).2
  rw [Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    change Rat.HeightOneSpectrum.natGenerator v =
      Rat.HeightOneSpectrum.natGenerator ratPrimeThree
    rw [natGenerator_ratPrimeThree]
    exact h.symm
  · subst h
    exact natGenerator_ratPrimeThree.symm

/-- Over `ℚ`, the minimal ramification locus `primesDividing ℚ 2` is `{ratPrimeTwo}` and
`primesDividing ℚ 3` is `{ratPrimeThree}`. -/
theorem primesDividing_rat_two_and_three :
    primesDividing ℚ 2 = {ratPrimeTwo} ∧ primesDividing ℚ 3 = {ratPrimeThree} := by
  refine ⟨?_, ?_⟩
  · ext v
    rw [mem_primesDividing_iff, Nat.cast_ofNat, Finset.mem_singleton,
      two_mem_asIdeal_iff_eq_ratPrimeTwo]
  · ext v
    rw [mem_primesDividing_iff, Nat.cast_ofNat, Finset.mem_singleton,
      three_mem_asIdeal_iff_eq_ratPrimeThree]

/-- Exact degree-two Kummer--Brauer cardinalities over `ℚ` at `{ratPrimeTwo}` (`= 2`) and at
`{ratPrimeTwo, ratPrimeThree}` (`= 4`) for `n = 2`. -/
theorem natCard_kummerBrauerH2_rat_two :
    Nat.card (KummerBrauerH2 ℚ {ratPrimeTwo} 2) = 2 ∧
      Nat.card (KummerBrauerH2 ℚ {ratPrimeTwo, ratPrimeThree} 2) = 4 := by
  let S1 : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeTwo}
  let S2 : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeTwo, ratPrimeThree}
  have _ : Subsingleton (ClassGroup ((S1 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) :=
    subsingleton_sClassGroup_rat S1
  have _ : Subsingleton (ClassGroup ((S2 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) :=
    subsingleton_sClassGroup_rat S2
  have hker1 : Nat.card (powMonoidHom 2 :
      ClassGroup ((S1 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →* _).ker = 1 := Nat.card_unique
  have hker2 : Nat.card (powMonoidHom 2 :
      ClassGroup ((S2 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →* _).ker = 1 := Nat.card_unique
  have hgcd : Nat.gcd 2 2 = 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [natCard_kummerBrauerH2 ℚ 2 (Finset.singleton_nonempty ratPrimeTwo), hker1,
      Finset.card_singleton, nrRealPlaces_rat, hgcd]
    norm_num
  · rw [natCard_kummerBrauerH2 ℚ 2 (Finset.insert_nonempty ratPrimeTwo {ratPrimeThree}),
      hker2, Finset.card_pair ratPrimeTwo_ne_ratPrimeThree, nrRealPlaces_rat, hgcd]
    norm_num

/-- **Concrete evaluation on `ℚ` for `n = 2` under prime enlargement**: passing from
`{ratPrimeTwo}` to `{ratPrimeTwo, ratPrimeThree}` strictly doubles `#H¹` (`4 < 8`) and `#H²`
(`2 < 4`), while both global Euler--Poincaré ratios equal `1`. -/
theorem eulerCharacteristicRatio_rat_two_prime_enlargement :
    let S1 : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeTwo}
    let S2 : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeTwo, ratPrimeThree}
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
        (S1 : Set (HeightOneSpectrum (𝓞 ℚ))) 2) <
      Nat.card (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
        (S2 : Set (HeightOneSpectrum (𝓞 ℚ))) 2) ∧
    Nat.card (KummerBrauerH2 ℚ S1 2) < Nat.card (KummerBrauerH2 ℚ S2 2) ∧
    eulerCharacteristicRatio (rootsOfUnity 2 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (S1 : Set (HeightOneSpectrum (𝓞 ℚ))) 2)
        (KummerBrauerH2 ℚ S1 2) = 1 ∧
    eulerCharacteristicRatio (rootsOfUnity 2 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (S2 : Set (HeightOneSpectrum (𝓞 ℚ))) 2)
        (KummerBrauerH2 ℚ S2 2) = 1 := by
  dsimp only
  have hc1 : (({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))) = {ratPrimeTwo} := Finset.coe_singleton ratPrimeTwo
  have hc2 : (({ratPrimeTwo, ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))) = {ratPrimeTwo, ratPrimeThree} := by simp
  obtain ⟨h2_left, h2_right⟩ := natCard_kummerBrauerH2_rat_two
  have hgcd : Nat.gcd 2 2 = 2 := by decide
  have hrat_ratio : tateArchimedeanEulerRatio ℚ (muNArchimedeanAction ℚ 2) = 1 := by
    rw [tateArchimedeanEulerRatio_muN ℚ 2, nrRealPlaces_rat, fintypeCard_infinitePlace_rat, hgcd]
    norm_num
  have he1 :
      eulerCharacteristicRatio (rootsOfUnity 2 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))) 2)
        (KummerBrauerH2 ℚ {ratPrimeTwo} 2) = 1 := by
    rw [eulerCharacteristicRatio_kummerBrauerH2 ℚ (canonicalLocalEmbeddings ℚ) 2
      (Finset.singleton_nonempty ratPrimeTwo)
      two_notMem_asIdeal_of_notMem_singleton_ratPrimeTwo, hrat_ratio]
  have he2 :
      eulerCharacteristicRatio (rootsOfUnity 2 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (({ratPrimeTwo, ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))) 2)
        (KummerBrauerH2 ℚ {ratPrimeTwo, ratPrimeThree} 2) = 1 := by
    rw [← eulerCharacteristicRatio_muN_eq_of_subset ℚ (canonicalLocalEmbeddings ℚ)
      (canonicalLocalEmbeddings ℚ) (by decide : 2 ≤ 2)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ratPrimeTwo {ratPrimeThree}))
      two_notMem_asIdeal_of_notMem_singleton_ratPrimeTwo, he1]
  refine ⟨?_, ?_, he1, he2⟩
  · rw [hc1, hc2, natCard_unramifiedOutsideKummerCohomology_rat_primeTwo_two,
      natCard_unramifiedOutsideKummerCohomology_rat_pair_two]
    norm_num
  · rw [h2_left, h2_right]
    norm_num

/-- Signature invariants of the Gaussian field `CyclotomicField 4 ℚ` (`ℚ(i)`):
`nrRealPlaces = 0`, `nrComplexPlaces = 1`, and `Fintype.card (InfinitePlace _) = 1`. -/
theorem signature_cyclotomicFour_rat :
    InfinitePlace.nrRealPlaces (CyclotomicField 4 ℚ) = 0 ∧
      InfinitePlace.nrComplexPlaces (CyclotomicField 4 ℚ) = 1 ∧
      Fintype.card (InfinitePlace (CyclotomicField 4 ℚ)) = 1 := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hzeta : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) 4 :=
    IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hreal : InfinitePlace.nrRealPlaces (CyclotomicField 4 ℚ) = 0 :=
    InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide : 2 < 4) hzeta
  have hfinrank : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hsig := (nrRealPlaces_add_two_mul_nrComplexPlaces_eq (CyclotomicField 4 ℚ)).1
  have hcplx : InfinitePlace.nrComplexPlaces (CyclotomicField 4 ℚ) = 1 := by omega
  have hcard : Fintype.card (InfinitePlace (CyclotomicField 4 ℚ)) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, hcplx]
  exact ⟨hreal, hcplx, hcard⟩

/-- **Totally imaginary evaluation on the Gaussian field `ℚ(i) = CyclotomicField 4 ℚ`**: for every
`2 ≤ n`, the global Euler--Poincaré characteristic of `μₙ` at its minimal ramification locus
equals `(n : ℚ)⁻¹` (in particular `1 / 2` for `n = 2`, contrasting with `1` over `ℚ`). -/
theorem eulerCharacteristicRatio_cyclotomicFour_rat (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    eulerCharacteristicRatio (rootsOfUnity n (CyclotomicField 4 ℚ))
        (TauCeti.unramifiedOutsideKummerCohomology
          (canonicalLocalEmbeddings (CyclotomicField 4 ℚ))
          ((primesDividing (CyclotomicField 4 ℚ) n :
            Set (HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ))))) n)
        (KummerBrauerH2 (CyclotomicField 4 ℚ)
          (primesDividing (CyclotomicField 4 ℚ) n) n) =
      (n : ℚ)⁻¹ := by
  obtain ⟨hreal, hcplx, _⟩ := signature_cyclotomicFour_rat
  rw [tate_global_euler_characteristic_minimal (CyclotomicField 4 ℚ) n hn,
    tateArchimedeanEulerRatio_of_nrRealPlaces_eq_zero (CyclotomicField 4 ℚ)
      (isArchimedeanAction_muN (CyclotomicField 4 ℚ) n) hreal,
    Nat.card_zmod, hcplx, pow_one]

/-- The group `rootsOfUnity 3 ℚ` of cube roots of unity in `ℚ` is trivial of cardinality `1`. -/
theorem natCard_rootsOfUnity_three_rat : Nat.card (rootsOfUnity 3 ℚ) = 1 := by
  have hsub : Subsingleton (rootsOfUnity 3 ℚ) := by
    refine ⟨fun ζ₁ ζ₂ ↦ ?_⟩
    have hpow : ∀ ζ : rootsOfUnity 3 ℚ, ((ζ : ℚˣ) : ℚ) = 1 := fun ζ ↦
      (Odd.strictMono_pow (by decide : Odd 3)).injective (by
        rw [one_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 3 (ζ : ℚˣ)).mp ζ.2,
          Units.val_one])
    exact Subtype.ext (Units.ext ((hpow ζ₁).trans (hpow ζ₂).symm))
  exact Nat.card_of_subsingleton 1

/-- **Sharpness counterexample 1 (indispensability of real-place conjugation)**: over `ℚ` at
`n = 3` and `S = {ratPrimeThree}`, the genuine global Euler--Poincaré characteristic of `μ₃`
evaluates to `1 / 3` (`#H⁰ = 1, #H¹ = 3, #H² = 1`), which differs from the trivial-action
archimedean ratio `1`. -/
theorem eulerCharacteristicRatio_rat_three_ne_refl :
    let S3 : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeThree}
    eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (S3 : Set (HeightOneSpectrum (𝓞 ℚ))) 3)
        (KummerBrauerH2 ℚ S3 3) = 1 / 3 ∧
    eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (S3 : Set (HeightOneSpectrum (𝓞 ℚ))) 3)
        (KummerBrauerH2 ℚ S3 3) ≠
      tateArchimedeanEulerRatio ℚ (fun _ ↦ AddEquiv.refl (ZMod 3)) := by
  dsimp only
  have hSn : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v ∉ ({ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) → (3 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro v hv
    rw [three_mem_asIdeal_iff_eq_ratPrimeThree]
    exact Finset.notMem_singleton.mp hv
  have hval :
      eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
          (({ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))) 3)
        (KummerBrauerH2 ℚ {ratPrimeThree} 3) = 1 / 3 := by
    rw [eulerCharacteristicRatio_kummerBrauerH2 ℚ (canonicalLocalEmbeddings ℚ) 3
      (Finset.singleton_nonempty ratPrimeThree) hSn, tateArchimedeanEulerRatio_rat_muN_three]
  refine ⟨hval, ?_⟩
  rw [hval, tateArchimedeanEulerRatio_rat_refl_zmod3]
  norm_num

/-- **Sharpness counterexample 2 (dropping `S.Nonempty` and `S_ℚ(3) ⊆ S`)**: over `ℚ` with
`n = 3` and `S = ∅` (which drops both `S.Nonempty` and `S_ℚ(3) ⊆ S`, omitting `ratPrimeThree`
where `(3 : 𝓞 ℚ) ∈ ratPrimeThree.asIdeal`), `#μ₃(ℚ) = 1`, `#ℚ(∅, 3) = 1`, and
`#KummerBrauerH2 ℚ ∅ 3 = 1`, so the naive Selmer--Kummer--Brauer ratio equals
`1 ≠ 1 / 3 = tateArchimedeanEulerRatio ℚ (muNArchimedeanAction ℚ 3)`. Algebraically,
`eulerCharacteristicRatio_selmerGroup_kummerBrauerH2` requires only `S.Nonempty`, whereas
`S_F(n) ⊆ S` is what identifies the Selmer group with `H^1_{ur ∉ S}(G_F, μ_n)`. -/
theorem eulerCharacteristicRatio_selmer_rat_empty_three_ne :
    let S0 : Finset (HeightOneSpectrum (𝓞 ℚ)) := ∅
    (3 : 𝓞 ℚ) ∈ ratPrimeThree.asIdeal ∧
    eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (IsDedekindDomain.selmerGroup
          (R := 𝓞 ℚ) (K := ℚ) (S := (S0 : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 3))
        (KummerBrauerH2 ℚ S0 3) = 1 ∧
    eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (IsDedekindDomain.selmerGroup
          (R := 𝓞 ℚ) (K := ℚ) (S := (S0 : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 3))
        (KummerBrauerH2 ℚ S0 3) ≠
      tateArchimedeanEulerRatio ℚ (muNArchimedeanAction ℚ 3) := by
  dsimp only
  let S0 : Finset (HeightOneSpectrum (𝓞 ℚ)) := ∅
  have hmem3 : (3 : 𝓞 ℚ) ∈ ratPrimeThree.asIdeal :=
    (three_mem_asIdeal_iff_eq_ratPrimeThree ratPrimeThree).mpr rfl
  have _ : Subsingleton (ClassGroup ((S0 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) :=
    subsingleton_sClassGroup_rat S0
  have hker : Nat.card (powMonoidHom 3 :
      ClassGroup ((S0 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →* _).ker = 1 := Nat.card_unique
  have hquot : Nat.card (SClassQuotient ℚ S0 3) = 1 := by
    rw [natCard_sClassQuotient ℚ S0 3, hker]
  have hsel : Nat.card (IsDedekindDomain.selmerGroup
      (R := 𝓞 ℚ) (K := ℚ) (S := (S0 : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 3)) = 1 := by
    rw [natCard_selmerGroup_numberField ℚ S0 3, natCard_rootsOfUnity_three_rat,
      Finset.card_empty, fintypeCard_infinitePlace_rat, hker]
    norm_num
  have _ : Subsingleton (sBrauerTorsion ℚ S0 3) := by
    let Cod := (∀ v : S0, AddSubgroup.torsionBy (Br (v.1.adicCompletion ℚ)) (3 : ℕ)) ×
      (∀ w : InfinitePlace ℚ, AddSubgroup.torsionBy (Br w.Completion) (3 : ℕ))
    have hcod_card : Nat.card Cod = 1 := by
      have hgcd : Nat.gcd 3 2 = 1 := by decide
      rw [Nat.card_prod, natCard_pi_infiniteBrTorsion ℚ 3, hgcd, one_pow, mul_one,
        Nat.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
    have hcod_ne : Nat.card Cod ≠ 0 := by
      rw [hcod_card]
      exact one_ne_zero
    have _ : Finite Cod := Nat.finite_of_card_ne_zero hcod_ne
    have _ : Subsingleton Cod := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcod_card)
    exact Function.Injective.subsingleton (sBrauerLoc_injective ℚ S0 3)
  have hH2_card : Nat.card (KummerBrauerH2 ℚ S0 3) = 1 := by
    rw [Nat.card_prod, hquot, Nat.card_of_subsingleton (0 : sBrauerTorsion ℚ S0 3), mul_one]
  have hratio_one :
      eulerCharacteristicRatio (rootsOfUnity 3 ℚ)
        (IsDedekindDomain.selmerGroup
          (R := 𝓞 ℚ) (K := ℚ) (S := (S0 : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 3))
        (KummerBrauerH2 ℚ S0 3) = 1 := by
    rw [eulerCharacteristicRatio_def, natCard_rootsOfUnity_three_rat, hsel, hH2_card]
    norm_num
  refine ⟨hmem3, hratio_one, ?_⟩
  rw [hratio_one, tateArchimedeanEulerRatio_rat_muN_three]
  norm_num

end ConcreteWitnessesAndSharpness

end PaperLib.GaloisCohomology.GlobalEuler
