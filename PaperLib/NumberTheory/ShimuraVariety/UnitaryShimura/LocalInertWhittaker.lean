/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Inert Unramified Prime Frobenius Cosets and Local Kudla–Rapoport Whittaker Densities

Develops the classical Galois-coset and local Siegel–Weil / Whittaker derivative density theory at
inert unramified primes (`p ∤ D`, `quadChar D hD (p : ZMod D) = -1`) for abelian CM extensions
`E / ℚ` containing an imaginary quadratic field `K` of odd negative fundamental discriminant `-D`
(Stephen S. Kudla and Michael Rapoport, *Special cycles on unitary Shimura varieties I. Unramified
local theory*, *Invent. Math.* **184** (2011), no. 3, 629–682, Theorem 1.1, and J. H. Bruinier,
B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Astérisque* **421**, 2020, Section 4.4 and
Theorem 7.2.1):

1. **Abelian Inertia Sets and Full Prime-Power Frobenius–Inertia Cosets**:
   defines the finite Galois carriers `primeInertiaSet E p` and `frobCosetSet E p i`, proving
   cardinality equality `(primeInertiaSet E p).card = primeInertiaOrder E p`, prime-ideal
   independence of inertia and arithmetic Frobenius in abelian Galois extensions `E / ℚ`, the
   single-coset characterization `σ ∈ frobCosetSet E p i ↔ σ * (frob ^ i)⁻¹ ∈ primeInertiaSet E p`,
   exact coset cardinality `(frobCosetSet E p i).card = primeInertiaOrder E p`, membership
   factorization `σ ∈ frobOffCmSet ιK p i ↔ σ ∈ frobCosetSet E p i ∧ σ ∉ cmSet ιK`, and the
   universal sandwich `0 ≤ krLocalWhittakerWeight ιK p i ≤ 2 * log p`.
2. **Unramified Quadratic Inertia Inclusion and Kronecker–Frobenius Parity**:
   proves that every inertia element above `p ∤ D` fixes `ιK(K)` (`primeInertiaSet E p ⊆ cmSet ιK`)
   across both odd primes and `p = 2`, connects `quadChar D hD (p : ZMod D) = ±1` to the Legendre
   symbol `legendreSym p (-D)` (for `p ≠ 2`) and `D % 8` (for `p = 2`), and establishes the parity
   dichotomy at inert primes: for `Even i`, `frobOffCmSet ιK p i = ∅` and
   `krLocalWhittakerWeight ιK p i = 0`, whereas for `Odd i`, `frobOffCmSet` equals `frobCosetSet`
   of cardinality `primeInertiaOrder E p` and `krLocalWhittakerWeight ιK p i = 2 * log p`.
3. **Inert Kudla–Rapoport Local Whittaker Theorem (`krLocalWhittakerWeight_eq_of_inert`) and Partial
  Sums**:
   proves `krLocalWhittakerWeight_eq_of_inert` matching the exact kernel type of `main_theorem`
   under standard Lean axioms, together with the closed-form
   Chebyshev exponent sum `∑_{1 ≤ i ≤ M} krLocalWhittakerWeight = ⌊(M + 1) / 2⌋ * (2 * log p)`.
4. **Closed Ground Producers and Hypothesis-Sharpness Counterexamples**:
   constructs ground embeddings `quadNeg3ToCyc12` and `quadNeg3ToCyc3` together with finite coset
   producers on `CyclotomicField 12 ℚ` at the odd inert prime `p = 5` and the dyadic inert prime
   `p = 2` (ramified in `ℚ(ζ₁₂)`), and establishes three sharpness counterexamples: even-exponent
   vanishing (`p = 5, i = 2`), split-prime vanishing at odd exponent (`p = 7, i = 1`), and
   ramified-prime half-inertia behavior (`p = 3 ∣ 3` on `CyclotomicField 3 ℚ`).

## Main declarations

* `LocalInertWhittaker.primeInertiaSet`,
  `LocalInertWhittaker.frobCosetSet`,
  `LocalInertWhittaker.card_frobCosetSet_eq_primeInertiaOrder`,
  `LocalInertWhittaker.krLocalWhittakerWeight_bounds`.
* `LocalInertWhittaker.primeInertiaSet_subset_cmSet_of_not_dvd`,
  `LocalInertWhittaker.arithFrob_notMem_cmInflatedSubgroup_of_inert`,
  `LocalInertWhittaker.frobOffCmSet_eq_empty_of_inert_even`,
  `LocalInertWhittaker.card_frobOffCmSet_eq_of_inert_odd`.
* `LocalInertWhittaker.krQuadDensity_of_inert`,
  `LocalInertWhittaker.krLocalWhittakerWeight_eq_of_inert`,
  `LocalInertWhittaker.sum_Icc_krLocalWhittakerWeight_of_inert`.
* `LocalInertWhittaker.quadNeg3OfPrimCubeRoot`,
  `LocalInertWhittaker.quadNeg3ToCyc12`,
  `LocalInertWhittaker.quadNeg3ToCyc3`,
  `LocalInertWhittaker.cyc12InertiaFive`,
  `LocalInertWhittaker.cyc12FrobCosetFiveOne`,
  `LocalInertWhittaker.cyc12_inert_five_and_two_witness`,
  `LocalInertWhittaker.cyc12_even_exponent_sharpness`,
  `LocalInertWhittaker.cyc12_split_seven_sharpness`,
  `LocalInertWhittaker.cyc3_ramified_three_sharpness`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open LocalSplitWhittaker (frobOffCmSet)
open LocalSplitWhittaker (krLocalWhittakerWeight)
open LocalSplitWhittaker (frobeniusValuationSum)
open LocalSplitWhittaker (frobeniusValuationSum_def)
open LocalSplitWhittaker (jetAvg jetAvg_def)
open scoped BigOperators IsMulCommutative NumberField Pointwise Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker

/-! ### 1. Abelian Inertia Sets and Full Prime-Power Frobenius–Inertia Cosets -/

section AbelianFrobeniusCosets

/-- Finite set of Galois automorphisms `u : E ≃ₐ[ℚ] E` belonging to the inertia subgroup at some
prime ideal `P` of `𝓞 E` lying above `p`. -/
@[expose] noncomputable def primeInertiaSet.{u} (E : Type u) [Field E] [NumberField E] (p : ℕ) :
    Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E)
    (fun u ↦ ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)))
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `primeInertiaSet`. -/
theorem primeInertiaSet_def.{u} (E : Type u) [Field E] [NumberField E] (p : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    primeInertiaSet E p =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun u ↦ ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
          RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)))
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership characterization for `primeInertiaSet E p`. -/
theorem mem_primeInertiaSet.{u} {E : Type u} [Field E] [NumberField E] {p : ℕ}
    (u : E ≃ₐ[ℚ] E) :
    u ∈ primeInertiaSet E p ↔
      ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
        RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [primeInertiaSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT u, h⟩⟩

attribute [local simp] mem_primeInertiaSet
/-- The cardinality of `primeInertiaSet E p` equals `primeInertiaOrder E p`. -/
theorem card_primeInertiaSet_eq_primeInertiaOrder.{u} (E : Type u) [Field E] [NumberField E]
    (p : ℕ) :
    (primeInertiaSet E p).card = primeInertiaOrder E p := by
  rw [primeInertiaOrder_def]
  let e : {x // x ∈ primeInertiaSet E p} ≃
      {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
        RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} :=
    { toFun := fun x ↦ ⟨x.1, (mem_primeInertiaSet x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_primeInertiaSet x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem exists_prime_above_natPrime.{u} (E : Type u) [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal := by
  have hp_not_unit : ¬ IsUnit (p : 𝓞 E) := by
    rintro ⟨v, hv⟩
    have hmul_inv : ((v⁻¹ : (𝓞 E)ˣ) : E) * (p : E) = 1 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) v.inv_mul
      change ((v⁻¹ : (𝓞 E)ˣ) : E) * ((v : (𝓞 E)ˣ) : E) = 1 at h1
      rwa [hv] at h1
    have hpE_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hinv_eq : algebraMap ℚ E (1 / (p : ℚ)) = (((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [map_div₀, map_one, map_natCast, div_eq_iff hpE_ne]
      exact hmul_inv.symm
    have hintE : IsIntegral ℤ (algebraMap ℚ E (1 / (p : ℚ))) :=
      hinv_eq ▸ ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
    have hintQ : IsIntegral ℤ (1 / (p : ℚ)) := isIntegral_algebraMap_iff.mp hintE
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hpm : (p : ℤ) * m = 1 := Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_one, ← eq_intCast (algebraMap ℤ ℚ) m, hm]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨m, hpm.symm⟩)
  obtain ⟨M, hM_max, hpM⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 E)})
    (Ideal.span_singleton_ne_top hp_not_unit)
  have hp_mem : (p : 𝓞 E) ∈ M := hpM (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : M ≠ ⊥ := fun hbot ↦
    Nat.cast_ne_zero.mpr hp.ne_zero
      (congrArg (algebraMap (𝓞 E) E) (show (p : 𝓞 E) = 0 from Ideal.mem_bot.mp (hbot ▸ hp_mem)))
  exact ⟨⟨M, hM_max.isPrime, hne_bot⟩, hp_mem⟩

private theorem under_eq_span_of_natPrime_mem.{u} {E : Type u} [Field E]
    {p : ℕ} (hp : p.Prime) {P : HeightOneSpectrum (𝓞 E)} (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    P.asIdeal.under ℤ = Ideal.span {(p : ℤ)} ∧ P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hp_le : p_int ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, eq_intCast, Int.cast_natCast]
    exact hpP
  have hne_top : P.asIdeal.under ℤ ≠ ⊤ := (P.isPrime.comap _).ne_top
  have heq : P.asIdeal.under ℤ = p_int := (hp_max.eq_of_le hne_top hp_le).symm
  exact ⟨heq, ⟨heq.symm⟩⟩

private theorem mapAlgEquiv_smul_eq.{u} {E : Type u} [Field E] [NumberField E]
    (u : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    RingOfIntegers.mapAlgEquiv u • x = u • x := by
  apply Subtype.ext
  change u (x : E) = ((u • x : 𝓞 E) : E)
  exact (NumberField.algebraMap_smul_eq_apply u x).symm

/-- For every rational prime `p`, the identity automorphism belongs to `primeInertiaSet E p`. -/
@[scoped simp]
theorem one_mem_primeInertiaSet.{u} (E : Type u) [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) :
    (1 : E ≃ₐ[ℚ] E) ∈ primeInertiaSet E p := by
  obtain ⟨P, hpP⟩ := exists_prime_above_natPrime E hp
  rw [mem_primeInertiaSet]
  refine ⟨P, hpP, Ideal.mem_inertia.mpr fun x ↦ ?_⟩
  rw [mapAlgEquiv_smul_eq, one_smul, sub_self]
  exact P.asIdeal.zero_mem

/-- **Abelian Prime-Ideal Independence of Inertia**: in an abelian Galois extension `E / ℚ`,
membership of `RingOfIntegers.mapAlgEquiv u` in `P.asIdeal.inertia` is independent of the choice of
prime `P` above `p`. -/
theorem mapAlgEquiv_mem_inertia_iff_of_abelian.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : HeightOneSpectrum (𝓞 E)} (hp₁ : (p : 𝓞 E) ∈ P₁.asIdeal)
    (hp₂ : (p : 𝓞 E) ∈ P₂.asIdeal) (u : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv u ∈ P₁.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) ↔
      RingOfIntegers.mapAlgEquiv u ∈ P₂.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
  have htr : ∀ {Q₁ Q₂ : HeightOneSpectrum (𝓞 E)}, (p : 𝓞 E) ∈ Q₁.asIdeal →
      (p : 𝓞 E) ∈ Q₂.asIdeal →
      RingOfIntegers.mapAlgEquiv u ∈ Q₁.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) →
      RingOfIntegers.mapAlgEquiv u ∈ Q₂.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
    intro Q₁ Q₂ hq₁ hq₂ hu₁
    have hunder : Q₁.asIdeal.under ℤ = Q₂.asIdeal.under ℤ :=
      (under_eq_span_of_natPrime_mem hp hq₁).1.trans (under_eq_span_of_natPrime_mem hp hq₂).1.symm
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 E) (E ≃ₐ[ℚ] E)
      Q₁.asIdeal Q₂.asIdeal hunder
    rw [Ideal.mem_inertia] at hu₁ ⊢
    intro y
    rw [mapAlgEquiv_smul_eq, hg]
    have hcomm : u • y - y = g • (u • (g⁻¹ • y) - g⁻¹ • y) := by
      rw [smul_sub, ← mul_smul, ← mul_smul, mul_comm' g u, mul_assoc, mul_inv_cancel, mul_one,
        smul_inv_smul]
    rw [hcomm]
    have hmem₁ : u • (g⁻¹ • y) - g⁻¹ • y ∈ Q₁.asIdeal := by
      rw [← mapAlgEquiv_smul_eq]
      exact hu₁ (g⁻¹ • y)
    exact Ideal.smul_mem_pointwise_smul g _ _ hmem₁
  exact ⟨htr hp₁ hp₂, htr hp₂ hp₁⟩

/-- In an abelian Galois extension `E / ℚ`, `u ∈ primeInertiaSet E p` holds iff `u` lies in the
inertia subgroup at any single chosen prime `P` above `p`. -/
theorem mem_primeInertiaSet_iff_at_prime.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    {P : HeightOneSpectrum (𝓞 E)} (hpP : (p : 𝓞 E) ∈ P.asIdeal) (u : E ≃ₐ[ℚ] E) :
    u ∈ primeInertiaSet E p ↔
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
  rw [mem_primeInertiaSet]
  exact ⟨fun ⟨Q, hpQ, huQ⟩ ↦ (mapAlgEquiv_mem_inertia_iff_of_abelian hp hpQ hpP u).mp huQ,
    fun huP ↦ ⟨P, hpP, huP⟩⟩

/-- **Abelian Prime-Ideal Independence of Arithmetic Frobenius**: in an abelian Galois extension
`E / ℚ`, an arithmetic Frobenius element at one prime above `p` is also an arithmetic Frobenius
at every other prime above `p`. -/
theorem isArithFrobAt_of_abelian.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : HeightOneSpectrum (𝓞 E)} (hp₁ : (p : 𝓞 E) ∈ P₁.asIdeal)
    (hp₂ : (p : 𝓞 E) ∈ P₂.asIdeal) {frob : E ≃ₐ[ℚ] E}
    (hfrob : IsArithFrobAt ℤ frob P₁.asIdeal) :
    IsArithFrobAt ℤ frob P₂.asIdeal := by
  have hunder : P₁.asIdeal.under ℤ = P₂.asIdeal.under ℤ :=
    (under_eq_span_of_natPrime_mem hp hp₁).1.trans (under_eq_span_of_natPrime_mem hp hp₂).1.symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 E) (E ≃ₐ[ℚ] E)
    P₁.asIdeal P₂.asIdeal hunder
  have hconj : IsArithFrobAt ℤ (g * frob * g⁻¹) (g • P₁.asIdeal) := hfrob.conj g
  have heq : g * frob * g⁻¹ = frob := by
    rw [mul_comm' g frob, mul_assoc, mul_inv_cancel, mul_one]
  rwa [heq, ← hg] at hconj

/-- Finite set of Galois automorphisms `σ : E ≃ₐ[ℚ] E` belonging to the full `p ^ i`-th
arithmetic Frobenius–inertia coset `isPrimePowFrobeniusCoset E p i σ`. -/
@[expose] noncomputable def frobCosetSet.{u} (E : Type u) [Field E] [NumberField E] (p i : ℕ) :
    Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E) (fun σ ↦ isPrimePowFrobeniusCoset E p i σ)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `frobCosetSet`. -/
theorem frobCosetSet_def.{u} (E : Type u) [Field E] [NumberField E] (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobCosetSet E p i =
      @Finset.filter (E ≃ₐ[ℚ] E) (fun σ ↦ isPrimePowFrobeniusCoset E p i σ)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership characterization for `frobCosetSet E p i`. -/
theorem mem_frobCosetSet.{u} {E : Type u} [Field E] [NumberField E] {p i : ℕ}
    (σ : E ≃ₐ[ℚ] E) :
    σ ∈ frobCosetSet E p i ↔ isPrimePowFrobeniusCoset E p i σ := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobCosetSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobCosetSet
private theorem frobOffCmSet_eq.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    frobOffCmSet ιK p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) (Fintype.ofFinite (E ≃ₐ[ℚ] E))) :=
  by rfl

private theorem krLocalWhittakerWeight_eq.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    krLocalWhittakerWeight ιK p i =
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ) :=
  by rfl

private theorem krQuadDensity_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (p i : ℕ) :
    krQuadDensity D hD p i =
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  by rfl

/-- Membership decomposition `σ ∈ frobOffCmSet ιK p i ↔ σ ∈ frobCosetSet E p i ∧ σ ∉ cmSet ιK`. -/
theorem mem_frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p i : ℕ} (σ : E ≃ₐ[ℚ] E) :
    σ ∈ frobOffCmSet ιK p i ↔ σ ∈ frobCosetSet E p i ∧ σ ∉ cmSet ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobOffCmSet_eq, @Finset.mem_filter _ _ (Classical.decPred _), mem_frobCosetSet, mem_cmSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobOffCmSet
private theorem mapAlgEquiv_mul_eq.{u} {E : Type u} [Field E] [NumberField E]
    (σ τ : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv (σ * τ) =
      RingOfIntegers.mapAlgEquiv σ * RingOfIntegers.mapAlgEquiv τ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- **Single-Coset Characterization of `isPrimePowFrobeniusCoset`**: in an abelian Galois extension
`E / ℚ`, relative to any fixed prime `P₀` above `p` and arithmetic Frobenius `frob₀` at `P₀`,
`isPrimePowFrobeniusCoset E p i σ` holds iff `σ * (frob₀ ^ i)⁻¹ ∈ primeInertiaSet E p`. -/
theorem isPrimePowFrobeniusCoset_iff_mem_primeInertiaSet.{u} {E : Type u} [Field E]
    [NumberField E] [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime) (i : ℕ)
    {P₀ : HeightOneSpectrum (𝓞 E)} (hp₀ : (p : 𝓞 E) ∈ P₀.asIdeal)
    {frob₀ : E ≃ₐ[ℚ] E} (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) (σ : E ≃ₐ[ℚ] E) :
    isPrimePowFrobeniusCoset E p i σ ↔ σ * (frob₀ ^ i)⁻¹ ∈ primeInertiaSet E p := by
  rw [mem_primeInertiaSet_iff_at_prime hp hp₀]
  constructor
  · rintro ⟨P, frob, u, hpP, hfrob, hu, hσ_eq⟩
    have hfrob_P₀ : IsArithFrobAt ℤ frob P₀.asIdeal :=
      isArithFrobAt_of_abelian hp hpP hp₀ hfrob
    have hdiff_in : frob * frob₀⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      hfrob_P₀.mul_inv_mem_inertia hfrob₀
    have hv_in : RingOfIntegers.mapAlgEquiv (frob * frob₀⁻¹) ∈
        P₀.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
      rw [Ideal.mem_inertia]
      intro x
      rw [mapAlgEquiv_smul_eq]
      exact Ideal.mem_inertia.mp hdiff_in x
    have hu_eq : u = RingOfIntegers.mapAlgEquiv (σ * (frob ^ i)⁻¹) := by
      rw [mapAlgEquiv_mul_eq, hσ_eq, mul_assoc, ← mapAlgEquiv_mul_eq, mul_inv_cancel]
      exact AlgEquiv.ext fun _ ↦ rfl
    have hu_P₀ : u ∈ P₀.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
      rw [hu_eq]
      exact (mapAlgEquiv_mem_inertia_iff_of_abelian hp hpP hp₀ (σ * (frob ^ i)⁻¹)).mp
        (hu_eq ▸ hu)
    have hpow_eq : frob ^ i * (frob₀ ^ i)⁻¹ = (frob * frob₀⁻¹) ^ i := by
      rw [← inv_pow, ← Commute.mul_pow (mul_comm' frob frob₀⁻¹) i]
    have hprod_eq : RingOfIntegers.mapAlgEquiv (σ * (frob₀ ^ i)⁻¹) =
        u * (RingOfIntegers.mapAlgEquiv (frob * frob₀⁻¹)) ^ i := by
      have hpow_map : ∀ n : ℕ, RingOfIntegers.mapAlgEquiv ((frob * frob₀⁻¹) ^ n) =
          (RingOfIntegers.mapAlgEquiv (frob * frob₀⁻¹)) ^ n := by
        intro n
        induction n with
        | zero =>
          exact AlgEquiv.ext fun _ ↦ rfl
        | succ k ih =>
          rw [pow_succ, mapAlgEquiv_mul_eq, ih, pow_succ]
      rw [hu_eq, ← hpow_map i, ← mapAlgEquiv_mul_eq, ← hpow_eq, mul_assoc, inv_mul_cancel_left]
    rw [hprod_eq]
    exact (P₀.asIdeal.inertia _).mul_mem hu_P₀ ((P₀.asIdeal.inertia _).pow_mem hv_in i)
  · intro hmem
    refine ⟨P₀, frob₀, RingOfIntegers.mapAlgEquiv (σ * (frob₀ ^ i)⁻¹), hp₀, hfrob₀, hmem, ?_⟩
    rw [← mapAlgEquiv_mul_eq, inv_mul_cancel_right]

/-- **Exact Cardinality of `frobCosetSet`**: in an abelian Galois extension `E / ℚ`, for every
rational prime `p` and exponent `i : ℕ`, `(frobCosetSet E p i).card = primeInertiaOrder E p`. -/
theorem card_frobCosetSet_eq_primeInertiaOrder.{u} (E : Type u) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (frobCosetSet E p i).card = primeInertiaOrder E p := by
  obtain ⟨P₀, hp₀⟩ := exists_prime_above_natPrime E hp
  let _instP : Fact p.Prime := ⟨hp⟩
  let _instOver : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (under_eq_span_of_natPrime_mem hp hp₀).2
  obtain ⟨frob₀, hfrob₀⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P₀.asIdeal
  rw [← card_primeInertiaSet_eq_primeInertiaOrder]
  refine (Finset.card_bij (fun u _ ↦ u * frob₀ ^ i) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ heq ↦ mul_right_cancel heq) (fun σ hσ ↦ ?_)).symm
  · rw [mem_frobCosetSet, isPrimePowFrobeniusCoset_iff_mem_primeInertiaSet hp i hp₀ hfrob₀,
      mul_inv_cancel_right]
    exact hu
  · refine ⟨σ * (frob₀ ^ i)⁻¹, ?_, inv_mul_cancel_right σ (frob₀ ^ i)⟩
    exact (isPrimePowFrobeniusCoset_iff_mem_primeInertiaSet hp i hp₀ hfrob₀ σ).mp
      ((mem_frobCosetSet σ).mp hσ)

/-- For every rational prime `p` and exponent `i : ℕ` in an abelian Galois extension `E / ℚ`,
`frobCosetSet E p i` is nonempty. -/
theorem frobCosetSet_nonempty.{u} (E : Type u) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (frobCosetSet E p i).Nonempty := by
  rw [← Finset.card_pos, card_frobCosetSet_eq_primeInertiaOrder E hp i]
  exact one_le_primeInertiaOrder E hp

/-- Universal upper bound `(frobOffCmSet ιK p i).card ≤ primeInertiaOrder E p` in any abelian
Galois extension `E / ℚ`. -/
theorem card_frobOffCmSet_le_primeInertiaOrder.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (frobOffCmSet ιK p i).card ≤ primeInertiaOrder E p := by
  rw [← card_frobCosetSet_eq_primeInertiaOrder E hp i]
  exact Finset.card_le_card fun σ hσ ↦ ((mem_frobOffCmSet ιK σ).mp hσ).1

/-- Universal two-sided sandwich `0 ≤ krLocalWhittakerWeight ιK p i ≤ 2 * log p` at every rational
prime `p` in an abelian Galois extension `E / ℚ`. -/
theorem krLocalWhittakerWeight_bounds.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 ≤ krLocalWhittakerWeight ιK p i ∧
      krLocalWhittakerWeight ιK p i ≤ 2 * Real.log (p : ℝ) := by
  have he_pos : (0 : ℝ) < (primeInertiaOrder E p : ℝ) :=
    Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le)
  have hcard_le : ((frobOffCmSet ιK p i).card : ℝ) ≤ (primeInertiaOrder E p : ℝ) :=
    Nat.cast_le.mpr (card_frobOffCmSet_le_primeInertiaOrder ιK hp i)
  rw [krLocalWhittakerWeight_eq]
  refine ⟨by positivity, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hcard_le
    (mul_nonneg (div_nonneg zero_le_two he_pos.le) hlog_nn)
  have hcan : 2 / (primeInertiaOrder E p : ℝ) * Real.log (p : ℝ) * (primeInertiaOrder E p : ℝ) =
      2 * Real.log (p : ℝ) := by
    field_simp [he_pos.ne']
  rwa [hcan] at hmul

end AbelianFrobeniusCosets

/-! ### 2. Unramified Quadratic Inertia Inclusion and Kronecker–Frobenius Parity -/

section InertFrobeniusParity

private theorem mod_four_eq_three_of_odd_discr {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : D % 4 = 3 ∧ (-(D : ℤ)) % 4 = 1 := by
  have h4 := hD.emod_four_eq_zero_or_one
  have ho := Nat.odd_iff.mp hodd
  omega

private theorem exists_discr_sqrt_dichotomy.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [CharZero E] [Algebra ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E) :
    ∃ δ : K,
      (ιK δ) ^ 2 = algebraMap ℤ E (-(D : ℤ)) ∧
      ιK δ ≠ 0 ∧
      (∀ σ : E ≃ₐ[ℚ] E, σ ∈ cmInflatedSubgroup ιK ↔ σ (ιK δ) = ιK δ) ∧
      (∀ σ : E ≃ₐ[ℚ] E, σ ∉ cmInflatedSubgroup ιK ↔ σ (ιK δ) = -ιK δ) := by
  have hK2 : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  obtain ⟨δ, hδ_sq⟩ := TauCeti.Multiquadratic.exists_sq_eq_discr hK2
  rw [hdiscr, Int.cast_neg, Int.cast_natCast] at hδ_sq
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : 0 < D := NeZero.pos D
  have hι_sq : (ιK δ) ^ 2 = algebraMap ℤ E (-(D : ℤ)) := by
    rw [← map_pow, hδ_sq, map_neg, map_natCast, eq_intCast, Int.cast_neg, Int.cast_natCast]
  have hι_ne : ιK δ ≠ 0 := fun h0 ↦ by
    have h1 := hι_sq
    rw [h0, zero_pow two_ne_zero, eq_intCast] at h1
    have hDz : -(D : ℤ) = 0 := Int.cast_eq_zero.mp h1.symm
    exact (NeZero.ne D) (by omega)
  have hδ_not_rat : ∀ q : ℚ, algebraMap ℚ K q ≠ δ := fun q hq ↦ by
    have hq_sq : (q ^ 2 : ℚ) = -(D : ℚ) := (algebraMap ℚ K).injective <| by
      rw [map_pow, hq, hδ_sq, map_neg, map_natCast]
    have hnn : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
    have hneg : -(D : ℚ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hD_pos)
    linarith
  have hli : LinearIndependent ℚ ![1, δ] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      have ha0 : algebraMap ℚ K a = 0 := by simpa [Algebra.smul_def] using hab
      exact ⟨(map_eq_zero _).mp ha0, rfl⟩
    · refine absurd (?_ : algebraMap ℚ K (-a / b) = δ) (hδ_not_rat (-a / b))
      have h1 : algebraMap ℚ K a + algebraMap ℚ K b * δ = 0 := by
        simpa [Algebra.smul_def] using hab
      have hbK : algebraMap ℚ K b ≠ 0 := (map_ne_zero _).mpr hb
      rw [map_div₀, map_neg]
      field_simp [hbK]
      linear_combination -h1
  have hrng : Set.range ![1, δ] = {1, δ} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hspan : Submodule.span ℚ ({1, δ} : Set K) = ⊤ := by
    rw [← hrng]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hK2]
  have hfix : ∀ σ : E ≃ₐ[ℚ] E, σ ∈ cmInflatedSubgroup ιK ↔ σ (ιK δ) = ιK δ := fun σ ↦
    ⟨fun hσ ↦ hσ δ, fun hσδ y ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan.symm ▸ Submodule.mem_top : y ∈ _)
      simp only [Algebra.smul_def, map_add, map_mul, map_one, AlgHom.commutes, AlgEquiv.commutes,
        hσδ]⟩
  have hnot : ∀ σ : E ≃ₐ[ℚ] E, σ ∉ cmInflatedSubgroup ιK ↔ σ (ιK δ) = -ιK δ := fun σ ↦ by
    rw [hfix σ]
    have hsq_eq : (σ (ιK δ)) ^ 2 = (ιK δ) ^ 2 := by
      rw [← map_pow, hι_sq, eq_intCast, map_intCast]
    refine ⟨fun hne ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).resolve_left hne, fun hneg heq ↦ ?_⟩
    have h2 : (2 : E) * ιK δ = 0 := by linear_combination hneg - heq
    exact (mul_ne_zero two_ne_zero hι_ne) h2
  exact ⟨δ, hι_sq, hι_ne, hfix, hnot⟩

/-- **Unramified Quadratic Inertia Inclusion**: for any rational prime `p ∤ D`, every inertia
automorphism `u ∈ primeInertiaSet E p` fixes `ιK(K)` (`primeInertiaSet E p ⊆ cmSet ιK`). -/
theorem primeInertiaSet_subset_cmSet_of_not_dvd.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) :
    primeInertiaSet E p ⊆ cmSet ιK := by
  obtain ⟨δ, hι_sq, _, _, hnot⟩ := exists_discr_sqrt_dichotomy hD hdiscr ιK
  intro u hu
  rw [mem_cmSet]
  by_contra hu_not
  have hu_neg : u (ιK δ) = -ιK δ := (hnot u).mp hu_not
  obtain ⟨P, hpP, hu_in⟩ := (mem_primeInertiaSet u).mp hu
  by_cases hp2 : p = 2
  · subst hp2
    have hd4 : (-(D : ℤ)) % 4 = 1 := (mod_four_eq_three_of_odd_discr hD hodd).2
    let w : 𝓞 E := ⟨(1 + ιK δ) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq hι_sq hd4⟩
    have hw_in : RingOfIntegers.mapAlgEquiv u • w - w ∈ P.asIdeal :=
      Ideal.mem_inertia.mp hu_in w
    have huw : RingOfIntegers.mapAlgEquiv u • w = 1 - w := by
      apply Subtype.ext
      change u ((1 + ιK δ) / 2) = 1 - (1 + ιK δ) / 2
      rw [map_div₀, map_add, map_one, map_ofNat, hu_neg]
      ring
    rw [huw, show (1 : 𝓞 E) - w - w = 1 - (2 : 𝓞 E) * w by ring] at hw_in
    have h2w : (2 : 𝓞 E) * w ∈ P.asIdeal := P.asIdeal.mul_mem_right w hpP
    have hone : (1 : 𝓞 E) ∈ P.asIdeal := by
      have hsum := P.asIdeal.add_mem hw_in h2w
      rwa [sub_add_cancel] at hsum
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hone isUnit_one)
  · let xO : 𝓞 E := NumberField.integralSqrt hι_sq
    have hx_in : RingOfIntegers.mapAlgEquiv u • xO - xO ∈ P.asIdeal :=
      Ideal.mem_inertia.mp hu_in xO
    have hux : RingOfIntegers.mapAlgEquiv u • xO = -xO := by
      apply Subtype.ext
      change u (algebraMap (𝓞 E) E xO) = -algebraMap (𝓞 E) E xO
      rw [NumberField.algebraMap_integralSqrt, hu_neg]
    rw [hux, show -xO - xO = -(2 : 𝓞 E) * xO by ring] at hx_in
    have hsq_mem : (-(2 : 𝓞 E) * xO) ^ 2 ∈ P.asIdeal := by
      rw [sq]
      exact P.asIdeal.mul_mem_left _ hx_in
    have h4D_eq : (-(2 : 𝓞 E) * xO) ^ 2 = -((4 * D : ℕ) : 𝓞 E) := by
      calc (-(2 : 𝓞 E) * xO) ^ 2 = 4 * xO ^ 2 := by ring
        _ = 4 * algebraMap ℤ (𝓞 E) (-(D : ℤ)) := by rw [NumberField.integralSqrt_sq]
        _ = -((4 * D : ℕ) : 𝓞 E) := by
          rw [eq_intCast, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_neg]
    have h4D_mem : ((4 * D : ℕ) : 𝓞 E) ∈ P.asIdeal := by
      rw [h4D_eq] at hsq_mem
      simpa using P.asIdeal.neg_mem hsq_mem
    have hcop_p2 : Nat.Coprime p 2 :=
      (hp.coprime_iff_not_dvd).mpr fun hd2 ↦
        hp2 ((Nat.le_of_dvd zero_lt_two hd2).antisymm hp.two_le)
    have hcop : Nat.Coprime p (4 * D) :=
      (hcop_p2.pow_right 2).mul_right ((hp.coprime_iff_not_dvd).mpr hndvd)
    have hbez := congrArg (Int.cast : ℤ → 𝓞 E) (Nat.gcd_eq_gcd_ab p (4 * D))
    rw [hcop.gcd_eq_one] at hbez
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbez
    have hone : (1 : 𝓞 E) ∈ P.asIdeal := by
      rw [hbez]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ hpP) (P.asIdeal.mul_mem_right _ h4D_mem)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hone isUnit_one)

private theorem quadChar_natCast_eq_fundamentalDiscriminantChar {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    _root_.UnitaryShimura.quadChar D hD (n : ZMod D) =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD (n : ℤ) : ℂ) := by
  have haux : ∀ (m : ℕ) (hm : m = D) (χ : DirichletCharacter ℂ m),
      (DirichletCharacter.changeLevel (dvd_of_eq hm) χ) (n : ZMod D) = χ (n : ZMod m) := by
    rintro m rfl χ
    rw [DirichletCharacter.changeLevel_self]
  rw [_root_.UnitaryShimura.quadChar_def, haux _ (by simp),
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  congr 2
  simp

/-- **Kronecker–Legendre Identification at Odd Primes**: for every odd prime `p`,
`quadChar D hD (p : ZMod D) = (legendreSym p (-(D : ℤ)) : ℂ)`. -/
theorem quadChar_odd_prime_eq_legendreSym {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = (legendreSym p (-(D : ℤ)) : ℂ) := by
  rw [quadChar_natCast_eq_fundamentalDiscriminantChar,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2]

/-- **Dyadic Kronecker Criterion**: for odd `D` with `-D` fundamental,
`quadChar D hD (2 : ZMod D) = -1` holds iff `D % 8 = 3` (and equals `1` iff `D % 8 = 7`). -/
theorem quadChar_two_iff_mod_eight {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) :
    (_root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = -1 ↔ D % 8 = 3) ∧
      (_root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = 1 ↔ D % 8 = 7) := by
  have hd4 : D % 4 = 3 := (mod_four_eq_three_of_odd_discr hD hodd).1
  rw [show (2 : ZMod D) = ((2 : ℕ) : ZMod D) by simp,
    quadChar_natCast_eq_fundamentalDiscriminantChar hD 2, Nat.cast_ofNat, Int.cast_ofNat,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_two, ZMod.χ₈_int_eq_if_mod_eight]
  have hcases : (-(D : ℤ)) % 8 = 5 ∧ D % 8 = 3 ∨ (-(D : ℤ)) % 8 = 1 ∧ D % 8 = 7 := by omega
  rcases hcases with ⟨h5, h3⟩ | ⟨h1, h7⟩
  · have hne0 : (-(D : ℤ)) % 2 ≠ 0 := by omega
    have hne1 : (-(D : ℤ)) % 8 ≠ 1 := by omega
    have hne7 : (-(D : ℤ)) % 8 ≠ 7 := by omega
    rw [ite_eq_right hne0, ite_eq_right (Or.rec hne1 hne7)]
    norm_num [h3]
  · have hne0 : (-(D : ℤ)) % 2 ≠ 0 := by omega
    rw [ite_eq_right hne0, ite_eq_left (Or.inl h1)]
    norm_num [h7]

/-- **Inert Arithmetic Frobenius Off-CM Theorem**: when `p ∤ D` and
`quadChar D hD (p : ZMod D) = -1`, every arithmetic Frobenius `frob` at any prime `P` of `𝓞 E`
above `p` satisfies `frob ∉ cmInflatedSubgroup ιK`. -/
theorem arithFrob_notMem_cmInflatedSubgroup_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    {P : HeightOneSpectrum (𝓞 E)} (hpP : (p : 𝓞 E) ∈ P.asIdeal)
    {frob : E ≃ₐ[ℚ] E} (hfrob : IsArithFrobAt ℤ frob P.asIdeal) :
    frob ∉ cmInflatedSubgroup ιK := by
  let _instP : Fact p.Prime := ⟨hp⟩
  let _instOver : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (under_eq_span_of_natPrime_mem hp hpP).2
  obtain ⟨δ, hι_sq, _, hfix, _⟩ := exists_discr_sqrt_dichotomy hD hdiscr ιK
  rw [hfix frob]
  intro hfix_δ
  by_cases hp2 : p = 2
  · subst hp2
    have hd4 : (-(D : ℤ)) % 4 = 1 := (mod_four_eq_three_of_odd_discr hD hodd).2
    have hmod8 : (-(D : ℤ)) % 8 = 1 :=
      (TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hι_sq hd4 P.asIdeal hfrob).mp hfix_δ
    have hD3 : D % 8 = 3 := (quadChar_two_iff_mod_eight hD hodd).1.mp hinert
    omega
  · have hndvd_int : ¬ (p : ℤ) ∣ -(D : ℤ) := by
      rw [dvd_neg, Int.ofNat_dvd]
      exact hndvd
    have hleg1 : legendreSym p (-(D : ℤ)) = 1 :=
      (NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hndvd_int hι_sq P.asIdeal hfrob).mp
        hfix_δ
    have hqc : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 := hinert
    rw [quadChar_odd_prime_eq_legendreSym hD hp2, hleg1, Int.cast_one] at hqc
    norm_num at hqc

/-- **Split Arithmetic Frobenius CM-Invariance Theorem**: when `p ∤ D` and
`quadChar D hD (p : ZMod D) = 1`, every arithmetic Frobenius `frob` at any prime `P` of `𝓞 E`
above `p` satisfies `frob ∈ cmInflatedSubgroup ιK`. -/
theorem arithFrob_mem_cmInflatedSubgroup_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    {P : HeightOneSpectrum (𝓞 E)} (hpP : (p : 𝓞 E) ∈ P.asIdeal)
    {frob : E ≃ₐ[ℚ] E} (hfrob : IsArithFrobAt ℤ frob P.asIdeal) :
    frob ∈ cmInflatedSubgroup ιK := by
  let _instP : Fact p.Prime := ⟨hp⟩
  let _instOver : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (under_eq_span_of_natPrime_mem hp hpP).2
  obtain ⟨δ, hι_sq, _, hfix, _⟩ := exists_discr_sqrt_dichotomy hD hdiscr ιK
  rw [hfix frob]
  by_cases hp2 : p = 2
  · subst hp2
    have hd4 : (-(D : ℤ)) % 4 = 1 := (mod_four_eq_three_of_odd_discr hD hodd).2
    have hD7 : D % 8 = 7 := (quadChar_two_iff_mod_eight hD hodd).2.mp hsplit
    have hmod8 : (-(D : ℤ)) % 8 = 1 := by omega
    exact (TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hι_sq hd4 P.asIdeal hfrob).mpr
      hmod8
  · have hndvd_int : ¬ (p : ℤ) ∣ -(D : ℤ) := by
      rw [dvd_neg, Int.ofNat_dvd]
      exact hndvd
    have hqc : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 := hsplit
    rw [quadChar_odd_prime_eq_legendreSym hD hp2] at hqc
    have hleg1 : legendreSym p (-(D : ℤ)) = 1 := by exact_mod_cast hqc
    exact (NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hndvd_int hι_sq P.asIdeal hfrob).mpr
      hleg1

private theorem pow_apply_discr_sqrt_of_neg.{u} {E : Type u} [Field E] [Algebra ℚ E]
    {x : E} {τ : E ≃ₐ[ℚ] E} (hτ : τ x = -x) :
    ∀ i : ℕ, (τ ^ i) x = (-1 : E) ^ i * x
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', AlgEquiv.mul_apply, pow_apply_discr_sqrt_of_neg hτ k, map_mul,
      show τ ((-1 : E) ^ k) = (-1 : E) ^ k by rw [map_pow, map_neg, map_one],
      hτ, pow_succ]
    ring

private theorem exists_cm_mul_frob_pow_of_coset.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) {σ : E ≃ₐ[ℚ] E}
    (hcos : isPrimePowFrobeniusCoset E p i σ) :
    ∃ (P : HeightOneSpectrum (𝓞 E)) (frob w : E ≃ₐ[ℚ] E),
      (p : 𝓞 E) ∈ P.asIdeal ∧
      IsArithFrobAt ℤ frob P.asIdeal ∧
      w ∈ cmInflatedSubgroup ιK ∧
      σ = w * frob ^ i := by
  obtain ⟨P, frob, u_O, hpP, hfrob, hu_O, hσ_eq⟩ := hcos
  let w : E ≃ₐ[ℚ] E := σ * (frob ^ i)⁻¹
  have hw_O : RingOfIntegers.mapAlgEquiv w = u_O := by
    dsimp only [w]
    rw [mapAlgEquiv_mul_eq, hσ_eq, mul_assoc, ← mapAlgEquiv_mul_eq, mul_inv_cancel]
    exact AlgEquiv.ext fun _ ↦ rfl
  have hw_cm : w ∈ cmInflatedSubgroup ιK :=
    (mem_cmSet ιK w).mp (primeInertiaSet_subset_cmSet_of_not_dvd hD hodd hdiscr ιK hp hndvd
      ((mem_primeInertiaSet w).mpr ⟨P, hpP, hw_O ▸ hu_O⟩))
  exact ⟨P, frob, w, hpP, hfrob, hw_cm, (inv_mul_cancel_right σ (frob ^ i)).symm⟩

/-- **Even-Exponent Inert Coset Vanishing**: at an inert prime `p ∤ D` (`quadChar = -1`), for
every even exponent `i`, `frobOffCmSet ιK p i = ∅` and `krLocalWhittakerWeight ιK p i = 0`. -/
theorem frobOffCmSet_eq_empty_of_inert_even.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : Even i) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) :
    frobOffCmSet ιK p i = ∅ ∧ krLocalWhittakerWeight ιK p i = 0 := by
  obtain ⟨δ, _, _, hfix, hnot⟩ := exists_discr_sqrt_dichotomy hD hdiscr ιK
  have hemp : frobOffCmSet ιK p i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    rw [mem_frobOffCmSet, mem_frobCosetSet, mem_cmSet] at hσ
    obtain ⟨P, frob, w, hpP, hfrob, hw_cm, hσ_decomp⟩ :=
      exists_cm_mul_frob_pow_of_coset hD hodd hdiscr ιK hp hndvd hσ.1
    have hfrob_neg : frob (ιK δ) = -ιK δ :=
      (hnot frob).mp (arithFrob_notMem_cmInflatedSubgroup_of_inert hD hodd hdiscr ιK hp hndvd
        hinert hpP hfrob)
    have hpow_fix : (frob ^ i) (ιK δ) = ιK δ := by
      rw [pow_apply_discr_sqrt_of_neg hfrob_neg i, hi.neg_one_pow, one_mul]
    have hσ_fix : σ (ιK δ) = ιK δ := by
      rw [hσ_decomp, AlgEquiv.mul_apply, hpow_fix, (hfix w).mp hw_cm]
    exact hσ.2 ((hfix σ).mpr hσ_fix)
  refine ⟨hemp, ?_⟩
  rw [krLocalWhittakerWeight_eq, hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- **Odd-Exponent Inert Coset Fullness**: at an inert prime `p ∤ D` (`quadChar = -1`), for every
odd exponent `i`, `frobOffCmSet ιK p i = frobCosetSet E p i`, its cardinality equals
`primeInertiaOrder E p`, and `krLocalWhittakerWeight ιK p i = 2 * log p`. -/
theorem card_frobOffCmSet_eq_of_inert_odd.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : Odd i) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) :
    frobOffCmSet ιK p i = frobCosetSet E p i ∧
      (frobOffCmSet ιK p i).card = primeInertiaOrder E p ∧
      krLocalWhittakerWeight ιK p i = 2 * Real.log (p : ℝ) := by
  obtain ⟨δ, _, _, hfix, hnot⟩ := exists_discr_sqrt_dichotomy hD hdiscr ιK
  have heq_set : frobOffCmSet ιK p i = frobCosetSet E p i := by
    ext σ
    rw [mem_frobOffCmSet, mem_frobCosetSet, mem_cmSet]
    refine ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, fun hcm ↦ ?_⟩⟩
    obtain ⟨P, frob, w, hpP, hfrob, hw_cm, hσ_decomp⟩ :=
      exists_cm_mul_frob_pow_of_coset hD hodd hdiscr ιK hp hndvd hσ
    have hfrob_neg : frob (ιK δ) = -ιK δ :=
      (hnot frob).mp (arithFrob_notMem_cmInflatedSubgroup_of_inert hD hodd hdiscr ιK hp hndvd
        hinert hpP hfrob)
    have hpow_neg : (frob ^ i) (ιK δ) = -ιK δ := by
      rw [pow_apply_discr_sqrt_of_neg hfrob_neg i, hi.neg_one_pow, neg_one_mul]
    have hσ_neg : σ (ιK δ) = -ιK δ := by
      rw [hσ_decomp, AlgEquiv.mul_apply, hpow_neg, map_neg, (hfix w).mp hw_cm]
    exact ((hnot σ).mpr hσ_neg) hcm
  have hcard : (frobOffCmSet ιK p i).card = primeInertiaOrder E p :=
    heq_set ▸ card_frobCosetSet_eq_primeInertiaOrder E hp i
  have he_ne : (primeInertiaOrder E p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_primeInertiaOrder E hp))
  refine ⟨heq_set, hcard, ?_⟩
  rw [krLocalWhittakerWeight_eq, hcard]
  field_simp [he_ne]

/-- **Split-Prime Coset Vanishing**: at a split prime `p ∤ D` (`quadChar = 1`), for every exponent
`i : ℕ`, `frobOffCmSet ιK p i = ∅` and `krLocalWhittakerWeight ιK p i = 0`. -/
theorem frobOffCmSet_eq_empty_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (i : ℕ) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) :
    frobOffCmSet ιK p i = ∅ ∧ krLocalWhittakerWeight ιK p i = 0 := by
  have hemp : frobOffCmSet ιK p i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    rw [mem_frobOffCmSet, mem_frobCosetSet, mem_cmSet] at hσ
    obtain ⟨P, frob, w, hpP, hfrob, hw_cm, hσ_decomp⟩ :=
      exists_cm_mul_frob_pow_of_coset hD hodd hdiscr ιK hp hndvd hσ.1
    have hfrob_cm : frob ∈ cmInflatedSubgroup ιK :=
      arithFrob_mem_cmInflatedSubgroup_of_split hD hodd hdiscr ιK hp hndvd hsplit hpP hfrob
    exact hσ.2 (hσ_decomp ▸ (cmInflatedSubgroup ιK).mul_mem hw_cm
      ((cmInflatedSubgroup ιK).pow_mem hfrob_cm i))
  refine ⟨hemp, ?_⟩
  rw [krLocalWhittakerWeight_eq, hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

end InertFrobeniusParity

/-! ### 3. Inert Kudla–Rapoport Local Whittaker Theorem (`krLocalWhittakerWeight_eq_of_inert`) and
Partial Sums -/

section LocalInertDensity

/-- Evaluation of `krQuadDensity D hD p i` at an inert prime `p ∤ D` (`quadChar = -1`). -/
theorem krQuadDensity_of_inert {D p : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (i : ℕ) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) :
    krQuadDensity D hD p i = (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hqc : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 := hinert
  rw [krQuadDensity_eq, ite_eq_right hndvd, hqc, Complex.neg_re, Complex.one_re]

/-- **Main Theorem (`LocalInertWhittaker`)**: at every rational prime `p ∤ D` inert in `K / ℚ`
(`quadChar D hD (p : ZMod D) = -1`), the local Whittaker derivative density equals
`(1 - (-1)^i) * log p` and matches `krQuadDensity D hD p i` (Kudla–Rapoport 2011, Theorem 1.1). -/
theorem krLocalWhittakerWeight_eq_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) :
    krLocalWhittakerWeight ιK p i = (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ) ∧
      krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hval : krLocalWhittakerWeight ιK p (m + 1) =
      (1 - (-1 : ℝ) ^ (m + 1)) * Real.log (p : ℝ) := by
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · have hodd_i : Odd (m + 1) := hm_even.add_one
      rw [(card_frobOffCmSet_eq_of_inert_odd hD hodd hdiscr ιK hp hodd_i hndvd hinert).2.2,
        hodd_i.neg_one_pow]
      ring
    · have heven_i : Even (m + 1) := hm_odd.add_one
      rw [(frobOffCmSet_eq_empty_of_inert_even hD hodd hdiscr ιK hp heven_i hndvd hinert).2,
        heven_i.neg_one_pow]
      ring
  exact (congrArg (fun _ : E ≃ₐ[ℚ] E ↦ _) (AlgEquiv.symm_symm (cmConjAut E))).mp
    ⟨hval, hval.trans (krQuadDensity_of_inert hD (m + 1) hndvd hinert).symm⟩

/-- **Truncated Exponent Summation at Inert Primes**: for every truncation `M : ℕ`, summing
`krLocalWhittakerWeight ιK p i` over `1 ≤ i ≤ M` at an inert prime `p ∤ D` yields
`(((M + 1) / 2 : ℕ) : ℝ) * (2 * Real.log p)`. -/
theorem sum_Icc_krLocalWhittakerWeight_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i =
      (((M + 1) / 2 : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih,
      (krLocalWhittakerWeight_eq_of_inert hD hodd hdiscr ιK hp (Nat.le_add_left 1 k) hndvd
        hinert).1]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hodd_s : Odd (r + r + 1) := ⟨r, by ring⟩
      have hd1 : (r + r + 1) / 2 = r := by omega
      have hd2 : (r + r + 1 + 1) / 2 = r + 1 := by omega
      rw [hodd_s.neg_one_pow, hd1, hd2]
      push_cast
      ring
    · have heven_s : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
      have hd1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have hd2 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
      rw [heven_s.neg_one_pow, hd1, hd2]
      ring

end LocalInertDensity

/-! ### 4. Closed Ground Producers and Hypothesis-Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

local instance instLiwCycTwelveExt : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

local instance instLiwCycTwelveAbGalois : IsAbelianGalois ℚ (CyclotomicField 12 ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {12} ℚ (CyclotomicField 12 ℚ)

local instance instLiwCycTwelveCM : IsCMField (CyclotomicField 12 ℚ) :=
  NumberField.IsCMField.of_cyclotomicField 12 (by omega)

local instance instLiwCycThreeExt : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

local instance instLiwCycThreeAbGalois : IsAbelianGalois ℚ (CyclotomicField 3 ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {3} ℚ (CyclotomicField 3 ℚ)

local instance instLiwCycThreeCM : IsCMField (CyclotomicField 3 ℚ) :=
  NumberField.IsCMField.of_cyclotomicField 3 (by omega)

/-- Canonical `ℚ`-algebra embedding `QuadNeg3 = ℚ(√-3) →ₐ[ℚ] E` associated to any primitive cube
root of unity `ω ∈ E`, sending `⟨0, 1⟩` to `2 * ω + 1`. -/
@[expose] noncomputable def quadNeg3OfPrimCubeRoot {E : Type*} [Field E] [CharZero E] {ω : E}
    (hω : IsPrimitiveRoot ω 3) : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E :=
  let s : E := 2 * ω + 1
  have hs_sq : s ^ 2 = -3 := by
    have hg := hω.geom_sum_eq_zero (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hg
    dsimp only [s]
    linear_combination 4 * hg
  { toFun := fun z ↦ algebraMap ℚ E z.re + algebraMap ℚ E z.im * s
    map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    map_mul' := fun x y ↦ by
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
        map_add, map_mul]
      have hmap_neg3 : algebraMap ℚ E ((-3 : ℤ) : ℚ) = -3 := by norm_num
      rw [hmap_neg3]
      linear_combination -(algebraMap ℚ E x.im * algebraMap ℚ E y.im) * hs_sq
    map_zero' := by simp
    map_add' := fun x y ↦ by
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
      ring
    commutes' := fun q ↦ by simp }

/-- Canonical `ℚ`-algebra embedding `QuadNeg3 = ℚ(√-3) →ₐ[ℚ] CyclotomicField 12 ℚ` sending
`⟨0, 1⟩` to `2 * ζ₁₂ ^ 4 + 1`. -/
@[expose] noncomputable def quadNeg3ToCyc12 : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField
    12 ℚ :=
  quadNeg3OfPrimCubeRoot ((IsCyclotomicExtension.zeta_spec 12 ℚ (CyclotomicField 12 ℚ)).pow
    (by norm_num) (by norm_num : 12 = 4 * 3))

/-- Canonical `ℚ`-algebra embedding `QuadNeg3 = ℚ(√-3) →ₐ[ℚ] CyclotomicField 3 ℚ` sending
`⟨0, 1⟩` to `2 * ζ₃ + 1`. -/
@[expose] noncomputable def quadNeg3ToCyc3 : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 3
    ℚ :=
  quadNeg3OfPrimCubeRoot (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))

/-- Closed `0`-binder ground `primeInertiaSet` producer on `CyclotomicField 12 ℚ` at `p = 5`. -/
@[expose] noncomputable def cyc12InertiaFive :
    Finset (CyclotomicField 12 ℚ ≃ₐ[ℚ] CyclotomicField 12 ℚ) :=
  primeInertiaSet (CyclotomicField 12 ℚ) 5

/-- Closed `0`-binder ground `frobCosetSet` producer on `CyclotomicField 12 ℚ` at `(p, i) = (5, 1)`.
-/
@[expose] noncomputable def cyc12FrobCosetFiveOne :
    Finset (CyclotomicField 12 ℚ ≃ₐ[ℚ] CyclotomicField 12 ℚ) :=
  frobCosetSet (CyclotomicField 12 ℚ) 5 1

private theorem quadChar_three_five (hD3 : Int.IsFundamentalDiscr (-(3 : ℤ))) :
    _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := by
  let _instP5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hleg5 : legendreSym 5 (-((3 : ℕ) : ℤ)) = -1 := by norm_num
  rw [show (5 : ZMod 3) = ((5 : ℕ) : ZMod 3) by simp,
    quadChar_odd_prime_eq_legendreSym hD3 (by norm_num), hleg5, Int.cast_neg, Int.cast_one]

/-- **Closed Ground Inert Realization (`p = 5` and `p = 2` on `QuadNeg3 ↪ CyclotomicField 12 ℚ`)**:
verifies nonemptiness of `cyc12InertiaFive` and `cyc12FrobCosetFiveOne`, inertness of both the odd
prime `p = 5` and the dyadic prime `p = 2` (which ramifies in `ℚ(ζ₁₂)`) in `QuadNeg3`, exact
Whittaker evaluations `2 * log 5` and `2 * log 2` at `i = 1`, and the partial sum `4 * log 5` over
`1 ≤ i ≤ 3`. -/
private theorem cyc12_inert_five_and_two_witness :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    cyc12InertiaFive.Nonempty ∧
      cyc12FrobCosetFiveOne.Nonempty ∧
      _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 ∧
      _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 5 1 = 2 * Real.log 5 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 2 1 = 2 * Real.log 2 ∧
      0 < krLocalWhittakerWeight quadNeg3ToCyc12 5 1 ∧
      ∑ i ∈ Finset.Icc 1 3, krLocalWhittakerWeight quadNeg3ToCyc12 5 i = 4 * Real.log 5 := by
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hndvd5 : ¬ (5 ∣ 3) := by norm_num
  have hndvd2 : ¬ (2 ∣ 3) := by norm_num
  have hinert5 : _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := quadChar_three_five hD3
  have hinert2 : _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 :=
    (quadChar_two_iff_mod_eight hD3 hodd3).1.mpr (by norm_num)
  have hw5 : krLocalWhittakerWeight quadNeg3ToCyc12 5 1 = 2 * Real.log 5 := by
    have h := (krLocalWhittakerWeight_eq_of_inert hD3 hodd3 hdiscr3 quadNeg3ToCyc12 hp5 le_rfl
        hndvd5 hinert5).1
    norm_num at h
    exact h
  have hw2 : krLocalWhittakerWeight quadNeg3ToCyc12 2 1 = 2 * Real.log 2 := by
    have h := (krLocalWhittakerWeight_eq_of_inert hD3 hodd3 hdiscr3 quadNeg3ToCyc12 Nat.prime_two
        le_rfl hndvd2
      hinert2).1
    norm_num at h
    exact h
  have hsum5 : ∑ i ∈ Finset.Icc 1 3, krLocalWhittakerWeight quadNeg3ToCyc12 5 i =
      4 * Real.log 5 := by
    rw [sum_Icc_krLocalWhittakerWeight_of_inert hD3 hodd3 hdiscr3 quadNeg3ToCyc12 hp5 hndvd5
      hinert5 3]
    norm_num
    ring
  refine ⟨⟨1, one_mem_primeInertiaSet (CyclotomicField 12 ℚ) hp5⟩,
    frobCosetSet_nonempty (CyclotomicField 12 ℚ) hp5 1,
    hinert5, hinert2, hw5, hw2, ?_, hsum5⟩
  rw [hw5]
  exact mul_pos two_pos (Real.log_pos (by norm_num))

/-- **Sharpness Counterexample 1 (Even-Exponent Vanishing at `p = 5, i = 2`)**: at the inert prime
`p = 5` in `QuadNeg3`, `frobCosetSet` is nonempty at `i = 2`, yet `frobOffCmSet` is empty and
`krLocalWhittakerWeight` vanishes (`0 ≠ 2 * log 5`), confirming necessity of the `(1 - (-1)^i)`
parity factor. -/
theorem cyc12_even_exponent_sharpness :
    (frobCosetSet (CyclotomicField 12 ℚ) 5 2).Nonempty ∧
      frobOffCmSet quadNeg3ToCyc12 5 2 = ∅ ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 5 2 = 0 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 5 2 ≠ 2 * Real.log 5 := by
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have hp5 : (5 : ℕ).Prime := by norm_num
  obtain ⟨hemp, hzero⟩ := frobOffCmSet_eq_empty_of_inert_even hD3 hodd3 hdiscr3 quadNeg3ToCyc12
    hp5 ⟨1, rfl⟩ (by norm_num) (quadChar_three_five hD3)
  refine ⟨frobCosetSet_nonempty (CyclotomicField 12 ℚ) hp5 2, hemp, hzero, ?_⟩
  rw [hzero]
  exact (mul_pos two_pos (Real.log_pos (by norm_num))).ne

/-- **Sharpness Counterexample 2 (Split-Prime Vanishing at Odd Exponent `p = 7, i = 1`)**: at the
unramified prime `p = 7` (`¬ (7 ∣ 3)`) and odd exponent `i = 1`, `quadChar 3 hD3 (7 : ZMod 3) = 1`
causes `krLocalWhittakerWeight` to vanish (`0 ≠ (1 - (-1)^1) * log 7`), confirming that the
inertness hypothesis `quadChar = -1` in `krLocalWhittakerWeight_eq_of_inert` cannot be omitted. -/
theorem cyc12_split_seven_sharpness :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    ¬ (7 ∣ 3) ∧
      Odd 1 ∧
      _root_.UnitaryShimura.quadChar 3 hD3 (7 : ZMod 3) = 1 ∧
      frobOffCmSet quadNeg3ToCyc12 7 1 = ∅ ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 7 1 = 0 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 7 1 ≠
        (1 - (-1 : ℝ) ^ 1) * Real.log (7 : ℝ) := by
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have hp7 : (7 : ℕ).Prime := by norm_num
  let _instP7 : Fact (Nat.Prime 7) := ⟨hp7⟩
  have hleg7 : legendreSym 7 (-((3 : ℕ) : ℤ)) = 1 := by norm_num
  have hsplit7 : _root_.UnitaryShimura.quadChar 3 hD3 (7 : ZMod 3) = 1 := by
    rw [show (7 : ZMod 3) = ((7 : ℕ) : ZMod 3) by simp,
      quadChar_odd_prime_eq_legendreSym hD3 (by norm_num), hleg7, Int.cast_one]
  obtain ⟨hemp, hzero⟩ := frobOffCmSet_eq_empty_of_split hD3 hodd3 hdiscr3 quadNeg3ToCyc12
    hp7 1 (by norm_num) hsplit7
  refine ⟨by norm_num, ⟨0, rfl⟩, hsplit7, hemp, hzero, ?_⟩
  rw [hzero]
  have hpos : 0 < (1 - (-1 : ℝ) ^ 1) * Real.log (7 : ℝ) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact hpos.ne

/-- **Sharpness Counterexample 3 (Ramified-Prime Half-Inertia Contrast at `p = 3 ∣ 3`)**: on
`QuadNeg3 ↪ CyclotomicField 3 ℚ`, the ramified prime `p = 3` violates both
`primeInertiaSet ⊆ cmSet` and the inert parity formula `(1 - (-1)^i) * log 3` for every `i ≥ 1`,
evaluating instead to `krLocalWhittakerWeight quadNeg3ToCyc3 3 i = log 3` for all `i : ℕ`. -/
theorem cyc3_ramified_three_sharpness :
    ¬ (primeInertiaSet (CyclotomicField 3 ℚ) 3 ⊆ cmSet quadNeg3ToCyc3) ∧
      (∀ i : ℕ, krLocalWhittakerWeight quadNeg3ToCyc3 3 i = Real.log 3) ∧
      krLocalWhittakerWeight quadNeg3ToCyc3 3 1 ≠ (1 - (-1 : ℝ) ^ 1) * Real.log 3 ∧
      krLocalWhittakerWeight quadNeg3ToCyc3 3 2 ≠ (1 - (-1 : ℝ) ^ 2) * Real.log 3 := by
  classical
  let E := CyclotomicField 3 ℚ
  let _instP3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _instCycPow : IsCyclotomicExtension {3 ^ 1} ℚ E := CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨_, _, _, _, hdiscr3⟩ := quadNeg3_discr_props
  have hneg3 : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [hdiscr3]
    norm_num
  have hc_not_cm : cmConjAut E ∉ cmInflatedSubgroup quadNeg3ToCyc3 :=
    cmConjAut_notMem_cmInflatedSubgroup hneg3 quadNeg3ToCyc3
  let ζ : E := IsCyclotomicExtension.zeta (3 ^ 1) ℚ E
  have hζ : IsPrimitiveRoot ζ (3 ^ 1) := IsCyclotomicExtension.zeta_spec (3 ^ 1) ℚ E
  have hζ_cube : ζ ^ 3 = 1 := by simpa using hζ.pow_eq_one
  have hζ_sum : 1 + ζ + ζ ^ 2 = 0 := by
    have hg := hζ.geom_sum_eq_zero (by norm_num)
    rw [pow_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one] at hg
    exact hg
  have hcζ : cmConjAut E ζ = ζ ^ 2 := by
    have instNE : Nonempty (E →+* ℂ) := inferInstance
    let φ : E →+* ℂ := Classical.choice instNE
    have hn3 : ‖φ ζ‖ ^ 3 = 1 := by rw [← norm_pow, ← map_pow, hζ_cube, map_one, norm_one]
    have hn1 : ‖φ ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hn3
    have hmul1 : cmConjAut E ζ * ζ = 1 := φ.injective <| by
      rw [map_mul, map_one, cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj,
        mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hn1, one_pow]
    linear_combination ζ ^ 2 * hmul1 - cmConjAut E ζ * hζ_cube
  obtain ⟨P, hp3P⟩ := exists_prime_above_natPrime E Nat.prime_three
  let ζO : 𝓞 E := ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have hζO_sum : 1 + ζO + ζO ^ 2 = 0 := Subtype.ext hζ_sum
  have hπ_sq : (ζO - 1) ^ 2 = -(3 : 𝓞 E) * ζO := by linear_combination hζO_sum
  have hπ_mem : ζO - 1 ∈ P.asIdeal := by
    have hsq_mem : (ζO - 1) ^ 2 ∈ P.asIdeal := by
      rw [hπ_sq, neg_mul]
      exact P.asIdeal.neg_mem (P.asIdeal.mul_mem_right ζO hp3P)
    exact P.isPrime.mem_of_pow_mem 2 hsq_mem
  have hclosure := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  have hadj_le : Algebra.adjoin ℤ ({ζ} : Set E) ≤ integralClosure ℤ E :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hζ.isIntegral (by norm_num)))
  have hc_in : cmConjAut E ∈ primeInertiaSet E 3 := by
    rw [mem_primeInertiaSet]
    refine ⟨P, hp3P, Ideal.mem_inertia.mpr fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hclosure.isIntegral_iff.mp x.2
    have hy_val : (y : E) = (x : E) := hy
    have hind : ∀ z ∈ Algebra.adjoin ℤ ({ζ} : Set E),
        ∀ x_z : 𝓞 E, (x_z : E) = z →
          RingOfIntegers.mapAlgEquiv (cmConjAut E) • x_z - x_z ∈ P.asIdeal := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem w hw =>
        rcases Set.mem_singleton_iff.mp hw with rfl
        intro x_z hxz
        rw [show x_z = ζO from Subtype.ext hxz]
        have hdiff : RingOfIntegers.mapAlgEquiv (cmConjAut E) • ζO - ζO =
            (ζO - 1) * ζO := by
          apply Subtype.ext
          change cmConjAut E ζ - ζ = (ζ - 1) * ζ
          rw [hcζ]
          ring
        rw [hdiff]
        exact P.asIdeal.mul_mem_right ζO hπ_mem
      | algebraMap m =>
        intro x_z hxz
        have hm_eq : (x_z : E) = ((m : 𝓞 E) : E) := by
          rw [hxz, eq_intCast]
          rfl
        rw [Subtype.ext hm_eq, mapAlgEquiv_smul_eq]
        have hfix_m : cmConjAut E • (m : 𝓞 E) = (m : 𝓞 E) := by
          apply Subtype.ext
          change cmConjAut E (m : E) = (m : E)
          exact map_intCast (cmConjAut E) m
        rw [hfix_m, sub_self]
        exact P.asIdeal.zero_mem
      | add a b ha hb iha ihb =>
        intro x_z hxz
        let xa : 𝓞 E := ⟨a, hadj_le ha⟩
        let xb : 𝓞 E := ⟨b, hadj_le hb⟩
        rw [show x_z = xa + xb from Subtype.ext hxz, smul_add,
          show RingOfIntegers.mapAlgEquiv (cmConjAut E) • xa +
            RingOfIntegers.mapAlgEquiv (cmConjAut E) • xb - (xa + xb) =
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xa - xa) +
              (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xb - xb) by ring]
        exact P.asIdeal.add_mem (iha xa rfl) (ihb xb rfl)
      | mul a b ha hb iha ihb =>
        intro x_z hxz
        let xa : 𝓞 E := ⟨a, hadj_le ha⟩
        let xb : 𝓞 E := ⟨b, hadj_le hb⟩
        rw [show x_z = xa * xb from Subtype.ext hxz, MulSemiringAction.smul_mul,
          show (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xa) *
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xb) - xa * xb =
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xa) *
              (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xb - xb) +
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) • xa - xa) * xb by ring]
        exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (ihb xb rfl))
          (P.asIdeal.mul_mem_right _ (iha xa rfl))
    exact hind y.1 y.2 x hy_val.symm
  have hnot_sub : ¬ (primeInertiaSet E 3 ⊆ cmSet quadNeg3ToCyc3) := fun hsub ↦
    hc_not_cm ((mem_cmSet quadNeg3ToCyc3 _).mp (hsub hc_in))
  have hfin2 : @Module.finrank ℚ E _ _ DivisionRing.toRatAlgebra.toModule = 2 := by
    have hmod : (DivisionRing.toRatAlgebra : Algebra ℚ E) = CyclotomicField.algebra 3 ℚ :=
      Subsingleton.elim _ _
    rw [hmod]
    exact (IsCyclotomicExtension.finrank (n := 3) E
      (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have htwo_cm := (two_card_cm hneg3 quadNeg3ToCyc3).2
  have hcard_cm : (cmSet quadNeg3ToCyc3).card = 1 := by
    change 2 * (cmSet quadNeg3ToCyc3).card =
      @Module.finrank ℚ E _ _ DivisionRing.toRatAlgebra.toModule at htwo_cm
    omega
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  have hcard_gal : (@Finset.univ (E ≃ₐ[ℚ] E) instFT).card = 2 := by
    rw [@Finset.card_univ _ instFT, ← @Nat.card_eq_fintype_card _ instFT,
      (two_card_cm hneg3 quadNeg3ToCyc3).1.symm, hcard_cm]
  have hc_ne1 : cmConjAut E ≠ 1 := fun h1 ↦ hc_not_cm (h1 ▸ (cmInflatedSubgroup _).one_mem)
  have hpair_le : ({1, cmConjAut E} : Finset (E ≃ₐ[ℚ] E)) ⊆ primeInertiaSet E 3 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · exact one_mem_primeInertiaSet E Nat.prime_three
    · rw [Finset.mem_singleton.mp hg1]
      exact hc_in
  have hcard_in_ge : 2 ≤ (primeInertiaSet E 3).card := by
    have h2 : ({1, cmConjAut E} : Finset (E ≃ₐ[ℚ] E)).card = 2 :=
      Finset.card_pair hc_ne1.symm
    exact h2 ▸ Finset.card_le_card hpair_le
  have hcard_in_le : (primeInertiaSet E 3).card ≤ 2 :=
    hcard_gal ▸ Finset.card_le_card (@Finset.subset_univ _ instFT _)
  have he3_eq : primeInertiaOrder E 3 = 2 := by
    rw [← card_primeInertiaSet_eq_primeInertiaOrder]
    omega
  have hall_i : ∀ i : ℕ, krLocalWhittakerWeight quadNeg3ToCyc3 3 i = Real.log 3 := fun i ↦ by
    have hcard_cos : (frobCosetSet E 3 i).card = 2 :=
      (card_frobCosetSet_eq_primeInertiaOrder E Nat.prime_three i).trans he3_eq
    have hcos_univ : frobCosetSet E 3 i = @Finset.univ (E ≃ₐ[ℚ] E) instFT :=
      Finset.eq_of_subset_of_card_le (@Finset.subset_univ _ instFT _) (by omega)
    have hoff_sdiff : frobOffCmSet quadNeg3ToCyc3 3 i =
        @Finset.univ (E ≃ₐ[ℚ] E) instFT \ cmSet quadNeg3ToCyc3 := by
      ext g
      rw [mem_frobOffCmSet, hcos_univ, Finset.mem_sdiff]
    have hcard_off : (frobOffCmSet quadNeg3ToCyc3 3 i).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card
        (@Finset.subset_univ _ instFT (cmSet quadNeg3ToCyc3))
      rw [hoff_sdiff]
      omega
    rw [krLocalWhittakerWeight_eq, he3_eq, hcard_off]
    norm_num
  refine ⟨hnot_sub, hall_i, ?_, ?_⟩
  · rw [hall_i 1]
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    linarith
  · rw [hall_i 2]
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    linarith

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker
