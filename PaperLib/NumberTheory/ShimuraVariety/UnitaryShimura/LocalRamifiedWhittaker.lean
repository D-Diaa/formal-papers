/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Local Ramified Kudla–Rapoport Whittaker Densities and Half-Inertia Coset Splitting

Develops the local ramified Galois–inertia and Kudla–Rapoport Whittaker derivative density theory
for imaginary quadratic fields `K / ℚ` of odd fundamental discriminant `-D` embedded into abelian
CM number fields `E / ℚ` (Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local
densities*, *Invent. Math.* **228** (2022), Theorem 1.2.1, and J. H. Bruinier, B. Howard, S. S.
Kudla, M. Rapoport, and T. Yang, *Astérisque* **421**, 2020, Section 4.4):

1. **Abelian Inertia Subgroup Uniformity and Prime-Power Frobenius–Inertia Cosets**:
   defines `frobFullSet` and `frobCmSet` complementing `frobOffCmSet`, proves that all
   primes of `𝓞 E` above a rational prime `p` in an abelian Galois extension `E / ℚ` share a common
   inertia subgroup of order `primeInertiaOrder E p = P.asIdeal.ramificationIdx ℤ`, characterizes
   `isPrimePowFrobeniusCoset E p i σ` for `1 ≤ i` as a single right coset of that inertia subgroup,
   and proves `(frobFullSet E p i).card = primeInertiaOrder E p` together with the disjoint
   partition `(frobCmSet ιK p i).card + (frobOffCmSet ιK p i).card = (frobFullSet E p i).card`.
2. **Ramified Quadratic Half-Inertia Splitting and Local Whittaker Density
  (`krLocalWhittakerWeight_eq_log_of_ramified`)**:
   proves that at every rational prime `p ∣ D` ramified in `K / ℚ`, the inertia subgroup of `E / ℚ`
   at `p` is not contained in `cmInflatedSubgroup ιK`, deduces the exact involution bijection
   `(frobCmSet ιK p i).card = (frobOffCmSet ιK p i).card` and half-inertia identity
   `2 * (frobOffCmSet ιK p i).card = primeInertiaOrder E p`, evaluates
   `krLocalWhittakerWeight ιK p i = Real.log (p : ℝ) = krQuadDensity D hD p i`
   (`krLocalWhittakerWeight_eq_log_of_ramified`), and proves constant-cutoff evaluation of
     `ramifiedWhittakerTerm`.
3. **Closed Ground Witnesses and Unramified Sharpness Counterexamples**:
   constructs closed `0`-binder ground coset and Whittaker-term witnesses on `CyclotomicField 3 ℚ`
   and `QuadNeg3 ↪ CyclotomicField 12 ℚ` at the ramified prime `p = 3`, and proves that dropping
   `p ∣ D` breaks both half-inertia splitting and the `Real.log p` Whittaker density in opposite
   directions at the split prime `p = 7` (`0`) and the inert prime `p = 5` (`2 * Real.log 5`).

## Main declarations

* `LocalRamifiedWhittaker.frobFullSet`,
  `LocalRamifiedWhittaker.frobCmSet`,
  `LocalRamifiedWhittaker.ramifiedWhittakerTerm`.
* `LocalRamifiedWhittaker.primeInertiaOrder_eq_ramificationIdx`,
  `LocalRamifiedWhittaker.isPrimePowFrobeniusCoset_iff_mem_inertia`,
  `LocalRamifiedWhittaker.card_frobFullSet_eq_primeInertiaOrder`,
  `LocalRamifiedWhittaker.card_frobCmSet_add_frobOffCmSet`,
  `LocalRamifiedWhittaker.exists_inertia_notMem_cmInflatedSubgroup`,
  `LocalRamifiedWhittaker.card_frobCmSet_eq_card_frobOffCmSet`,
  `LocalRamifiedWhittaker.krLocalWhittakerWeight_eq_log_of_ramified`,
  `LocalRamifiedWhittaker.ramifiedWhittakerTerm_const_cutoff`.
* `LocalRamifiedWhittaker.cycThree_ramified_three_ground`,
  `LocalRamifiedWhittaker.cycTwelve_ramified_three_ground`,
  `LocalRamifiedWhittaker.not_ramified_whittaker_split_seven`,
  `LocalRamifiedWhittaker.not_ramified_whittaker_inert_five`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Finset IsDedekindDomain NumberField Polynomial
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open LocalSplitWhittaker (frobOffCmSet)
open LocalSplitWhittaker (krLocalWhittakerWeight)
open LocalSplitWhittaker (frobeniusValuationSum)
open LocalSplitWhittaker (frobeniusValuationSum_def)
open LocalSplitWhittaker (jetAvg jetAvg_def)
open LocalSplitWhittaker (cyclotomicTwelve_cmProps)
open scoped BigOperators IsMulCommutative NumberField Pointwise Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalRamifiedWhittaker

/-! ### 1. Abelian Inertia Uniformity and Prime-Power Frobenius–Inertia Cosets -/

section AbelianFrobeniusCosets

/-- Full Frobenius–inertia coset `Finset` of `Gal(E / ℚ)` at rational prime `p` and exponent
`i`. -/
@[expose] noncomputable def frobFullSet.{u} (E : Type u) [Field E] [NumberField E]
    (p i : ℕ) : Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E)
    (fun σ ↦ isPrimePowFrobeniusCoset E p i σ)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `frobFullSet`. -/
theorem frobFullSet_def.{u} (E : Type u) [Field E] [NumberField E] (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobFullSet E p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership in `frobFullSet E p i` is equivalent to `isPrimePowFrobeniusCoset E p i σ`. -/
theorem mem_frobFullSet.{u} {E : Type u} [Field E] [NumberField E]
    {p i : ℕ} {σ : E ≃ₐ[ℚ] E} :
    σ ∈ frobFullSet E p i ↔ isPrimePowFrobeniusCoset E p i σ := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobFullSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobFullSet
/-- In-CM Frobenius–inertia coset `Finset` at rational prime `p` and exponent `i`, consisting of
elements `σ ∈ frobFullSet E p i` fixing `ιK(K)`. -/
@[expose] noncomputable def frobCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) : Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E)
    (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∈ cmInflatedSubgroup ιK)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `frobCmSet`. -/
theorem frobCmSet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobCmSet ιK p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∈ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership characterization for `frobCmSet`. -/
theorem mem_frobCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] {ιK : K →ₐ[ℚ] E} {p i : ℕ} {σ : E ≃ₐ[ℚ] E} :
    σ ∈ frobCmSet ιK p i ↔
      isPrimePowFrobeniusCoset E p i σ ∧ σ ∈ cmInflatedSubgroup ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobCmSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobCmSet
private theorem frobOffCmSet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobOffCmSet ιK p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership characterization for `frobOffCmSet`. -/
theorem mem_frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] {ιK : K →ₐ[ℚ] E} {p i : ℕ} {σ : E ≃ₐ[ℚ] E} :
    σ ∈ frobOffCmSet ιK p i ↔
      isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobOffCmSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobOffCmSet
/-- **Exact Partition of `frobFullSet`**: `frobCmSet ιK p i` and `frobOffCmSet ιK p i` are
disjoint and their cardinalities sum to `(frobFullSet E p i).card`. -/
theorem card_frobCmSet_add_frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    Disjoint (frobCmSet ιK p i) (frobOffCmSet ιK p i) ∧
      (frobCmSet ιK p i).card + (frobOffCmSet ιK p i).card = (frobFullSet E p i).card := by
  let _ : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq _
  have hdisj : Disjoint (frobCmSet ιK p i) (frobOffCmSet ιK p i) :=
    Finset.disjoint_left.mpr fun σ h1 h2 ↦
      (mem_frobOffCmSet.mp h2).2 (mem_frobCmSet.mp h1).2
  refine ⟨hdisj, ?_⟩
  have hunion : frobCmSet ιK p i ∪ frobOffCmSet ιK p i = frobFullSet E p i := by
    ext σ
    rw [Finset.mem_union, mem_frobCmSet, mem_frobOffCmSet, mem_frobFullSet]
    refine ⟨fun h ↦ ?_, fun hcos ↦ ?_⟩
    · rcases h with ⟨hcos, _⟩ | ⟨hcos, _⟩
      · exact hcos
      · exact hcos
    · by_cases hm : σ ∈ cmInflatedSubgroup ιK
      · exact Or.inl ⟨hcos, hm⟩
      · exact Or.inr ⟨hcos, hm⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem exists_primeIdeal_above_nat_prime (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) :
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
    have hintE : IsIntegral ℤ (algebraMap ℚ E (1 / (p : ℚ))) := by
      rw [hinv_eq]
      exact ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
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

private theorem liesOver_span_of_natCast_mem {E : Type*} [Field E]
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hp_le : p_int ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_comap.mpr (by simpa using hpP)
  exact ⟨hp_max.eq_of_le ((P.isPrime.comap _).ne_top) hp_le⟩

private theorem mapAlgEquiv_mul_aut {E : Type*} [Field E] [NumberField E]
    (a b : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv (a * b) =
      RingOfIntegers.mapAlgEquiv a * RingOfIntegers.mapAlgEquiv b :=
  AlgEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

private theorem mapAlgEquiv_mem_inertia_iff {E : Type*} [Field E] [NumberField E]
    (P : Ideal (𝓞 E)) (u : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv u ∈ P.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) ↔
      u ∈ P.inertia (E ≃ₐ[ℚ] E) := by
  rw [Ideal.mem_inertia, Ideal.mem_inertia]
  refine forall_congr' fun x ↦ ?_
  have heq : RingOfIntegers.mapAlgEquiv u • x = u • x := RingOfIntegers.ext rfl
  rw [heq]

private theorem inertia_normal_of_abelian {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] (P : Ideal (𝓞 E)) : (P.inertia (E ≃ₐ[ℚ] E)).Normal :=
  ⟨fun u hu g ↦ by
    rw [mul_comm' g u, mul_assoc, mul_inv_cancel, mul_one]
    exact hu⟩

private theorem abelian_inertia_eq_of_natCast_mem {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (P Q : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal)
    (hpQ : (p : 𝓞 E) ∈ Q.asIdeal) :
    P.asIdeal.inertia (E ≃ₐ[ℚ] E) = Q.asIdeal.inertia (E ≃ₐ[ℚ] E) := by
  let _ : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_of_natCast_mem hp P hpP
  let _ : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_of_natCast_mem hp Q hpQ
  let _ : (P.asIdeal.inertia (E ≃ₐ[ℚ] E)).Normal := inertia_normal_of_abelian P.asIdeal
  exact Ideal.inertia_eq_of_liesOver (Ideal.span {(p : ℤ)}) P.asIdeal Q.asIdeal (E ≃ₐ[ℚ] E)

/-- **Abelian Inertia Subgroup Order and Ramification Index Identity**: in an abelian Galois number
field `E / ℚ`, for every rational prime `p` and every prime `P : HeightOneSpectrum (𝓞 E)` above `p`,
`primeInertiaOrder E p` equals `Nat.card (P.asIdeal.inertia (E ≃ₐ[ℚ] E))` and
`P.asIdeal.ramificationIdx ℤ`. -/
theorem primeInertiaOrder_eq_ramificationIdx.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    primeInertiaOrder E p = Nat.card (P.asIdeal.inertia (E ≃ₐ[ℚ] E)) ∧
      primeInertiaOrder E p = P.asIdeal.ramificationIdx ℤ := by
  have hcard : primeInertiaOrder E p = Nat.card (P.asIdeal.inertia (E ≃ₐ[ℚ] E)) := by
    rw [primeInertiaOrder_def]
    let eqv : {u : E ≃ₐ[ℚ] E | ∃ Q : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ Q.asIdeal ∧
        RingOfIntegers.mapAlgEquiv u ∈ Q.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} ≃
        P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      { toFun := fun u ↦
          ⟨u.1, by
            obtain ⟨Q, hpQ, hu⟩ := u.2
            rw [abelian_inertia_eq_of_natCast_mem hp P Q hpP hpQ]
            exact (mapAlgEquiv_mem_inertia_iff Q.asIdeal u.1).mp hu⟩
        invFun := fun u ↦
          ⟨u.1, P, hpP, (mapAlgEquiv_mem_inertia_iff P.asIdeal u.1).mpr u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr eqv
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_ne_bot : p_int ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hover_Z : P.asIdeal.LiesOver p_int := liesOver_span_of_natCast_mem hp P hpP
  let _ : Ideal.IsMaximal P.asIdeal := P.isMaximal
  let _ : Ideal.IsMaximal (P.asIdeal.under ℤ) := hover_Z.over ▸ hp_max
  let _ : Field (ℤ ⧸ P.asIdeal.under ℤ) := Ideal.Quotient.field (P.asIdeal.under ℤ)
  let _ : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let _ : Finite (ℤ ⧸ P.asIdeal.under ℤ) :=
    Ring.HasFiniteQuotients.finiteQuotient (hover_Z.over ▸ hp_ne_bot)
  let _ : Fintype (ℤ ⧸ P.asIdeal.under ℤ) := Fintype.ofFinite (ℤ ⧸ P.asIdeal.under ℤ)
  have hram : Nat.card (P.asIdeal.inertia (E ≃ₐ[ℚ] E)) = P.asIdeal.ramificationIdx ℤ :=
    Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := ℤ) (G := E ≃ₐ[ℚ] E) P.asIdeal
  exact ⟨hcard, hcard.trans hram⟩

private theorem isArithFrobAt_all_above_abelian {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    {P₀ P : HeightOneSpectrum (𝓞 E)} (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal)
    (hpP : (p : 𝓞 E) ∈ P.asIdeal) {frob₀ : E ≃ₐ[ℚ] E}
    (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) :
    IsArithFrobAt ℤ frob₀ P.asIdeal := by
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  let _ : P₀.asIdeal.LiesOver p_int := liesOver_span_of_natCast_mem hp P₀ hpP₀
  let _ : P.asIdeal.LiesOver p_int := liesOver_span_of_natCast_mem hp P hpP
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p_int P₀.asIdeal P.asIdeal (E ≃ₐ[ℚ] E)
  have hconj := hfrob₀.conj τ
  have hcomm : τ * frob₀ * τ⁻¹ = frob₀ := by
    rw [mul_comm' τ frob₀, mul_assoc, mul_inv_cancel, mul_one]
  rwa [hcomm, hτ] at hconj

private theorem pow_mul_inv_mem_subgroup_of_le {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] (I₀ : Subgroup (E ≃ₐ[ℚ] E)) {a b : E ≃ₐ[ℚ] E}
    (h1 : a * b⁻¹ ∈ I₀) {i : ℕ} (hi : 1 ≤ i) :
    a ^ i * (b ^ i)⁻¹ ∈ I₀ := by
  induction i, hi using Nat.le_induction with
  | base =>
    rwa [pow_one, pow_one]
  | succ k _ ih =>
    have hprod : (a ^ k * (b ^ k)⁻¹) * (a * b⁻¹) = a ^ (k + 1) * (b ^ (k + 1))⁻¹ := by
      rw [pow_succ, pow_succ, mul_inv_rev, mul_comm' b⁻¹ (b ^ k)⁻¹]
      calc (a ^ k * (b ^ k)⁻¹) * (a * b⁻¹)
          = a ^ k * ((b ^ k)⁻¹ * a) * b⁻¹ := by group
        _ = a ^ k * (a * (b ^ k)⁻¹) * b⁻¹ := by rw [mul_comm' (b ^ k)⁻¹ a]
        _ = (a ^ k * a) * ((b ^ k)⁻¹ * b⁻¹) := by group
    rw [← hprod]
    exact I₀.mul_mem ih h1

/-- **Abelian Single-Coset Characterization of `isPrimePowFrobeniusCoset`**: in an abelian Galois
extension `E / ℚ`, for any prime `P₀` above `p`, any arithmetic Frobenius `frob₀` at `P₀`, and any
`1 ≤ i`, `isPrimePowFrobeniusCoset E p i σ` holds iff `σ * (frob₀ ^ i)⁻¹` lies in
`P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)`. -/
theorem isPrimePowFrobeniusCoset_iff_mem_inertia.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (P₀ : HeightOneSpectrum (𝓞 E)) (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal)
    {frob₀ : E ≃ₐ[ℚ] E} (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) (σ : E ≃ₐ[ℚ] E) :
    isPrimePowFrobeniusCoset E p i σ ↔
      σ * (frob₀ ^ i)⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨P, frob, u, hpP, hfrob, hu, hσ_eq⟩
    have hfrob₀_P : IsArithFrobAt ℤ frob₀ P.asIdeal :=
      isArithFrobAt_all_above_abelian hp hpP₀ hpP hfrob₀
    have hw_P : frob * frob₀⁻¹ ∈ P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      hfrob.mul_inv_mem_inertia hfrob₀_P
    have hw : frob * frob₀⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := by
      rwa [abelian_inertia_eq_of_natCast_mem hp P₀ P hpP₀ hpP]
    have hw_pow : frob ^ i * (frob₀ ^ i)⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      pow_mul_inv_mem_subgroup_of_le (P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)) hw hi
    set v : E ≃ₐ[ℚ] E := σ * (frob ^ i)⁻¹
    have hu_eq : RingOfIntegers.mapAlgEquiv v = u := by
      have hmul := mapAlgEquiv_mul_aut v (frob ^ i)
      have hv_mul : v * frob ^ i = σ := by
        dsimp only [v]
        group
      rw [hv_mul, hσ_eq] at hmul
      exact mul_right_cancel hmul.symm
    have hv_P : v ∈ P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      (mapAlgEquiv_mem_inertia_iff P.asIdeal v).mp (hu_eq.symm ▸ hu)
    have hv : v ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := by
      rwa [abelian_inertia_eq_of_natCast_mem hp P₀ P hpP₀ hpP]
    have hmul : v * (frob ^ i * (frob₀ ^ i)⁻¹) = σ * (frob₀ ^ i)⁻¹ := by
      dsimp only [v]
      group
    rw [← hmul]
    exact (P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)).mul_mem hv hw_pow
  · set v : E ≃ₐ[ℚ] E := σ * (frob₀ ^ i)⁻¹
    refine ⟨P₀, frob₀, RingOfIntegers.mapAlgEquiv v, hpP₀, hfrob₀,
      (mapAlgEquiv_mem_inertia_iff P₀.asIdeal v).mpr hmem, ?_⟩
    rw [← mapAlgEquiv_mul_aut]
    exact congrArg RingOfIntegers.mapAlgEquiv (by
      dsimp only [v]
      group)

/-- **Full Frobenius–Inertia Coset Cardinality**: in an abelian Galois number field `E / ℚ`, for
every rational prime `p` and exponent `1 ≤ i`, `(frobFullSet E p i).card = primeInertiaOrder E p`.
-/
theorem card_frobFullSet_eq_primeInertiaOrder.{u} (E : Type u) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    (frobFullSet E p i).card = primeInertiaOrder E p := by
  obtain ⟨P₀, hpP₀⟩ := exists_primeIdeal_above_nat_prime E hp
  let _instFactP : Fact p.Prime := ⟨hp⟩
  let _instOver₀ : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    liesOver_span_of_natCast_mem hp P₀ hpP₀
  obtain ⟨frob₀, hfrob₀⟩ :=
    NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P₀.asIdeal
  rw [(primeInertiaOrder_eq_ramificationIdx hp P₀ hpP₀).1]
  let eqvFull : {σ // σ ∈ frobFullSet E p i} ≃ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
    { toFun := fun x ↦
        ⟨x.1 * (frob₀ ^ i)⁻¹,
         (isPrimePowFrobeniusCoset_iff_mem_inertia hp hi P₀ hpP₀ hfrob₀ x.1).mp
           (mem_frobFullSet.mp x.2)⟩
      invFun := fun u ↦
        ⟨u.1 * frob₀ ^ i,
         mem_frobFullSet.mpr
           ((isPrimePowFrobeniusCoset_iff_mem_inertia hp hi P₀ hpP₀ hfrob₀ _).mpr
             (by
               rw [mul_inv_cancel_right]
               exact u.2))⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr eqvFull

end AbelianFrobeniusCosets

/-! ### 2. Ramified Quadratic Half-Inertia Splitting and Local Whittaker Density -/

section RamifiedWhittaker

/-- **Ramified Off-CM Inertia Existence**: when `K / ℚ` is a quadratic number field with
`NumberField.discr K = -(D : ℤ)` embedded via `ιK : K →ₐ[ℚ] E` into a Galois number field `E / ℚ`
and a rational prime `p` divides `D`, the inertia subgroup at any prime `P` of `𝓞 E` above `p`
contains an automorphism outside `cmInflatedSubgroup ιK`. -/
theorem exists_inertia_notMem_cmInflatedSubgroup.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E]
    {D : ℕ} (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ D)
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    ∃ u : E ≃ₐ[ℚ] E, u ∈ P.asIdeal.inertia (E ≃ₐ[ℚ] E) ∧ u ∉ cmInflatedSubgroup ιK := by
  by_contra hall
  push Not at hall
  let _instFactP : Fact p.Prime := ⟨hp⟩
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_ne_bot : p_int ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hover_Z : P.asIdeal.LiesOver p_int := liesOver_span_of_natCast_mem hp P hpP
  let B : IntermediateField ℚ E := ιK.fieldRange
  let eKB : K ≃ₐ[ℚ] B := AlgEquiv.ofInjectiveField ιK
  let _ : NumberField B := NumberField.of_intermediateField B
  have hrankB : Module.finrank ℚ B = 2 :=
    eKB.symm.toLinearEquiv.finrank_eq.trans (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
  have hdiscrB : NumberField.discr B = -(D : ℤ) :=
    (NumberField.discr_eq_discr_of_algEquiv B eKB.symm).trans hdiscr
  have hp_ram : p ∈ NumberField.ramifiedPrimes B := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, hdiscrB, dvd_neg]
    exact Int.ofNat_dvd.mpr hdvd
  let qB : Ideal (𝓞 B) := P.asIdeal.under (𝓞 B)
  have hover_qB_Z : qB.LiesOver p_int := by
    refine ⟨?_⟩
    change p_int = (P.asIdeal.under (𝓞 B)).under ℤ
    rw [Ideal.under_under]
    exact hover_Z.over
  have heB : qB.ramificationIdx ℤ = 2 :=
    NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hrankB hp_ram qB
  have hIC : IsIntegralClosure (𝓞 E) (𝓞 B) E :=
    { algebraMap_injective := FaithfulSMul.algebraMap_injective (𝓞 E) E
      isIntegral_iff := fun {x} ↦
        ⟨fun hx ↦ ⟨⟨x, isIntegral_trans (R := ℤ) (A := 𝓞 B) x hx⟩, rfl⟩,
         fun ⟨y, hy⟩ ↦ hy ▸ y.2.tower_top⟩ }
  have _ : Module.Finite (𝓞 B) (𝓞 E) := IsIntegralClosure.finite (𝓞 B) B E (𝓞 E)
  have _ : IsGaloisGroup (E ≃ₐ[B] E) (𝓞 B) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[B] E) (𝓞 B) (𝓞 E) B E
  have hqB_ne_bot : qB ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot qB
  let _ : Ideal.IsMaximal P.asIdeal := P.isMaximal
  let _ : Ideal.IsMaximal qB := Ideal.IsPrime.isMaximal inferInstance hqB_ne_bot
  let _ : Ideal.IsMaximal (P.asIdeal.under ℤ) := hover_Z.over ▸ hp_max
  let _ : Field (𝓞 B ⧸ qB) := Ideal.Quotient.field qB
  let _ : Field (ℤ ⧸ P.asIdeal.under ℤ) := Ideal.Quotient.field (P.asIdeal.under ℤ)
  let _ : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let _ : Finite (𝓞 B ⧸ qB) := Ring.HasFiniteQuotients.finiteQuotient hqB_ne_bot
  let _ : Finite (ℤ ⧸ P.asIdeal.under ℤ) :=
    Ring.HasFiniteQuotients.finiteQuotient (hover_Z.over ▸ hp_ne_bot)
  let _ : Fintype (𝓞 B ⧸ qB) := Fintype.ofFinite (𝓞 B ⧸ qB)
  let _ : Fintype (ℤ ⧸ P.asIdeal.under ℤ) := Fintype.ofFinite (ℤ ⧸ P.asIdeal.under ℤ)
  have hcard_Z : Nat.card (P.asIdeal.inertia (E ≃ₐ[ℚ] E)) = P.asIdeal.ramificationIdx ℤ :=
    Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := ℤ) (G := E ≃ₐ[ℚ] E) P.asIdeal
  have hcard_B : Nat.card (P.asIdeal.inertia (E ≃ₐ[B] E)) = P.asIdeal.ramificationIdx (𝓞 B) :=
    Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 B) (G := E ≃ₐ[B] E) P.asIdeal
  let eqvIn : P.asIdeal.inertia (E ≃ₐ[B] E) ≃ P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
    { toFun := fun g ↦
        ⟨g.1.restrictScalars ℚ, Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp g.2 x⟩
      invFun := fun u ↦
        ⟨{ u.1 with
           commutes' := fun b ↦ by
             obtain ⟨k, hk⟩ := b.2
             change u.1 (b : E) = (b : E)
             rw [← hk]
             exact hall u.1 u.2 k },
         Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp u.2 x⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl) }
  have hcard_eq : P.asIdeal.ramificationIdx (𝓞 B) = P.asIdeal.ramificationIdx ℤ := by
    rw [← hcard_B, ← hcard_Z]
    exact Nat.card_congr eqvIn
  have htower : P.asIdeal.ramificationIdx ℤ =
      qB.ramificationIdx ℤ * P.asIdeal.ramificationIdx (𝓞 B) :=
    Ideal.ramificationIdx_tower (R := ℤ) qB P.asIdeal
  have hpos_Z : 0 < P.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ P.asIdeal
  rw [heB, hcard_eq] at htower
  omega

/-- **In-CM / Off-CM Frobenius–Inertia Coset Equipotence at Ramified Primes**: at every prime
`p ∣ D` (`Odd D`, `NumberField.discr K = -(D : ℤ)`) and exponent `1 ≤ i`, left translation by an
off-CM inertia element maps `frobCmSet ιK p i` bijectively onto `frobOffCmSet ιK p i`. -/
theorem card_frobCmSet_eq_card_frobOffCmSet.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hodd : Odd D) (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hdvd : p ∣ D) :
    (frobCmSet ιK p i).card = (frobOffCmSet ιK p i).card := by
  have hD_pos : 0 < D := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  obtain ⟨P₀, hpP₀⟩ := exists_primeIdeal_above_nat_prime E hp
  let _instFactP : Fact p.Prime := ⟨hp⟩
  let _instOver₀ : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    liesOver_span_of_natCast_mem hp P₀ hpP₀
  obtain ⟨frob₀, hfrob₀⟩ :=
    NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P₀.asIdeal
  obtain ⟨u₁, hu₁_in, hu₁_not⟩ :=
    exists_inertia_notMem_cmInflatedSubgroup hdiscr ιK hp hdvd P₀ hpP₀
  refine Finset.card_bij (fun σ _ ↦ u₁ * σ) (fun σ hσ ↦ ?_)
    (fun _ _ _ _ heq ↦ mul_left_cancel heq) (fun τ hτ ↦ ?_)
  · obtain ⟨hcos, hmem⟩ := mem_frobCmSet.mp hσ
    refine mem_frobOffCmSet.mpr ⟨?_, fun hprod_mem ↦ hu₁_not ?_⟩
    · rw [isPrimePowFrobeniusCoset_iff_mem_inertia hp hi P₀ hpP₀ hfrob₀] at hcos ⊢
      rw [mul_assoc]
      exact (P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)).mul_mem hu₁_in hcos
    · have h1 := (cmInflatedSubgroup ιK).mul_mem hprod_mem
        ((cmInflatedSubgroup ιK).inv_mem hmem)
      rwa [mul_inv_cancel_right] at h1
  · obtain ⟨hcos, hnot⟩ := mem_frobOffCmSet.mp hτ
    refine ⟨u₁⁻¹ * τ, mem_frobCmSet.mpr ⟨?_, ?_⟩, by group⟩
    · rw [isPrimePowFrobeniusCoset_iff_mem_inertia hp hi P₀ hpP₀ hfrob₀] at hcos ⊢
      rw [mul_assoc]
      exact (P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)).mul_mem
        ((P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)).inv_mem hu₁_in) hcos
    · have href_u : cmReflexPartner ιK 1 u₁ ∈ cmInflatedSubgroup ιK :=
        (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (Subgroup.one_mem _) u₁).mpr hu₁_not
      have href_τ : cmReflexPartner ιK 1 τ ∈ cmInflatedSubgroup ιK :=
        (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (Subgroup.one_mem _) τ).mpr hnot
      have hprod := (cmInflatedSubgroup ιK).mul_mem href_u
        ((cmInflatedSubgroup ιK).inv_mem href_τ)
      rw [cmReflexPartner_apply, cmReflexPartner_apply, one_mul, one_mul, mul_inv_rev,
        inv_inv] at hprod
      have heq_ut : (u₁⁻¹ * cmConjAut E) * ((cmConjAut E)⁻¹ * τ) = u₁⁻¹ * τ := by group
      rwa [heq_ut] at hprod

private theorem krLocalWhittakerWeight_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    krLocalWhittakerWeight ιK p i =
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ) :=
  by rfl

private theorem krQuadDensity_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (p i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i =
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  by rfl

/-- **Main Theorem (`LocalRamifiedWhittaker`, Li–Zhang 2022, Theorem 1.2.1)**: at every rational
prime `p ∣ D` ramified in `K / ℚ` (`discr K = -D` odd fundamental), exact half-inertia coset
splitting `2 * (frobOffCmSet ιK p i).card = primeInertiaOrder E p` holds and
`krLocalWhittakerWeight ιK p i = Real.log (p : ℝ) = krQuadDensity D hD p i`. -/
theorem krLocalWhittakerWeight_eq_log_of_ramified.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hdvd : p ∣ D) :
    2 * (frobOffCmSet ιK p i).card = primeInertiaOrder E p ∧
      krLocalWhittakerWeight ιK p i = Real.log (p : ℝ) ∧
      krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i := by
  have hcard_full : (frobFullSet E p i).card = primeInertiaOrder E p :=
    card_frobFullSet_eq_primeInertiaOrder E hp hi
  have hpart : (frobCmSet ιK p i).card + (frobOffCmSet ιK p i).card =
      (frobFullSet E p i).card :=
    (card_frobCmSet_add_frobOffCmSet ιK p i).2
  have heq_cm : (frobCmSet ιK p i).card = (frobOffCmSet ιK p i).card :=
    card_frobCmSet_eq_card_frobOffCmSet hodd hdiscr ιK hp hi hdvd
  have htwo_card : 2 * (frobOffCmSet ιK p i).card = primeInertiaOrder E p := by
    omega
  have he_pos : (primeInertiaOrder E p : ℝ) ≠ 0 := by
    have h1 := one_le_primeInertiaOrder E hp
    exact Nat.cast_ne_zero.mpr (by omega)
  have htwo_real : 2 * ((frobOffCmSet ιK p i).card : ℝ) = (primeInertiaOrder E p : ℝ) := by
    exact_mod_cast htwo_card
  have hwt : krLocalWhittakerWeight ιK p i = Real.log (p : ℝ) := by
    rw [krLocalWhittakerWeight_def]
    calc (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ)
        = ((2 * ((frobOffCmSet ιK p i).card : ℝ)) / (primeInertiaOrder E p : ℝ)) *
            Real.log (p : ℝ) := by ring
      _ = ((primeInertiaOrder E p : ℝ) / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) := by
          rw [htwo_real]
      _ = Real.log (p : ℝ) := by rw [div_self he_pos, one_mul]
  have hquad : krQuadDensity D hD p i = Real.log (p : ℝ) := by
    rw [krQuadDensity_def]
    simp only [hdvd, ↓reduceIte]
  exact ⟨htwo_card, hwt, hwt.trans hquad.symm⟩

/-- Single-prime-power Serre–Tate jet contribution at `(p, i)`, matching the inner summand of
`frobeniusValuationSum`. -/
@[expose] noncomputable def ramifiedWhittakerTerm.{u} {K E : Type u} [Field K] [Field E]
  [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
    ∑ σ ∈ frobOffCmSet ιK p i,
      (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- Definitional unfolding of `ramifiedWhittakerTerm`. -/
theorem ramifiedWhittakerTerm_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ramifiedWhittakerTerm ιK p i K_ord ν =
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ∑ σ ∈ frobOffCmSet ιK p i,
          (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) :=
  by rfl

/-- Base-case vanishing of `ramifiedWhittakerTerm` at `p = 0`. -/
@[scoped simp]
theorem ramifiedWhittakerTerm_zero_prime.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ramifiedWhittakerTerm ιK 0 i K_ord ν = 0 := by
  rw [ramifiedWhittakerTerm_def, Nat.cast_zero, Real.log_zero, mul_zero, zero_mul]

/-- **Ramified Constant-Cutoff Jet Evaluation**: at a ramified prime `p ∣ D` (`Odd D`,
`discr K = -D`), when `ν` equals `ν₀` on `cmInflatedSubgroup ιK`, `ramifiedWhittakerTerm` collapses
to `Real.log (p : ℝ) * ((K_ord / p ^ i - ν₀ : ℕ) : ℝ)`. -/
theorem ramifiedWhittakerTerm_const_cutoff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hdvd : p ∣ D)
    (K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    ramifiedWhittakerTerm ιK p i K_ord ν =
      Real.log (p : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
  have hD_pos : 0 < D := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  have hterm : ∀ σ ∈ frobOffCmSet ιK p i,
      (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
        (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := fun σ hσ ↦ by
    have hnot : σ ∉ cmInflatedSubgroup ιK := (mem_frobOffCmSet.mp hσ).2
    have hmem : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
      (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (Subgroup.one_mem _) σ).mpr hnot
    rw [hν _ hmem]
  rw [ramifiedWhittakerTerm_def, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hwt := (krLocalWhittakerWeight_eq_log_of_ramified hD hodd hdiscr ιK hp hi hdvd).2.1
  rw [krLocalWhittakerWeight_def] at hwt
  calc (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          (((frobOffCmSet ιK p i).card : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ))
      = ((2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ((frobOffCmSet ιK p i).card : ℝ)) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by ring
    _ = Real.log (p : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by rw [hwt]

end RamifiedWhittaker

/-! ### 3. Closed Ground Witnesses and Unramified Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

private theorem finrank_and_discr_cyclotomicThree :
    Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 ∧
      NumberField.discr (CyclotomicField 3 ℚ) = -(3 : ℤ) := by
  let K₃ := CyclotomicField 3 ℚ
  let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hrank : Module.finrank ℚ K₃ = 2 :=
    (IsCyclotomicExtension.finrank (n := 3) K₃
      (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  let ζ : K₃ := IsCyclotomicExtension.zeta 3 ℚ K₃
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K₃
  have hgeom : 1 + ζ + ζ ^ 2 = 0 := by
    have hg := hζ.geom_sum_eq_zero (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      at hg
    exact hg
  let s : K₃ := 2 * ζ + 1
  have hs_sq : s ^ 2 = algebraMap ℤ K₃ (-3 : ℤ) := by
    rw [map_neg, map_ofNat]
    dsimp only [s]
    linear_combination 4 * hgeom
  have hnsq : ¬ IsSquare ((-3 : ℤ) : ℚ) := by
    rintro ⟨r, hr⟩
    have hnn : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    norm_num at hr
    linarith
  let θ : 𝓞 K₃ := NumberField.integralSqrt hs_sq
  have hmin : minpoly ℤ θ = X ^ 2 - C (-3 : ℤ) := NumberField.minpoly_integralSqrt hs_sq hnsq
  have hgen : Algebra.adjoin ℚ {(θ : K₃)} = ⊤ := by
    have hθs : (θ : K₃) = s := NumberField.algebraMap_integralSqrt hs_sq
    rw [hθs, eq_top_iff]
    have hadj_ζ : Algebra.adjoin ℚ ({ζ} : Set K₃) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    rw [← hadj_ζ, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hs_mem : s ∈ Algebra.adjoin ℚ ({s} : Set K₃) := Algebra.self_mem_adjoin_singleton ℚ s
    have hζ_eq : ζ = (1 / 2 : K₃) * (s - 1) := by
      dsimp only [s]
      ring
    rw [hζ_eq]
    have hhalf_mem : (1 / 2 : K₃) ∈ Algebra.adjoin ℚ ({s} : Set K₃) := by
      rw [show (1 / 2 : K₃) = algebraMap ℚ K₃ (1 / 2 : ℚ) by norm_num]
      exact Subalgebra.algebraMap_mem _ _
    exact Subalgebra.mul_mem _ hhalf_mem (Subalgebra.sub_mem _ hs_mem (Subalgebra.one_mem _))
  have hsf : Squarefree (-3 : ℤ) := Int.prime_three.squarefree.neg
  have hdiscr := TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
  have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (-3 : ℤ) = -3 :=
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by norm_num)
  exact ⟨hrank, hdiscr.trans hfd⟩

/-- **Closed `0`-Binder Ground Verification on `CyclotomicField 3 ℚ` at Ramified Prime `p = 3`**:
verifies `(frobFullSet K₃ 3 1).card = 2`, `(1 : K₃ ≃ₐ[ℚ] K₃) ∈ frobCmSet (AlgHom.id ℚ K₃) 3 1`, and
`ramifiedWhittakerTerm (AlgHom.id ℚ K₃) 3 1 9 (fun _ ↦ 1) = 2 * Real.log 3`. -/
theorem cycThree_ramified_three_ground :
    let K₃ := CyclotomicField 3 ℚ
    let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
    (frobFullSet K₃ 3 1).card = 2 ∧
      (1 : K₃ ≃ₐ[ℚ] K₃) ∈ frobCmSet (AlgHom.id ℚ K₃) 3 1 ∧
      ramifiedWhittakerTerm (AlgHom.id ℚ K₃) 3 1 9 (fun _ ↦ 1) = 2 * Real.log (3 : ℝ) := by
  let K₃ := CyclotomicField 3 ℚ
  let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _instAb : IsAbelianGalois ℚ K₃ := IsCyclotomicExtension.isAbelianGalois {3} ℚ K₃
  let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
  obtain ⟨hrank, hdiscr⟩ := finrank_and_discr_cyclotomicThree
  let _instQuad : Algebra.IsQuadraticExtension ℚ K₃ := ⟨hrank⟩
  have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, Int.prime_three.squarefree.neg⟩)
  have hodd3 : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  have hsub := krLocalWhittakerWeight_eq_log_of_ramified hD3 hodd3 hdiscr (AlgHom.id ℚ K₃)
      Nat.prime_three
    (le_rfl : 1 ≤ 1) (dvd_refl 3)
  have hcard_gal : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ K₃).trans hrank
  have hfull_eq : (frobFullSet K₃ 3 1).card = primeInertiaOrder K₃ 3 :=
    card_frobFullSet_eq_primeInertiaOrder K₃ Nat.prime_three (le_rfl : 1 ≤ 1)
  have hfull_le : (frobFullSet K₃ 3 1).card ≤ 2 := by
    let instFT : Fintype (K₃ ≃ₐ[ℚ] K₃) := Fintype.ofFinite (K₃ ≃ₐ[ℚ] K₃)
    have hle : (frobFullSet K₃ 3 1).card ≤ (@Finset.univ (K₃ ≃ₐ[ℚ] K₃) instFT).card :=
      Finset.card_le_univ _
    rw [@Finset.card_univ _ instFT, ← @Nat.card_eq_fintype_card _ instFT, hcard_gal] at hle
    exact hle
  have he_ge1 : 1 ≤ primeInertiaOrder K₃ 3 := one_le_primeInertiaOrder K₃ Nat.prime_three
  have htwo_off : 2 * (frobOffCmSet (AlgHom.id ℚ K₃) 3 1).card = primeInertiaOrder K₃ 3 := hsub.1
  have hcm_eq :
      (frobCmSet (AlgHom.id ℚ K₃) 3 1).card = (frobOffCmSet (AlgHom.id ℚ K₃) 3 1).card :=
    card_frobCmSet_eq_card_frobOffCmSet hodd3 hdiscr (AlgHom.id ℚ K₃) Nat.prime_three
      (le_rfl : 1 ≤ 1) (dvd_refl 3)
  have hcm_pos : 0 < (frobCmSet (AlgHom.id ℚ K₃) 3 1).card := by omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcm_pos
  have hσ1 : σ = 1 := AlgEquiv.ext fun x ↦ (mem_frobCmSet.mp hσ).2 x
  have hone_mem : (1 : K₃ ≃ₐ[ℚ] K₃) ∈ frobCmSet (AlgHom.id ℚ K₃) 3 1 := hσ1 ▸ hσ
  have hterm :
      ramifiedWhittakerTerm (AlgHom.id ℚ K₃) 3 1 9 (fun _ ↦ 1) =
        Real.log (3 : ℝ) * (((9 / 3 ^ 1 - 1 : ℕ)) : ℝ) :=
    ramifiedWhittakerTerm_const_cutoff hD3 hodd3 hdiscr (AlgHom.id ℚ K₃) Nat.prime_three
      (le_rfl : 1 ≤ 1) (dvd_refl 3) 9 1 (fun _ _ ↦ rfl)
  have hfull2 : (frobFullSet K₃ 3 1).card = 2 := by omega
  refine ⟨hfull2, hone_mem, ?_⟩
  rw [hterm]
  norm_num
  ring

/-- **Closed `0`-Binder Biquadratic Ground Verification on `QuadNeg3 ↪ CyclotomicField 12 ℚ`**: at
the ramified prime `p = 3`, `(frobFullSet E 3 1).card = 2` and there exists a `ℚ`-embedding `ιK` of
`QuadNeg3` into `CyclotomicField 12 ℚ` with `(frobCmSet ιK 3 1).card = 1` and
`krLocalWhittakerWeight ιK 3 1 = Real.log 3`. -/
theorem cycTwelve_ramified_three_ground :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    (frobFullSet E 3 1).card = 2 ∧
      ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
        (frobCmSet ιK 3 1).card = 1 ∧
        krLocalWhittakerWeight ιK 3 1 = Real.log (3 : ℝ) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let _instP3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₀, hpP₀⟩ := exists_primeIdeal_above_nat_prime E Nat.prime_three
  let _instOver₀ : P₀.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    liesOver_span_of_natCast_mem Nat.prime_three P₀ hpP₀
  have hram12 : P₀.asIdeal.ramificationIdx ℤ = 3 ^ 0 * (3 - 1) :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq 12 E P₀.asIdeal (k := 0) (m := 4)
      (by norm_num) (by norm_num)
  have he12 : primeInertiaOrder E 3 = 2 := by
    rw [(primeInertiaOrder_eq_ramificationIdx Nat.prime_three P₀ hpP₀).2, hram12]
    norm_num
  have hfull12 : (frobFullSet E 3 1).card = 2 :=
    (card_frobFullSet_eq_primeInertiaOrder E Nat.prime_three (le_rfl : 1 ≤ 1)).trans he12
  obtain ⟨_, ιK, hdiscr, _, _, _⟩ := cyclotomicTwelve_cmProps
  have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, Int.prime_three.squarefree.neg⟩)
  have hodd3 : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  have hsub := krLocalWhittakerWeight_eq_log_of_ramified hD3 hodd3 hdiscr ιK Nat.prime_three (le_rfl
      : 1 ≤ 1) (dvd_refl 3)
  have hcm_eq := card_frobCmSet_eq_card_frobOffCmSet hodd3 hdiscr ιK Nat.prime_three
    (le_rfl : 1 ≤ 1) (dvd_refl 3)
  have htwo_off : 2 * (frobOffCmSet ιK 3 1).card = 2 := hsub.1.trans he12
  exact ⟨hfull12, ιK, by omega, hsub.2.1⟩

private theorem unramified_cycThree_frob_zeta {q : ℕ} (hq : q.Prime) (hndvd : ¬ (q ∣ 3)) :
    let K₃ := CyclotomicField 3 ℚ
    let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
    primeInertiaOrder K₃ q = 1 ∧
      ∃ frob : K₃ ≃ₐ[ℚ] K₃,
        frob (IsCyclotomicExtension.zeta 3 ℚ K₃) = (IsCyclotomicExtension.zeta 3 ℚ K₃) ^ q ∧
        ∀ σ : K₃ ≃ₐ[ℚ] K₃, isPrimePowFrobeniusCoset K₃ q 1 σ ↔ σ = frob := by
  let K₃ := CyclotomicField 3 ℚ
  let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _instAb : IsAbelianGalois ℚ K₃ := IsCyclotomicExtension.isAbelianGalois {3} ℚ K₃
  let _instFactQ : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, hdiscr⟩ := finrank_and_discr_cyclotomicThree
  have hnot_ram : q ∉ NumberField.ramifiedPrimes K₃ := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hq, hdiscr, dvd_neg]
    exact fun hd ↦ hndvd (Int.ofNat_dvd.mp hd)
  have hunram_in : Algebra.IsUnramifiedIn (𝓞 K₃) (Ideal.span {(q : ℤ)}) := by
    by_contra hnot_unram
    exact hnot_ram (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hq, hnot_unram⟩)
  obtain ⟨P₀, hqP₀⟩ := exists_primeIdeal_above_nat_prime K₃ hq
  have hover₀ : P₀.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    liesOver_span_of_natCast_mem hq P₀ hqP₀
  let _ : P₀.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := hover₀
  let _ : Algebra.IsUnramifiedAt ℤ P₀.asIdeal := hunram_in P₀.asIdeal P₀.isPrime hover₀
  have hram1 : P₀.asIdeal.ramificationIdx ℤ = 1 :=
    Ideal.ramificationIdx_eq_one (R := ℤ) (q := P₀.asIdeal)
  have he1 : primeInertiaOrder K₃ q = 1 :=
    (primeInertiaOrder_eq_ramificationIdx hq P₀ hqP₀).2.trans hram1
  have hcard_in1 : Nat.card (P₀.asIdeal.inertia (K₃ ≃ₐ[ℚ] K₃)) = 1 :=
    (primeInertiaOrder_eq_ramificationIdx hq P₀ hqP₀).1.symm.trans he1
  have hin_bot : P₀.asIdeal.inertia (K₃ ≃ₐ[ℚ] K₃) = ⊥ := Subgroup.card_eq_one.mp hcard_in1
  obtain ⟨frob, hfrob⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := q) P₀.asIdeal
  let ζ : K₃ := IsCyclotomicExtension.zeta 3 ℚ K₃
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K₃
  let ζO : 𝓞 K₃ := ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have hζO_cube : ζO ^ 3 = 1 := Subtype.ext (by exact_mod_cast hζ.pow_eq_one)
  have hcop : Nat.Coprime q 3 := hq.coprime_iff_not_dvd.mpr hndvd
  have h3_not_mem : (3 : 𝓞 K₃) ∉ P₀.asIdeal := fun h3P ↦ by
    have hbez := congrArg (Int.cast : ℤ → 𝓞 K₃) (Nat.gcd_eq_gcd_ab q 3)
    rw [hcop.gcd_eq_one] at hbez
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbez
    have hone : (1 : 𝓞 K₃) ∈ P₀.asIdeal := by
      rw [hbez]
      exact P₀.asIdeal.add_mem (P₀.asIdeal.mul_mem_right _ hqP₀)
        (P₀.asIdeal.mul_mem_right _ h3P)
    exact P₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P₀.asIdeal hone isUnit_one)
  have hfrob_ζO := hfrob.apply_of_pow_eq_one hζO_cube h3_not_mem
  rw [Ideal.natCard_quotient_under_of_liesOver (n := q) P₀.asIdeal] at hfrob_ζO
  have hfrob_ζ : frob ζ = ζ ^ q := congrArg Subtype.val hfrob_ζO
  refine ⟨he1, frob, hfrob_ζ, fun σ ↦ ?_⟩
  rw [isPrimePowFrobeniusCoset_iff_mem_inertia hq (le_rfl : 1 ≤ 1) P₀ hqP₀ hfrob σ, pow_one,
    hin_bot, Subgroup.mem_bot, mul_inv_eq_one]

/-- **Split-Prime Ramification Hypothesis Sharpness (`p = 7 ∤ 3`)**: at the unramified split prime
`p = 7` on `CyclotomicField 3 ℚ`, `frobOffCmSet` is empty, refuting both
`2 * card = primeInertiaOrder` (`0 ≠ 1`) and `krLocalWhittakerWeight = Real.log 7` (`0 ≠ log 7`). -/
theorem not_ramified_whittaker_split_seven :
    let K₃ := CyclotomicField 3 ℚ
    let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
    (frobOffCmSet (AlgHom.id ℚ K₃) 7 1).card = 0 ∧
      2 * (frobOffCmSet (AlgHom.id ℚ K₃) 7 1).card ≠ primeInertiaOrder K₃ 7 ∧
      krLocalWhittakerWeight (AlgHom.id ℚ K₃) 7 1 ≠ Real.log (7 : ℝ) := by
  let K₃ := CyclotomicField 3 ℚ
  let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
  obtain ⟨he1, frob, hfrob_ζ, hcos_iff⟩ :=
    unramified_cycThree_frob_zeta (by norm_num : Nat.Prime 7) (by norm_num)
  let ζ : K₃ := IsCyclotomicExtension.zeta 3 ℚ K₃
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K₃
  have hζ7 : ζ ^ 7 = ζ := by
    calc ζ ^ 7 = (ζ ^ 3) ^ 2 * ζ := by ring
      _ = 1 ^ 2 * ζ := by rw [hζ.pow_eq_one]
      _ = ζ := by rw [one_pow, one_mul]
  have hfrob_fix_ζ : frob ζ = ζ := hfrob_ζ.trans hζ7
  have hfrob_mem : frob ∈ cmInflatedSubgroup (AlgHom.id ℚ K₃) := by
    rw [mem_cmInflatedSubgroup_iff]
    intro x
    let S_fix : Subalgebra ℚ K₃ :=
      { carrier := {y : K₃ | frob y = y}
        zero_mem' := map_zero frob
        one_mem' := map_one frob
        add_mem' := fun {a b} ha hb ↦ by
          change frob (a + b) = a + b
          rw [map_add, ha, hb]
        mul_mem' := fun {a b} ha hb ↦ by
          change frob (a * b) = a * b
          rw [map_mul, ha, hb]
        algebraMap_mem' := fun q ↦ frob.commutes q }
    have htop : S_fix = ⊤ := by
      have hadj : Algebra.adjoin ℚ ({ζ} : Set K₃) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
      rw [eq_top_iff, ← hadj, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hfrob_fix_ζ
    exact (htop.symm ▸ Algebra.mem_top : x ∈ S_fix)
  have hoff_empty : frobOffCmSet (AlgHom.id ℚ K₃) 7 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨hcos, hnot⟩ := mem_frobOffCmSet.mp hσ
    rw [hcos_iff σ] at hcos
    exact hnot (hcos ▸ hfrob_mem)
  have hcard0 : (frobOffCmSet (AlgHom.id ℚ K₃) 7 1).card = 0 := by
    rw [hoff_empty, Finset.card_empty]
  have hwt0 : krLocalWhittakerWeight (AlgHom.id ℚ K₃) 7 1 = 0 := by
    rw [krLocalWhittakerWeight_def, hcard0, Nat.cast_zero, mul_zero]
  have hlog7_pos : (0 : ℝ) < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨hcard0, ?_, ?_⟩
  · rw [hcard0, he1]
    norm_num
  · rw [hwt0]
    exact hlog7_pos.ne

/-- **Inert-Prime Ramification Hypothesis Sharpness (`p = 5 ∤ 3`)**: at the unramified inert prime
`p = 5` on `CyclotomicField 3 ℚ`, `2 * (frobOffCmSet).card = 2 ≠ 1 = primeInertiaOrder` and
`krLocalWhittakerWeight = 2 * Real.log 5 ≠ Real.log 5`, confirming that `p ∣ D` in `main_theorem`
is strictly necessary on both sides. -/
theorem not_ramified_whittaker_inert_five :
    let K₃ := CyclotomicField 3 ℚ
    let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
    (frobOffCmSet (AlgHom.id ℚ K₃) 5 1).card = 1 ∧
      2 * (frobOffCmSet (AlgHom.id ℚ K₃) 5 1).card ≠ primeInertiaOrder K₃ 5 ∧
      krLocalWhittakerWeight (AlgHom.id ℚ K₃) 5 1 = 2 * Real.log (5 : ℝ) := by
  let K₃ := CyclotomicField 3 ℚ
  let _instCyc : IsCyclotomicExtension {3} ℚ K₃ := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _instCM : IsCMField K₃ := NumberField.IsCMField.of_cyclotomicField 3 (by norm_num)
  obtain ⟨he1, frob, hfrob_ζ, hcos_iff⟩ :=
    unramified_cycThree_frob_zeta (by norm_num : Nat.Prime 5) (by norm_num)
  let ζ : K₃ := IsCyclotomicExtension.zeta 3 ℚ K₃
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K₃
  have hζ5 : ζ ^ 5 = ζ ^ 2 := by
    calc ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
      _ = 1 * ζ ^ 2 := by rw [hζ.pow_eq_one]
      _ = ζ ^ 2 := one_mul _
  have hfrob_not_mem : frob ∉ cmInflatedSubgroup (AlgHom.id ℚ K₃) := fun hmem ↦ by
    have hfix : frob ζ = ζ := hmem ζ
    have heq2 : ζ ^ 2 = ζ := hζ5.symm.trans (hfrob_ζ.symm.trans hfix)
    have h1 : ζ = 1 := by
      calc ζ = ζ ^ 2 * ζ ^ 2 - ζ ^ 3 * ζ + ζ := by ring
        _ = ζ * ζ ^ 2 - 1 * ζ + ζ := by rw [heq2, hζ.pow_eq_one]
        _ = ζ ^ 3 := by ring
        _ = 1 := hζ.pow_eq_one
    exact hζ.ne_one (by norm_num) h1
  let _ : DecidableEq (K₃ ≃ₐ[ℚ] K₃) := Classical.decEq _
  have hoff_eq : frobOffCmSet (AlgHom.id ℚ K₃) 5 1 = {frob} := by
    ext σ
    rw [mem_frobOffCmSet, Finset.mem_singleton, hcos_iff σ]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfrob_not_mem⟩⟩
  have hcard1 : (frobOffCmSet (AlgHom.id ℚ K₃) 5 1).card = 1 := by
    rw [hoff_eq, Finset.card_singleton]
  have hwt2 : krLocalWhittakerWeight (AlgHom.id ℚ K₃) 5 1 = 2 * Real.log (5 : ℝ) := by
    rw [krLocalWhittakerWeight_def, he1, hcard1]
    norm_num
  refine ⟨hcard1, ?_, hwt2⟩
  rw [hcard1, he1]
  norm_num

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalRamifiedWhittaker
