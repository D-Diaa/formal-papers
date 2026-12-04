/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
public import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card

/-!
# Dirichlet $S$-Unit Power Indices and Unramified Kummer Cohomology Cardinality

For any algebraic number field `F` with ring of integers `𝓞 F`, any finite set
`S : Finset (HeightOneSpectrum (𝓞 F))` of height-one primes, and any nonzero natural number `n`,
this module establishes the unconditional `$n$-th power index` of the `$S$-unit` group
`((S : Set (HeightOneSpectrum (𝓞 F))).unit F)` without assuming `HasEnoughRootsOfUnity F n`,
deduces the exact cardinality of the number-field Selmer group `F(S, n)` and of the unramified
Kummer cohomology subgroup `H¹_{ur ∉ S}(G_F, μₙ)` when `S` contains all places dividing `n`, and
evaluates these invariants explicitly over `ℚ` to exhibit strict growth under prime enlargement.

## Mathematical overview

1. **Archimedean place positivity and `$S$-unit` torsion/rank**:
   From `nrRealPlaces F + 2 * nrComplexPlaces F = Module.finrank ℚ F` and `1 ≤ Module.finrank ℚ F`,
   every number field has `1 ≤ Fintype.card (InfinitePlace F)` and hence
   `1 ≤ S.card + Fintype.card (InfinitePlace F)`. Every `n`-th root of unity `ζ ∈ rootsOfUnity n F`
   is integral over `ℤ` along with its inverse, lies in `𝓞 F` with valuation `1` at every finite
   place, and belongs to `(S : Set _).unit F`, giving canonical multiplicative isomorphisms
   `(powMonoidHom n : (S : Set _).unit F →* _).ker ≃* rootsOfUnity n F` and
   `rootsOfUnity n ((S : Set _).unit F) ≃* rootsOfUnity n F`. Combining this torsion count with
   Dirichlet's `$S$-unit` rank `S.card + Fintype.card (InfinitePlace F) - 1` yields the
   unconditional index formula
   `[U_S : U_Sⁿ] = n ^ (S.card + card(InfinitePlace F) - 1) * #μₙ(F)`.
2. **`$S$-class` group finiteness, kernel-cokernel duality, and `#F(S, n)`**:
   Via `IsDedekindDomain.integerClassGroupEquiv` and finiteness of `ClassGroup (𝓞 F)`, the
   `$S$-class` group `ClassGroup ((S : Set _).integer F)` is finite and satisfies
   `#(Cl_S(F) ⧸ Cl_S(F)ⁿ) = #Cl_S(F)[n]`, yielding the exact Selmer cardinality formula
   `#F(S, n) = #μₙ(F) * n ^ (S.card + card(InfinitePlace F) - 1) * #Cl_S(F)[n]`.
3. **Unramified Kummer Galois cohomology isomorphism and exact order**:
   When `(n : 𝓞 F) ∉ v.asIdeal` for every `v ∉ S`, the Kummer map `TauCeti.kummerMap` induces an
   explicit additive equivalence `unramifiedOutsideKummerAddEquiv` between `Additive F(S, n)` and
   `TauCeti.unramifiedOutsideKummerCohomology τ (S : Set _) n`, proving embedding-invariance in `τ`
   and the exact cardinality formula for `H¹_{ur ∉ S}(G_F, μₙ)`.
4. **Rational evaluations and arithmetic sharpness**:
   Over `F = ℚ`, `ClassGroup (𝓞 ℚ)` is trivial of cardinality `1`, `#ℚ(S, 2) = 2 ^ (S.card + 1)`,
   `#ℚ(∅, 2) = 2 < 4 = #ℚ({v}, 2)` for every prime `v`, and at the concrete primes `v₂ = (2)` and
   `v₃ = (3)` one has `#H¹_{ur ∉ {v₂}}(G_ℚ, μ₂) = 4` and `#H¹_{ur ∉ {v₂, v₃}}(G_ℚ, μ₂) = 8`.

## Main declarations

- `GaloisCohomology.KummerSelmer.one_le_card_infinitePlace`,
  `GaloisCohomology.KummerSelmer.one_le_card_add_card_infinitePlace`: unconditional positivity of
  infinite places and total `$S$-places` for any number field.
- `GaloisCohomology.KummerSelmer.kerPowSUnitsMulEquivRootsOfUnity`,
  `GaloisCohomology.KummerSelmer.sUnitsRootsOfUnityMulEquiv`,
  `GaloisCohomology.KummerSelmer.finrank_sUnits_eq`: explicit `$S$-unit` torsion isomorphisms and
  free `ℤ`-rank `S.card + Fintype.card (InfinitePlace F) - 1`.
- `GaloisCohomology.KummerSelmer.index_pow_sUnits_numberField`,
  `GaloisCohomology.KummerSelmer.natCard_sUnits_quotient_pow_numberField`,
  `GaloisCohomology.KummerSelmer.relIndex_pow_sUnits_numberField`: unconditional `$n$-th` power
  index of the `$S$-units`.
- `GaloisCohomology.KummerSelmer.finite_sClassGroup`,
  `GaloisCohomology.KummerSelmer.natCard_sClassGroup_quotient_pow_eq_ker`,
  `GaloisCohomology.KummerSelmer.natCard_selmerGroup_numberField`: `$S$-class` group finiteness,
  cokernel-kernel cardinality identity, and exact Selmer group order.
- `GaloisCohomology.KummerSelmer.unramifiedOutsideKummerAddEquiv`,
  `GaloisCohomology.KummerSelmer.unramifiedOutsideKummerCohomology_eq_of_embeddings`,
  `GaloisCohomology.KummerSelmer.natCard_unramifiedOutsideKummerCohomology`: explicit Kummer-Selmer
  cohomology isomorphism, embedding invariance, and exact order of `H¹_{ur ∉ S}(G_F, μₙ)`.
- `GaloisCohomology.KummerSelmer.subsingleton_classGroup_rat`,
  `GaloisCohomology.KummerSelmer.natCard_classGroup_rat`,
  `GaloisCohomology.KummerSelmer.natCard_selmerGroup_rat_two`,
  `GaloisCohomology.KummerSelmer.natCard_selmerGroup_rat_empty_two`,
  `GaloisCohomology.KummerSelmer.natCard_selmerGroup_rat_singleton_two`,
  `GaloisCohomology.KummerSelmer.natCard_selmerGroup_rat_empty_lt_singleton`,
  `GaloisCohomology.KummerSelmer.ratPrimeTwo`,
  `GaloisCohomology.KummerSelmer.ratPrimeThree`,
  `GaloisCohomology.KummerSelmer.natCard_unramifiedOutsideKummerCohomology_rat_primeTwo_two`,
  `GaloisCohomology.KummerSelmer.natCard_unramifiedOutsideKummerCohomology_rat_pair_two`:
  rational evaluations and strict prime-enlargement growth.

## Source correspondence

- J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., BookSurge, Ch. I §4–§5.
- J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften, vol. 323, Springer, Ch. VIII §3 and §6–§7.
-/

public section

namespace PaperLib.GaloisCohomology.KummerSelmer

open TauCeti.ContCohomology IsDedekindDomain Module NumberField NumberField.InfinitePlace
open scoped NumberField

/-! ### 1. Archimedean place positivity and unconditional `$S$-unit` power index -/

/-- Every number field has positive rational degree `1 ≤ finrank ℚ F`, together with the signature
identity `nrRealPlaces F + 2 * nrComplexPlaces F = finrank ℚ F`. -/
theorem nrRealPlaces_add_two_mul_nrComplexPlaces_eq (F : Type*) [Field F] [NumberField F] :
    nrRealPlaces F + 2 * nrComplexPlaces F = finrank ℚ F ∧ 1 ≤ finrank ℚ F := by
  refine ⟨card_add_two_mul_card_eq_rank F, ?_⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- Every number field has at least one archimedean place: `1 ≤ Fintype.card (InfinitePlace F)`,
proved directly from `nrRealPlaces F + 2 * nrComplexPlaces F = finrank ℚ F ≥ 1`. -/
theorem one_le_card_infinitePlace (F : Type*) [Field F] [NumberField F] :
    1 ≤ Fintype.card (InfinitePlace F) := by
  have hdeg := nrRealPlaces_add_two_mul_nrComplexPlaces_eq F
  have hsum := card_eq_nrRealPlaces_add_nrComplexPlaces F
  omega

/-- For every number field `F` and finite set `S` of height-one primes of `𝓞 F`, the total number
of archimedean and `S`-finite places satisfies `1 ≤ S.card + Fintype.card (InfinitePlace F)`. -/
theorem one_le_card_add_card_infinitePlace (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 ≤ S.card + Fintype.card (InfinitePlace F) := by
  have hinf := one_le_card_infinitePlace F
  omega

/-- Every `n`-th root of unity (`n ≠ 0`) in a field `F` is integral over `ℤ` and therefore lifts
to an element of the ring of integers `𝓞 F`. -/
theorem mem_ringOfIntegers_of_mem_rootsOfUnity {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {ζ : Fˣ} (hζ : ζ ∈ rootsOfUnity n F) :
    ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = (ζ : F) := by
  have hpow : (ζ : F) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n ζ).mp hζ, Units.val_one]
  have hfin : IsOfFinOrder (ζ : F) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, hpow⟩
  exact ⟨⟨(ζ : F), hfin.isIntegral⟩, rfl⟩

/-- Every `n`-th root of unity (`n ≠ 0`) in a number field `F` has `v`-adic valuation equal to `1`
at every height-one prime `v` of `𝓞 F`, because both `ζ` and `ζ⁻¹` lift to `𝓞 F`. -/
theorem valuation_eq_one_of_mem_rootsOfUnity {F : Type*} [Field F] [NumberField F] {n : ℕ}
    [NeZero n] {ζ : Fˣ} (hζ : ζ ∈ rootsOfUnity n F) (v : HeightOneSpectrum (𝓞 F)) :
    v.valuation F (ζ : F) = 1 := by
  obtain ⟨z, hz⟩ := mem_ringOfIntegers_of_mem_rootsOfUnity hζ
  obtain ⟨z_inv, hz_inv⟩ := mem_ringOfIntegers_of_mem_rootsOfUnity (inv_mem hζ)
  have hle1 : v.valuation F (algebraMap (𝓞 F) F z) ≤ 1 := v.valuation_le_one z
  have hle2 : v.valuation F (algebraMap (𝓞 F) F z_inv) ≤ 1 := v.valuation_le_one z_inv
  have hmul : v.valuation F (algebraMap (𝓞 F) F z) *
      v.valuation F (algebraMap (𝓞 F) F z_inv) = 1 := by
    rw [hz, hz_inv, ← map_mul, Units.mul_inv, map_one]
  rw [← hz]
  exact eq_one_of_one_le_mul_left hle1 hle2 hmul.ge

/-- Every `n`-th root of unity (`n ≠ 0`) of `F` belongs to the `$S$-unit` subgroup for any finite
set `S` of height-one primes of `𝓞 F`. -/
theorem mem_sUnits_of_mem_rootsOfUnity {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {n : ℕ} [NeZero n] {ζ : Fˣ}
    (hζ : ζ ∈ rootsOfUnity n F) :
    ζ ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  rw [Set.mem_unit_iff]
  intro v _
  exact valuation_eq_one_of_mem_rootsOfUnity hζ v

/-- Canonical multiplicative isomorphism between the `n`-torsion kernel of the `$S$-unit` group
`{u ∈ 𝓞_{F, S}ˣ | u ^ n = 1}` and `rootsOfUnity n F`. -/
@[expose] noncomputable def kerPowSUnitsMulEquivRootsOfUnity (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    (powMonoidHom n :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F).ker ≃*
      rootsOfUnity n F where
  toFun u := ⟨(u.1 : Fˣ), (mem_rootsOfUnity n (u.1 : Fˣ)).mpr (by
    have hu : u.1 ^ n = 1 := (MonoidHom.mem_ker.mp u.2)
    exact congrArg Subtype.val hu)⟩
  invFun ζ := ⟨⟨(ζ : Fˣ), mem_sUnits_of_mem_rootsOfUnity S ζ.2⟩, by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity n (ζ : Fˣ)).mp ζ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluating `kerPowSUnitsMulEquivRootsOfUnity` returns the underlying unit of `F`. -/
@[simp]
theorem coe_kerPowSUnitsMulEquivRootsOfUnity_apply (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (u : (powMonoidHom n :
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F).ker) :
    ((kerPowSUnitsMulEquivRootsOfUnity F S n u : rootsOfUnity n F) : Fˣ) = (u.1 : Fˣ) :=
  rfl

/-- Evaluating the inverse of `kerPowSUnitsMulEquivRootsOfUnity` embeds a root of unity into the
`$S$-unit` group. -/
@[simp]
theorem coe_kerPowSUnitsMulEquivRootsOfUnity_symm_apply (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (ζ : rootsOfUnity n F) :
    (((kerPowSUnitsMulEquivRootsOfUnity F S n).symm ζ).1 : Fˣ) = (ζ : Fˣ) :=
  rfl

/-- Canonical multiplicative isomorphism `rootsOfUnity n (𝓞_{F, S}ˣ) ≃* rootsOfUnity n F`
identifying `n`-th roots of unity in the `$S$-unit` group with `n`-th roots of unity in `F`. -/
@[expose] noncomputable def sUnitsRootsOfUnityMulEquiv (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    rootsOfUnity n ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) ≃* rootsOfUnity n F where
  toFun u :=
    ⟨(((u : ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)ˣ) :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ),
      (mem_rootsOfUnity n _).mpr (by
        have hu : (u : ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)ˣ) ^ n = 1 :=
          (mem_rootsOfUnity n _).mp u.2
        have hu' : (((u : ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)ˣ) :
            (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ^ n) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
        exact congrArg Subtype.val hu')⟩
  invFun ζ :=
    ⟨toUnits (⟨(ζ : Fˣ), mem_sUnits_of_mem_rootsOfUnity S ζ.2⟩ :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F),
      (mem_rootsOfUnity n _).mpr (by
        rw [← map_pow]
        have hpow : (⟨(ζ : Fˣ), mem_sUnits_of_mem_rootsOfUnity S ζ.2⟩ :
            (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ^ n = 1 := by
          apply Subtype.ext
          exact (mem_rootsOfUnity n (ζ : Fˣ)).mp ζ.2
        rw [hpow, map_one])⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- `sUnitsRootsOfUnityMulEquiv` preserves the underlying multiplicative element in `Fˣ`. -/
@[simp]
theorem coe_sUnitsRootsOfUnityMulEquiv_apply (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (u : rootsOfUnity n ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) :
    ((sUnitsRootsOfUnityMulEquiv F S n u : rootsOfUnity n F) : Fˣ) =
      (((u : ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)ˣ) :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) :=
  rfl

/-- The inverse of `sUnitsRootsOfUnityMulEquiv` lifts `ζ ∈ rootsOfUnity n F` to the `$S$-units`. -/
@[simp]
theorem coe_sUnitsRootsOfUnityMulEquiv_symm_apply (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] (ζ : rootsOfUnity n F) :
    ((((sUnitsRootsOfUnityMulEquiv F S n).symm ζ :
        ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)ˣ) :
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) = (ζ : Fˣ) :=
  rfl

/-- Both `rootsOfUnity n (𝓞_{F, S}ˣ)` and the `n`-th power kernel of `𝓞_{F, S}ˣ` have cardinality
equal to `Nat.card (rootsOfUnity n F)`. -/
theorem natCard_rootsOfUnity_sUnits (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) =
        Nat.card (rootsOfUnity n F) ∧
      Nat.card (powMonoidHom n :
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
            (S : Set (HeightOneSpectrum (𝓞 F))).unit F).ker =
        Nat.card (rootsOfUnity n F) :=
  ⟨Nat.card_congr (sUnitsRootsOfUnityMulEquiv F S n).toEquiv,
    Nat.card_congr (kerPowSUnitsMulEquivRootsOfUnity F S n).toEquiv⟩

/-- **Dirichlet's `$S$-unit` rank formula for finite sets of primes**: the `ℤ`-rank of the
`$S$-unit` group of a number field `F` equals `S.card + Fintype.card (InfinitePlace F) - 1`. -/
theorem finrank_sUnits_eq (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    finrank ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) =
      S.card + Fintype.card (InfinitePlace F) - 1 := by
  rw [TauCeti.finrank_sUnits_numberField F (S : Set (HeightOneSpectrum (𝓞 F)))]
  rw [NumberField.Units.rank, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hinf := one_le_card_infinitePlace F
  omega

/-- **Unconditional Dirichlet `$S$-unit` `$n$-th` power index**: for every number field `F`, finite
set `S` of height-one primes of `𝓞 F`, and nonzero `n : ℕ` (with no roots-of-unity assumption on
`F`), the index `[𝓞_{F, S}ˣ : (𝓞_{F, S}ˣ)ⁿ]` equals
`n ^ (S.card + Fintype.card (InfinitePlace F) - 1) * Nat.card (rootsOfUnity n F)`. -/
theorem index_pow_sUnits_numberField (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    (powMonoidHom n :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F).range.index =
      n ^ (S.card + Fintype.card (InfinitePlace F) - 1) * Nat.card (rootsOfUnity n F) := by
  rw [Subgroup.index_range_powMonoidHom_of_fg
    ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) n]
  rw [finrank_sUnits_eq F S, (natCard_rootsOfUnity_sUnits F S n).2]

/-- Cardinality of the `$S$-unit` `$n$-th` power quotient `𝓞_{F, S}ˣ ⧸ (𝓞_{F, S}ˣ)ⁿ` for any
number field `F` and nonzero `n : ℕ`. -/
theorem natCard_sUnits_quotient_pow_numberField (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Nat.card ((S : Set (HeightOneSpectrum (𝓞 F))).unit F ⧸
        (powMonoidHom n :
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
            (S : Set (HeightOneSpectrum (𝓞 F))).unit F).range) =
      n ^ (S.card + Fintype.card (InfinitePlace F) - 1) * Nat.card (rootsOfUnity n F) := by
  rw [← Subgroup.index_eq_card, index_pow_sUnits_numberField F S n]

/-- Unconditional relative index `[𝓞_{F, S}ˣ : 𝓞_{F, S}ˣ ∩ (Fˣ)ⁿ]` inside `Fˣ`, without assuming
`HasEnoughRootsOfUnity F n`. -/
theorem relIndex_pow_sUnits_numberField (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    (powMonoidHom n : Fˣ →* Fˣ).range.relIndex
        ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) =
      n ^ (S.card + Fintype.card (InfinitePlace F) - 1) * Nat.card (rootsOfUnity n F) := by
  rw [Subgroup.relIndex, Set.range_powMonoidHom_subgroupOf_unit,
    index_pow_sUnits_numberField F S n]

/-- When `F` contains all `n`-th roots of unity (`[HasEnoughRootsOfUnity F n]`), the unconditional
`$S$-unit` power index specializes to `n ^ (S.card + Fintype.card (InfinitePlace F))`. -/
theorem index_pow_sUnits_of_hasEnoughRootsOfUnity (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity F n] :
    (powMonoidHom n :
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F →*
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F).range.index =
      n ^ (S.card + Fintype.card (InfinitePlace F)) := by
  rw [index_pow_sUnits_numberField F S n, HasEnoughRootsOfUnity.natCard_rootsOfUnity F n,
    ← pow_succ]
  have hpos := one_le_card_add_card_infinitePlace F S
  congr 1
  omega

/-! ### 2. `$S$-class` group finiteness, cokernel-kernel duality, and `#F(S, n)` -/

/-- **Finiteness of the `$S$-class` group of a number field**: `ClassGroup (𝓞_{F, S})` is finite,
proved via `IsDedekindDomain.integerClassGroupEquiv` as a quotient of the finite group
`ClassGroup (𝓞 F)`. -/
theorem finite_sClassGroup (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
  Finite.of_equiv _
    (IsDedekindDomain.integerClassGroupEquiv F (S : Set (HeightOneSpectrum (𝓞 F)))).symm.toEquiv

/-- In any finite commutative group `G`, the quotient `G ⧸ (powMonoidHom n).range` has the same
cardinality as the `n`-torsion kernel `(powMonoidHom n).ker`. -/
private theorem natCard_quotient_pow_eq_ker_of_finite (G : Type*) [CommGroup G] [Finite G]
    (n : ℕ) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (powMonoidHom n : G →* G).ker := by
  set φ : G →* G := powMonoidHom n
  have hrange_pos : 0 < Nat.card φ.range := Nat.card_pos
  have hlag_range : Nat.card G = Nat.card (G ⧸ φ.range) * Nat.card φ.range :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range
  have hlag_ker : Nat.card G = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hiso : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have heq : Nat.card (G ⧸ φ.range) * Nat.card φ.range =
      Nat.card φ.ker * Nat.card φ.range := by
    calc
      Nat.card (G ⧸ φ.range) * Nat.card φ.range = Nat.card G := hlag_range.symm
      _ = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker := hlag_ker
      _ = Nat.card φ.range * Nat.card φ.ker := by rw [hiso]
      _ = Nat.card φ.ker * Nat.card φ.range := mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_right hrange_pos heq

/-- **Cokernel-kernel cardinality identity for the `$S$-class` group**: for every number field `F`,
finite set `S` of height-one primes of `𝓞 F`, and `n : ℕ`, `#(Cl_S(F) ⧸ Cl_S(F)ⁿ) = #Cl_S(F)[n]`. -/
theorem natCard_sClassGroup_quotient_pow_eq_ker (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Nat.card (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) ⧸
        (powMonoidHom n :
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).range) =
      Nat.card (powMonoidHom n :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
  have _ : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    finite_sClassGroup F S
  exact natCard_quotient_pow_eq_ker_of_finite
    (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) n

/-- **Exact cardinality of the number-field Selmer group `F(S, n)`**: for every number field `F`,
finite set `S` of height-one primes of `𝓞 F`, and nonzero `n : ℕ`,
`#F(S, n) = #μₙ(F) * n ^ (S.card + card(InfinitePlace F) - 1) * #Cl_S(F)[n]`. -/
theorem natCard_selmerGroup_numberField (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) =
      Nat.card (rootsOfUnity n F) *
        n ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
        Nat.card (powMonoidHom n :
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
  rw [IsDedekindDomain.selmerGroup.card_eq F (S : Set (HeightOneSpectrum (𝓞 F))) n,
    index_pow_sUnits_numberField F S n]
  ring

/-- Companion form of `natCard_selmerGroup_numberField` written in terms of the `$S$-class` group
cokernel `Cl_S(F) ⧸ Cl_S(F)ⁿ`. -/
theorem natCard_selmerGroup_numberField_eq_quotient (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) =
      Nat.card (rootsOfUnity n F) *
        n ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
        Nat.card (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) ⧸
          (powMonoidHom n :
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
              ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).range) := by
  rw [natCard_sClassGroup_quotient_pow_eq_ker F S n, natCard_selmerGroup_numberField F S n]

/-! ### 3. Kummer-Galois cohomology isomorphism and exact order of `H¹_{ur ∉ S}(G_F, μₙ)` -/

/-- Canonical family of local separable-closure embeddings
`SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)` for every height-one prime `v` of
`𝓞 F`, produced via `IsSepClosed.lift`. -/
@[expose] noncomputable def canonicalLocalEmbeddings (F : Type*) [Field F] [NumberField F] :
    ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F) :=
  fun _ ↦ IsSepClosed.lift

/-- The Kummer isomorphism on `Fˣ ⧸ (powMonoidHom n).range` maps a power class into
`unramifiedOutsideKummerCohomology τ (S : Set _) n` iff the class belongs to `selmerGroup`. -/
theorem kummerClass_mem_unramifiedOutside_iff {F : Type*} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    (q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) :
    (TauCeti.kummerIso F n (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
        (QuotientGroup.quotientMulEquivOfEq
          (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm q)).toAdd ∈
      TauCeti.unramifiedOutsideKummerCohomology τ (S : Set (HeightOneSpectrum (𝓞 F))) n ↔
      q ∈ IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n) := by
  have hSnSet : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 F))), (n : 𝓞 F) ∉ v.asIdeal := by
    intro v hv
    exact hSn v (Finset.mem_coe.not.mp hv)
  induction q using QuotientGroup.induction_on with
  | H a =>
    rw [QuotientGroup.quotientMulEquivOfEq_mk, TauCeti.kummerIso_mk]
    exact TauCeti.kummerMap_mem_unramifiedOutsideKummerCohomology_iff
      (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) hSnSet a

/-- **Explicit Kummer-Selmer cohomology isomorphism**: when `(n : 𝓞 F) ∉ v.asIdeal` for all
`v ∉ S`, the Kummer map `TauCeti.kummerMap F n (IsUnit.mk0 (n : F) ...)` induces an explicit
additive equivalence between `Additive F(S, n)` and
`TauCeti.unramifiedOutsideKummerCohomology τ (S : Set _) n`. -/
@[expose] noncomputable def unramifiedOutsideKummerAddEquiv {F : Type*} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    Additive (IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) ≃+
      TauCeti.unramifiedOutsideKummerCohomology τ (S : Set (HeightOneSpectrum (𝓞 F))) n where
  toFun x :=
    ⟨(TauCeti.kummerIso F n (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
        (QuotientGroup.quotientMulEquivOfEq
          (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm x.toMul.1)).toAdd,
      (kummerClass_mem_unramifiedOutside_iff τ S n hSn x.toMul.1).mpr x.toMul.2⟩
  invFun c :=
    Additive.ofMul
      ⟨(QuotientGroup.quotientMulEquivOfEq
          (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm).symm
          ((TauCeti.kummerIso F n
            (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))).symm
            (Multiplicative.ofAdd c.1)), by
        have hc := c.2
        have heq :
            (TauCeti.kummerIso F n
              (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
              (QuotientGroup.quotientMulEquivOfEq
                (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm
                ((QuotientGroup.quotientMulEquivOfEq
                  (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm).symm
                  ((TauCeti.kummerIso F n
                    (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))).symm
                    (Multiplicative.ofAdd c.1))))).toAdd = c.1 := by
          rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]
        rw [← heq] at hc
        exact (kummerClass_mem_unramifiedOutside_iff τ S n hSn _).mp hc⟩
  left_inv x := by
    apply Additive.toMul.injective
    apply Subtype.ext
    dsimp only
    rw [toMul_ofMul]
    dsimp only
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv c := by
    apply Subtype.ext
    dsimp only
    rw [toMul_ofMul]
    dsimp only
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_add' x y := by
    apply Subtype.ext
    dsimp only
    change (TauCeti.kummerIso F n
        (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
        (QuotientGroup.quotientMulEquivOfEq
          (TauCeti.powerSubgroup_eq_range_powMonoidHom Fˣ n).symm
          (x.toMul.1 * y.toMul.1))).toAdd = _
    rw [map_mul, map_mul, toAdd_mul]
    rfl

/-- On a Selmer class represented by `a : Fˣ`, `unramifiedOutsideKummerAddEquiv` evaluates to the
Kummer class `(TauCeti.kummerMap F n (IsUnit.mk0 (n : F) ...) a).toAdd`. -/
@[simp]
theorem coe_unramifiedOutsideKummerAddEquiv_mk {F : Type*} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    (a : Fˣ)
    (ha : (QuotientGroup.mk a : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ∈
      IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) :
    ((unramifiedOutsideKummerAddEquiv τ S n hSn
        (Additive.ofMul ⟨QuotientGroup.mk a, ha⟩) :
      TauCeti.unramifiedOutsideKummerCohomology τ (S : Set (HeightOneSpectrum (𝓞 F))) n) :
        H1 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F n)) =
      (TauCeti.kummerMap F n
        (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) a).toAdd := by
  simp only [unramifiedOutsideKummerAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, toMul_ofMul,
    QuotientGroup.quotientMulEquivOfEq_mk, TauCeti.kummerIso_mk]

/-- The inverse of `unramifiedOutsideKummerAddEquiv` maps the Kummer class of `a : Fˣ` back to the
Selmer class `QuotientGroup.mk a`. -/
theorem coe_unramifiedOutsideKummerAddEquiv_symm_kummerMap {F : Type*} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    (a : Fˣ)
    (hc : (TauCeti.kummerMap F n
        (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) a).toAdd ∈
      TauCeti.unramifiedOutsideKummerCohomology τ (S : Set (HeightOneSpectrum (𝓞 F))) n) :
    (((unramifiedOutsideKummerAddEquiv τ S n hSn).symm ⟨_, hc⟩).toMul :
        Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) =
      QuotientGroup.mk a := by
  have ha : (QuotientGroup.mk a : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) ∈
      IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n) := by
    have hSnSet : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 F))), (n : 𝓞 F) ∉ v.asIdeal := by
      intro v hv
      exact hSn v (Finset.mem_coe.not.mp hv)
    exact (TauCeti.kummerMap_mem_unramifiedOutsideKummerCohomology_iff
      (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) hSnSet a).mp hc
  have hfwd : unramifiedOutsideKummerAddEquiv τ S n hSn
      (Additive.ofMul ⟨QuotientGroup.mk a, ha⟩) = ⟨_, hc⟩ := by
    apply Subtype.ext
    exact coe_unramifiedOutsideKummerAddEquiv_mk τ S n hSn a ha
  rw [← hfwd, AddEquiv.symm_apply_apply, toMul_ofMul]

/-- **Embedding-invariance of unramified Kummer cohomology**: whenever `(n : 𝓞 F) ∉ v.asIdeal` for
all `v ∉ S`, the subgroup `TauCeti.unramifiedOutsideKummerCohomology τ (S : Set _) n` is
independent of the family `τ` of local separable-closure embeddings. -/
theorem unramifiedOutsideKummerCohomology_eq_of_embeddings {F : Type*} [Field F] [NumberField F]
    (τ₁ τ₂ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    TauCeti.unramifiedOutsideKummerCohomology τ₁ (S : Set (HeightOneSpectrum (𝓞 F))) n =
      TauCeti.unramifiedOutsideKummerCohomology τ₂ (S : Set (HeightOneSpectrum (𝓞 F))) n := by
  have hSnSet : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 F))), (n : 𝓞 F) ∉ v.asIdeal := by
    intro v hv
    exact hSn v (Finset.mem_coe.not.mp hv)
  ext c
  rw [TauCeti.mem_unramifiedOutsideKummerCohomology_iff_exists
    (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) hSnSet]
  rw [TauCeti.mem_unramifiedOutsideKummerCohomology_iff_exists
    (IsUnit.mk0 (n : F) (Nat.cast_ne_zero.mpr (NeZero.ne n))) hSnSet]

/-- **Unconditional exact cardinality of `H¹_{ur ∉ S}(G_F, μₙ)`**: for every number field `F`,
finite set `S` of height-one primes of `𝓞 F`, nonzero `n : ℕ` with `(n : 𝓞 F) ∉ v.asIdeal` for all
`v ∉ S`, and family `τ` of local separable-closure embeddings,
`#H¹_{ur ∉ S}(G_F, μₙ) = #μₙ(F) * n ^ (S.card + card(InfinitePlace F) - 1) * #Cl_S(F)[n]`. -/
theorem natCard_unramifiedOutsideKummerCohomology {F : Type*} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
        (S : Set (HeightOneSpectrum (𝓞 F))) n) =
      Nat.card (rootsOfUnity n F) *
        n ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
        Nat.card (powMonoidHom n :
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
  rw [← Nat.card_congr (unramifiedOutsideKummerAddEquiv τ S n hSn).toEquiv,
    Nat.card_congr Additive.toMul, natCard_selmerGroup_numberField F S n]

/-! ### 4. Principal `$S$-integers`, rational evaluations, and arithmetic sharpness -/

/-- When the ideal classes of `S` generate `ClassGroup (𝓞 F)`, the `$S$-class` group `Cl_S(F)` is
trivial and `#F(S, n) = #μₙ(F) * n ^ (S.card + Fintype.card (InfinitePlace F) - 1)`. -/
theorem natCard_selmerGroup_of_closure_eq_top (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hS : Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' (S : Set (HeightOneSpectrum (𝓞 F)))) = ⊤) :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := n)) =
      Nat.card (rootsOfUnity n F) * n ^ (S.card + Fintype.card (InfinitePlace F) - 1) := by
  have hsub : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    (IsDedekindDomain.subsingleton_integer_classGroup_iff F
      (S : Set (HeightOneSpectrum (𝓞 F)))).mpr hS
  have hker : Nat.card (powMonoidHom n :
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker = 1 :=
    Nat.card_unique
  rw [natCard_selmerGroup_numberField F S n, hker, mul_one]

/-- Principal `$S$-integer` specialization of `natCard_unramifiedOutsideKummerCohomology`: when `S`
generates `ClassGroup (𝓞 F)` and contains all primes dividing `n`,
`#H¹_{ur ∉ S}(G_F, μₙ) = #μₙ(F) * n ^ (S.card + Fintype.card (InfinitePlace F) - 1)`. -/
theorem natCard_unramifiedOutsideKummerCohomology_of_closure_eq_top {F : Type*} [Field F]
    [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hS : Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' (S : Set (HeightOneSpectrum (𝓞 F)))) = ⊤)
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology τ
        (S : Set (HeightOneSpectrum (𝓞 F))) n) =
      Nat.card (rootsOfUnity n F) * n ^ (S.card + Fintype.card (InfinitePlace F) - 1) := by
  rw [← Nat.card_congr (unramifiedOutsideKummerAddEquiv τ S n hSn).toEquiv,
    Nat.card_congr Additive.toMul, natCard_selmerGroup_of_closure_eq_top F S n hS]

/-- The ideal class group `ClassGroup (𝓞 ℚ)` of `ℚ` is a subsingleton because `𝓞 ℚ ≃+* ℤ` is a
principal ideal domain. -/
theorem subsingleton_classGroup_rat : Subsingleton (ClassGroup (𝓞 ℚ)) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp
    Rat.RingOfIntegers.isPrincipalIdealRing

/-- The ideal class number of `ℚ` is `1`: `Nat.card (ClassGroup (𝓞 ℚ)) = 1`. -/
theorem natCard_classGroup_rat : Nat.card (ClassGroup (𝓞 ℚ)) = 1 := by
  have _ : Subsingleton (ClassGroup (𝓞 ℚ)) := subsingleton_classGroup_rat
  exact Nat.card_unique

/-- For every finite set `S` of height-one primes of `𝓞 ℚ`, the `$S$-class` group of `ℚ` is
trivial. -/
theorem subsingleton_sClassGroup_rat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) := by
  have _ : Subsingleton (ClassGroup (𝓞 ℚ)) := subsingleton_classGroup_rat
  refine (IsDedekindDomain.subsingleton_integer_classGroup_iff ℚ
    (S : Set (HeightOneSpectrum (𝓞 ℚ)))).mpr ?_
  exact Subsingleton.elim _ _

private lemma card_infinitePlace_rat : Fintype.card (InfinitePlace ℚ) = 1 :=
  Fintype.card_unique

private lemma natCard_rootsOfUnity_two_rat : Nat.card (rootsOfUnity 2 ℚ) = 2 :=
  TauCeti.card_rootsOfUnity_two two_ne_zero

/-- **Closed-form cardinality of the rational `2`-Selmer group**: for every finite set `S` of
height-one primes of `𝓞 ℚ`, `#ℚ(S, 2) = 2 ^ (S.card + 1)`. -/
theorem natCard_selmerGroup_rat_two (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := (S : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) =
      2 ^ (S.card + 1) := by
  have _ : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) :=
    subsingleton_sClassGroup_rat S
  have hker : Nat.card (powMonoidHom 2 :
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →*
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)).ker = 1 :=
    Nat.card_unique
  rw [natCard_selmerGroup_numberField ℚ S 2, natCard_rootsOfUnity_two_rat,
    card_infinitePlace_rat, hker, mul_one, Nat.add_sub_cancel, pow_succ']

/-- **Strict monotonicity of `#ℚ(S, 2)` under strict prime enlargement**: whenever `S₁ ⊂ S₂`,
`#ℚ(S₁, 2) < #ℚ(S₂, 2)`. -/
theorem natCard_selmerGroup_rat_strictMono {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (h : S₁ ⊂ S₂) :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := (S₁ : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) <
      Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := (S₂ : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) := by
  rw [natCard_selmerGroup_rat_two S₁, natCard_selmerGroup_rat_two S₂]
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.add_lt_add_right (Finset.card_lt_card h) 1)

/-- **Evaluation of `#ℚ(∅, 2)`**: the everywhere-unramified `2`-Selmer group of `ℚ` has order `2`
(generated by `-1`). -/
theorem natCard_selmerGroup_rat_empty_two :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) = 2 := by
  have h := natCard_selmerGroup_rat_two ∅
  simpa using h

/-- **Evaluation of `#ℚ({v}, 2)`**: allowing ramification/valuation at a single height-one prime
`v` of `𝓞 ℚ` gives a `2`-Selmer group of order `4`. -/
theorem natCard_selmerGroup_rat_singleton_two (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := ({v} : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) = 4 := by
  have h := natCard_selmerGroup_rat_two {v}
  simpa using h

/-- **Arithmetic sharpness (`2 < 4`)**: adjoining any prime `v` of `𝓞 ℚ` strictly enlarges the
rational `2`-Selmer group from cardinality `2` to cardinality `4`. -/
theorem natCard_selmerGroup_rat_empty_lt_singleton (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) <
      Nat.card (IsDedekindDomain.selmerGroup
        (R := 𝓞 ℚ) (K := ℚ) (S := ({v} : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2)) := by
  rw [natCard_selmerGroup_rat_empty_two, natCard_selmerGroup_rat_singleton_two v]
  norm_num

/-! ### 5. Concrete dyadic and `3`-adic height-one primes and explicit cohomology witnesses -/

/-- The concrete dyadic height-one prime `v₂ = (2)` of `𝓞 ℚ`, transported from `⟨2, Nat.prime_two⟩`
via `Rat.HeightOneSpectrum.primesEquiv`. -/
@[expose] noncomputable def ratPrimeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)

/-- The concrete `3`-adic height-one prime `v₃ = (3)` of `𝓞 ℚ`, transported from
`⟨3, Nat.prime_three⟩` via `Rat.HeightOneSpectrum.primesEquiv`. -/
@[expose] noncomputable def ratPrimeThree : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨3, Nat.prime_three⟩ : Nat.Primes)

/-- The natural prime generator of `ratPrimeTwo` is `2`. -/
@[simp]
theorem natGenerator_ratPrimeTwo : Rat.HeightOneSpectrum.natGenerator ratPrimeTwo = 2 :=
  congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      (⟨2, Nat.prime_two⟩ : Nat.Primes))

/-- The natural prime generator of `ratPrimeThree` is `3`. -/
@[simp]
theorem natGenerator_ratPrimeThree : Rat.HeightOneSpectrum.natGenerator ratPrimeThree = 3 :=
  congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      (⟨3, Nat.prime_three⟩ : Nat.Primes))

/-- The absolute norm of `ratPrimeTwo.asIdeal` is `2`. -/
theorem absNorm_ratPrimeTwo : Ideal.absNorm ratPrimeTwo.asIdeal = 2 :=
  (Rat.HeightOneSpectrum.absNorm_asIdeal ratPrimeTwo).trans natGenerator_ratPrimeTwo

/-- The absolute norm of `ratPrimeThree.asIdeal` is `3`. -/
theorem absNorm_ratPrimeThree : Ideal.absNorm ratPrimeThree.asIdeal = 3 :=
  (Rat.HeightOneSpectrum.absNorm_asIdeal ratPrimeThree).trans natGenerator_ratPrimeThree

/-- The dyadic and `3`-adic height-one primes of `𝓞 ℚ` are distinct. -/
theorem ratPrimeTwo_ne_ratPrimeThree : ratPrimeTwo ≠ ratPrimeThree := by
  intro h
  have hnorm := congrArg (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal) h
  rw [absNorm_ratPrimeTwo, absNorm_ratPrimeThree] at hnorm
  omega

/-- A height-one prime `v` of `𝓞 ℚ` contains `(2 : 𝓞 ℚ)` if and only if `v = ratPrimeTwo`. -/
theorem two_mem_asIdeal_iff_eq_ratPrimeTwo (v : HeightOneSpectrum (𝓞 ℚ)) :
    (2 : 𝓞 ℚ) ∈ v.asIdeal ↔ v = ratPrimeTwo := by
  rw [show (2 : 𝓞 ℚ) = ((2 : ℕ) : 𝓞 ℚ) from rfl,
    Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
    Rat.HeightOneSpectrum.absNorm_asIdeal]
  have hp : (Rat.HeightOneSpectrum.natGenerator v).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).2
  have hgen2 : Rat.HeightOneSpectrum.natGenerator ratPrimeTwo = 2 := by
    rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, absNorm_ratPrimeTwo]
  rw [Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    change Rat.HeightOneSpectrum.natGenerator v = Rat.HeightOneSpectrum.natGenerator ratPrimeTwo
    rw [hgen2]
    exact h.symm
  · subst h
    exact hgen2.symm

/-- Every height-one prime `v ∉ ({ratPrimeTwo} : Finset _)` of `𝓞 ℚ` avoids `(2 : 𝓞 ℚ)`. -/
theorem two_notMem_asIdeal_of_notMem_singleton_ratPrimeTwo (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ ({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
    (2 : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [two_mem_asIdeal_iff_eq_ratPrimeTwo]
  exact Finset.notMem_singleton.mp hv

/-- Concrete evaluation #1 of `sUnitsRootsOfUnityMulEquiv` and `kerPowSUnitsMulEquivRootsOfUnity`
at `S = {ratPrimeTwo}` and `n = 2`: both torsion groups have cardinality `2`. -/
theorem natCard_sUnits_torsion_rat_primeTwo_two :
    Nat.card (rootsOfUnity 2 ((({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ)) = 2 ∧
      Nat.card (powMonoidHom 2 :
        (({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ →* _).ker = 2 := by
  rw [Nat.card_congr (sUnitsRootsOfUnityMulEquiv ℚ {ratPrimeTwo} 2).toEquiv,
    Nat.card_congr (kerPowSUnitsMulEquivRootsOfUnity ℚ {ratPrimeTwo} 2).toEquiv,
    natCard_rootsOfUnity_two_rat]
  exact ⟨rfl, rfl⟩

/-- Concrete evaluation #2 of `sUnitsRootsOfUnityMulEquiv` and `kerPowSUnitsMulEquivRootsOfUnity`
at `S = {ratPrimeThree}` and `n = 2`: both torsion groups have cardinality `2`. -/
theorem natCard_sUnits_torsion_rat_primeThree_two :
    Nat.card (rootsOfUnity 2 ((({ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ)) = 2 ∧
      Nat.card (powMonoidHom 2 :
        (({ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ →* _).ker = 2 := by
  rw [Nat.card_congr (sUnitsRootsOfUnityMulEquiv ℚ {ratPrimeThree} 2).toEquiv,
    Nat.card_congr (kerPowSUnitsMulEquivRootsOfUnity ℚ {ratPrimeThree} 2).toEquiv,
    natCard_rootsOfUnity_two_rat]
  exact ⟨rfl, rfl⟩

/-- Unconditional cardinality of `unramifiedOutsideKummerCohomology` at `canonicalLocalEmbeddings F`
for any number field `F`. -/
theorem natCard_unramifiedOutsideKummerCohomology_canonical (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings F)
        (S : Set (HeightOneSpectrum (𝓞 F))) n) =
      Nat.card (rootsOfUnity n F) *
        n ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
        Nat.card (powMonoidHom n :
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
            ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker :=
  natCard_unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings F) S n hSn

/-- **Exact order of dyadic-unramified quadratic cohomology over `ℚ`**: evaluated at
`canonicalLocalEmbeddings ℚ` (and by `unramifiedOutsideKummerCohomology_eq_of_embeddings`, for any
family of local embeddings), `#H¹_{ur ∉ {v₂}}(G_ℚ, μ₂) = 4`. -/
theorem natCard_unramifiedOutsideKummerCohomology_rat_primeTwo_two :
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
        ({ratPrimeTwo} : Set (HeightOneSpectrum (𝓞 ℚ))) 2) = 4 := by
  have hcoe : (({ratPrimeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))) = {ratPrimeTwo} :=
    Finset.coe_singleton ratPrimeTwo
  rw [← hcoe,
    ← Nat.card_congr
      (unramifiedOutsideKummerAddEquiv (canonicalLocalEmbeddings ℚ) {ratPrimeTwo} 2
        two_notMem_asIdeal_of_notMem_singleton_ratPrimeTwo).toEquiv,
    Nat.card_congr Additive.toMul, natCard_selmerGroup_rat_two {ratPrimeTwo}]
  norm_num

/-- **Exact order of `{v₂, v₃}`-unramified quadratic cohomology over `ℚ`**: at the pair of concrete
primes `{ratPrimeTwo, ratPrimeThree}`, `#H¹_{ur ∉ {v₂, v₃}}(G_ℚ, μ₂) = 8`. -/
theorem natCard_unramifiedOutsideKummerCohomology_rat_pair_two :
    Nat.card (TauCeti.unramifiedOutsideKummerCohomology (canonicalLocalEmbeddings ℚ)
        ({ratPrimeTwo, ratPrimeThree} : Set (HeightOneSpectrum (𝓞 ℚ))) 2) = 8 := by
  classical
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {ratPrimeTwo, ratPrimeThree}
  have hS_coe : (S : Set (HeightOneSpectrum (𝓞 ℚ))) = {ratPrimeTwo, ratPrimeThree} := by
    simp [S]
  have hSn : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S → (2 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro v hv
    rw [two_mem_asIdeal_iff_eq_ratPrimeTwo]
    intro hv2
    exact hv (by simp [S, hv2])
  rw [← hS_coe,
    ← Nat.card_congr
      (unramifiedOutsideKummerAddEquiv (canonicalLocalEmbeddings ℚ) S 2 hSn).toEquiv,
    Nat.card_congr Additive.toMul,
    natCard_selmerGroup_rat_two S,
    Finset.card_pair ratPrimeTwo_ne_ratPrimeThree]
  norm_num

end PaperLib.GaloisCohomology.KummerSelmer

end
