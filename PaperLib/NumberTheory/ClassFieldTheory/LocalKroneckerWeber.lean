/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.LocalField.Norm.Open
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.NumberTheory.LocalField.UnitsDecomposition

/-!
# The Local Kronecker–Weber Theorem over `ℚ_[p]`

This module proves the local Kronecker–Weber theorem over `ℚ_[p]` via finite local class field
theory: every finite abelian Galois extension `L / ℚ_[p]` inside an algebraically closed extension
`Ω / ℚ_[p]` is contained in `F(ζ_{p^r})` for some finite unramified extension `F / ℚ_[p]` and
`r : ℕ`, and equivalently in a cyclotomic extension `ℚ_[p](ζ_n)` for some `n ≥ 1`. As a
consequence, the maximal abelian extension `(ℚ_[p])^{ab}` inside `Ω` equals both the union of all
cyclotomic extensions `ℚ_[p](μ_∞(Ω))` and `ℚ_[p]^{unr}(μ_{p^∞}(Ω))`, and every abstract finite
abelian Galois extension of `ℚ_[p]` embeds over `ℚ_[p]` into `ℚ_[p](ζ_n)` and into `F(ζ_{p^r})`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

All declarations below are in `namespace PaperLib.NumberTheory.ClassFieldTheory`:

* `mem_unitFiltration_padic_iff_unitsToZModPow_eq_one`,
  `mem_unitFiltration_padic_iff_norm_sub_one_le`, `unitFiltration_padic_two_one_eq_zero`:
  characterizations of `TauCeti.unitFiltration ℚ_[p] r` on `ℚ_[p]ˣ`.
* `exists_zpowers_sup_unitFiltration_le_of_isOpen_of_finiteIndex`:
  every open finite-index subgroup `N ≤ ℚ_[p]ˣ` contains `⟨p ^ [ℚ_[p]ˣ : N]⟩ · U(ℚ_[p], r)` for
  some `r`.
* `unramifiedExtension_sup_cyclotomic_eq`, `unramified_intermediateField_sup_cyclotomic_eq`, and
  `cyclotomic_le_unramifiedExtension_sup_cyclotomic`:
  correspondence between `F(ζ_{p^r})` and cyclotomic extensions `ℚ_[p](ζ_n)`.
* `isOpen_and_index_normGroup_padic`, `isAbelianGalois_and_normGroup_unramifiedExtension`,
  `finrank_and_norm_cyclotomic_padic_prime_pow`, `padic_principal_unit_pow_le`,
  `isAbelianGalois_cyclotomic_prime_pow_padic`, `normGroup_cyclotomic_prime_pow_padic`, and
  `isAbelianGalois_and_normGroup_unramifiedExtension_sup_cyclotomic`:
  norm subgroups of unramified extensions, `p`-power cyclotomic extensions, and `F_f(ζ_{p^r})`.
* `le_iff_normGroup_le`: norm-subgroup inclusion criterion.
* `exists_le_unramifiedExtension_sup_cyclotomic`, `exists_le_cyclotomic_of_isAbelianGalois`, and
  `tfae_finiteDimensional_isAbelianGalois_padic`:
  the Local Kronecker–Weber Theorem over `ℚ_[p]`.
* `maximalAbelianExtension_padic_eq_adjoin_rootsOfUnity` and
  `maximalAbelianExtension_padic_eq_maximalUnramifiedExtension_sup_adjoin`:
  descriptions of the maximal abelian extension `ℚ_[p]^{ab}`.
* `exists_nonempty_algHom_cyclotomic` and `exists_unramified_nonempty_algHom_cyclotomic`:
  abstract embedding forms of the Local Kronecker–Weber Theorem.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer-Verlag, New York, 1979,
  Chapter XIV (DOI: 10.1007/978-1-4757-5673-9).
* M. Hazewinkel, *Local class field theory is easy*, Advances in Mathematics 18 (1975), 148–181
  (DOI: 10.1016/0001-8708(75)90156-5).
-/

public section

namespace PaperLib.NumberTheory.ClassFieldTheory

noncomputable section

open Polynomial ValuativeRel IsNonarchimedeanLocalField TauCeti TauCeti.ClassFieldTheory
open scoped Pointwise

private lemma isUniformizer_natCast_unit (p : ℕ) [hp : Fact p.Prime] :
    IsUniformizer ℚ_[p]
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) :=
  TauCeti.Padic.isUniformizer_natCast_self p

private lemma normalizedValuation_natCast_unit (p : ℕ) [hp : Fact p.Prime] :
    normalizedValuation ℚ_[p]
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) = Multiplicative.ofAdd 1 :=
  (TauCeti.isUniformizer_def _).mp (isUniformizer_natCast_unit p)

private lemma exists_lift_absoluteGaloisGroup {K : Type*} [Field K]
    (g : Field.absoluteGaloisGroupAbelianization K) :
    ∃ σ : Field.absoluteGaloisGroup K, (σ : Field.absoluteGaloisGroupAbelianization K) = g :=
  QuotientGroup.mk_surjective g

/-! ### Unit filtrations of `ℚ_[p]ˣ` and open finite-index subgroups -/

section UnitFiltration

variable {p : ℕ} [hp : Fact p.Prime]

private lemma mem_maximalIdeal_padic_pow_iff_dvd (y : 𝒪[ℚ_[p]]) (r : ℕ) :
    y ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] ^ r ↔
      (p : ℤ_[p]) ^ r ∣ Padic.integerRingEquiv p y := by
  have hpi : IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] = Ideal.span {(p : 𝒪[ℚ_[p]])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : 𝒪[ℚ_[p]])).mp
      (TauCeti.Padic.irreducible_natCast_self p)
  rw [hpi, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨Padic.integerRingEquiv p q, ?_⟩
    have hq' := congrArg (Padic.integerRingEquiv p) hq
    simpa [map_mul, map_pow, map_natCast] using hq'
  · rintro ⟨q, hq⟩
    refine ⟨(Padic.integerRingEquiv p).symm q, ?_⟩
    apply (Padic.integerRingEquiv p).injective
    simpa [map_mul, map_pow, map_natCast] using hq

/-- **Congruence characterization of the unit filtration of `ℚ_[p]ˣ`**: an element `x : ℚ_[p]ˣ`
lies in `U(ℚ_[p], r)` if and only if it is a `p`-adic unit `u : ℤ_[p]ˣ` whose image in
`(ZMod (p ^ r))ˣ` is `1` (equivalently `u ≡ 1 (mod p ^ r ℤ_[p])`). -/
theorem mem_unitFiltration_padic_iff_unitsToZModPow_eq_one (r : ℕ) (x : ℚ_[p]ˣ) :
    x ∈ unitFiltration ℚ_[p] r ↔
      ∃ u : ℤ_[p]ˣ, (u : ℚ_[p]) = x ∧ PadicInt.unitsToZModPow r u = 1 := by
  rw [mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨u, hu, hux⟩
    let u' : ℤ_[p]ˣ := Units.map (Padic.integerRingEquiv p).toMonoidHom u
    refine ⟨u', ?_, ?_⟩
    · simpa [u'] using hux
    · refine Units.ext ?_
      simp only [PadicInt.coe_unitsToZModPow_apply, Units.val_one]
      rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow r), ← map_sub,
        PadicInt.toZModPow_eq_zero_iff_dvd]
      have hu' : (u' : ℤ_[p]) - 1 = Padic.integerRingEquiv p ((u : 𝒪[ℚ_[p]]) - 1) := by
        simp [u']
      rw [hu']
      exact (mem_maximalIdeal_padic_pow_iff_dvd ((u : 𝒪[ℚ_[p]]) - 1) r).mp hu
  · rintro ⟨u, hux, hu⟩
    let u₀ : 𝒪[ℚ_[p]]ˣ := Units.map (Padic.integerRingEquiv p).symm.toMonoidHom u
    refine ⟨u₀, ?_, ?_⟩
    · rw [mem_maximalIdeal_padic_pow_iff_dvd]
      have hu0 : Padic.integerRingEquiv p ((u₀ : 𝒪[ℚ_[p]]) - 1) = (u : ℤ_[p]) - 1 := by
        simp [u₀]
      rw [hu0, ← PadicInt.toZModPow_eq_zero_iff_dvd, map_sub, map_one,
        ← PadicInt.coe_unitsToZModPow_apply, hu, Units.val_one, sub_self]
    · simpa [u₀] using hux

/-- **Norm-ball characterization of positive-depth unit filtration steps in `ℚ_[p]ˣ`**: for
`r ≥ 1`, `x ∈ U(ℚ_[p], r)` if and only if `‖(x : ℚ_[p]) - 1‖ ≤ p ^ (-r)`. -/
theorem mem_unitFiltration_padic_iff_norm_sub_one_le {r : ℕ} (hr : r ≠ 0) (x : ℚ_[p]ˣ) :
    x ∈ unitFiltration ℚ_[p] r ↔ ‖(x : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
  rw [mem_unitFiltration_iff_valuation_sub_one_le hr (TauCeti.Padic.irreducible_natCast_self p),
    Padic.valuation_le_valuation_natCast_pow_iff]

/-- For `p = 2`, every `2`-adic unit satisfies `u ≡ 1 (mod 2 ℤ_[2])`, so
`U(ℚ_[2], 1) = U(ℚ_[2], 0)`. -/
theorem unitFiltration_padic_two_one_eq_zero :
    unitFiltration ℚ_[2] 1 = unitFiltration ℚ_[2] 0 :=
  (unitFiltration_one_eq_unitFiltration_zero_iff (K := ℚ_[2])).mpr (by
    rw [Padic.natCard_residueField])

/-- **Lemma 1 (Open finite-index subgroups of `ℚ_[p]ˣ`)**: every open subgroup `N ≤ ℚ_[p]ˣ` of
finite index contains `⟨p ^ [ℚ_[p]ˣ : N]⟩ · U(ℚ_[p], r)` for some `r : ℕ` (with
`1 ≤ [ℚ_[p]ˣ : N]`). -/
theorem exists_zpowers_sup_unitFiltration_le_of_isOpen_of_finiteIndex
    (N : Subgroup ℚ_[p]ˣ) (hNopen : IsOpen (N : Set ℚ_[p]ˣ)) [N.FiniteIndex] :
    ∃ r : ℕ,
      1 ≤ N.index ∧
        Subgroup.zpowers
            ((Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ N.index) ⊔
          unitFiltration ℚ_[p] r ≤ N := by
  have hnhds : (N : Set ℚ_[p]ˣ) ∈ nhds (1 : ℚ_[p]ˣ) := hNopen.mem_nhds N.one_mem
  obtain ⟨r, -, hr⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hnhds
  refine ⟨r, Subgroup.index_pos, sup_le ?_ hr⟩
  rw [Subgroup.zpowers_le]
  exact Subgroup.pow_index_mem N (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))

end UnitFiltration

/-! ### Equivalence of `F(ζ_{p^r})` and cyclotomic extensions `ℚ_[p](ζ_n)` -/

section CyclotomicEquiv

variable {p : ℕ} [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]

private lemma adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one {n : ℕ} (hn : n ≠ 0) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n) :
    IntermediateField.adjoin ℚ_[p] {ζ} =
      IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ n = 1} := by
  have _ : NeZero n := ⟨hn⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x rfl
    exact IntermediateField.subset_adjoin _ _ hζ.pow_eq_one
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (hz : z ^ n = 1)
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ) k

private lemma adjoin_isPrimitiveRoot_eq_of_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) {ζ₁ ζ₂ : Ω}
    (hζ₁ : IsPrimitiveRoot ζ₁ n) (hζ₂ : IsPrimitiveRoot ζ₂ n) :
    IntermediateField.adjoin ℚ_[p] {ζ₁} = IntermediateField.adjoin ℚ_[p] {ζ₂} := by
  rw [adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one hn hζ₁,
    adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one hn hζ₂]

/-- **Proposition 1 (1a)**: for `f ≥ 1`, `r : ℕ`, `F = unramifiedExtension ℚ_[p] Ω f`, `ζ` a
primitive `p ^ r`-th root of unity, and `ζn` a primitive `(p ^ f - 1) * p ^ r`-th root of unity in
an algebraically closed extension `Ω / ℚ_[p]`, `F(ζ) = ℚ_[p](ζn)`. -/
theorem unramifiedExtension_sup_cyclotomic_eq [IsAlgClosed Ω] {f : ℕ} (hf : 1 ≤ f) (r : ℕ)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r))
    {ζn : Ω} (hζn : IsPrimitiveRoot ζn ((p ^ f - 1) * p ^ r)) :
    unramifiedExtension ℚ_[p] Ω f ⊔ IntermediateField.adjoin ℚ_[p] {ζ} =
      IntermediateField.adjoin ℚ_[p] {ζn} := by
  have hf0 : f ≠ 0 := by omega
  have hpf1 : p ^ f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf0 hp.out.one_lt)
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
  have hn0 : (p ^ f - 1) * p ^ r ≠ 0 := mul_ne_zero hpf1 hpr0
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have _ : NeZero ((p ^ f - 1 : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hpf1⟩
  obtain ⟨α, hα⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ f - 1)
  have hα' : IsPrimitiveRoot α (Nat.card 𝓀[ℚ_[p]] ^ f - 1) := by
    simpa [Padic.natCard_residueField] using hα
  have hFunr : unramifiedExtension ℚ_[p] Ω f = IntermediateField.adjoin ℚ_[p] {α} :=
    unramifiedExtension_eq_adjoin_simple hf0 hα'
  have hcop : Nat.Coprime (p ^ f - 1) (p ^ r) := by
    rw [Nat.coprime_comm]
    refine (hp.out.coprime_iff_not_dvd.mpr ?_).pow_left r
    intro hdvd
    have h1 : p ∣ p ^ f := dvd_pow_self p hf0
    have hsub := Nat.dvd_sub h1 hdvd
    rw [Nat.sub_sub_self (Nat.one_le_pow f p hp.out.pos)] at hsub
    exact hp.out.not_dvd_one hsub
  have hmul : IsPrimitiveRoot (α * ζ) ((p ^ f - 1) * p ^ r) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, ?_⟩
    · calc (α * ζ) ^ ((p ^ f - 1) * p ^ r)
          = (α ^ (p ^ f - 1)) ^ (p ^ r) * (ζ ^ (p ^ r)) ^ (p ^ f - 1) := by
            rw [mul_pow, pow_mul, pow_mul']
        _ = 1 := by rw [hα.pow_eq_one, hζ.pow_eq_one, one_pow, one_pow, mul_one]
    · intro k hk
      have hαk : α ^ (k * p ^ r) = 1 := by
        calc α ^ (k * p ^ r) = (α * ζ) ^ (k * p ^ r) := by
              rw [mul_pow, pow_mul' ζ k (p ^ r), hζ.pow_eq_one, one_pow, mul_one]
          _ = 1 := by rw [pow_mul, hk, one_pow]
      have hζk : ζ ^ (k * (p ^ f - 1)) = 1 := by
        calc ζ ^ (k * (p ^ f - 1)) = (α * ζ) ^ (k * (p ^ f - 1)) := by
              rw [mul_pow, pow_mul' α k (p ^ f - 1), hα.pow_eq_one, one_pow, one_mul]
          _ = 1 := by rw [pow_mul, hk, one_pow]
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hcop.dvd_of_dvd_mul_right (hα.dvd_of_pow_eq_one _ hαk))
        (hcop.symm.dvd_of_dvd_mul_right (hζ.dvd_of_pow_eq_one _ hζk))
  rw [hFunr, ← adjoin_isPrimitiveRoot_eq_of_isPrimitiveRoot hn0 hmul hζn]
  let a := Nat.gcdA (p ^ f - 1) (p ^ r)
  let b := Nat.gcdB (p ^ f - 1) (p ^ r)
  have hab : a * (p ^ f - 1 : ℤ) + b * (p ^ r : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab (p ^ f - 1) (p ^ r)
    simp only [hcop.gcd_eq_one, Nat.cast_one, Nat.cast_sub (Nat.one_le_pow f p hp.out.pos),
      Nat.cast_pow] at hg
    dsimp only [a, b]
    linarith
  have hpf_cast : ((p ^ f - 1 : ℕ) : ℤ) = (p : ℤ) ^ f - 1 := by
    simp [Nat.cast_sub (Nat.one_le_pow f p hp.out.pos)]
  have hpr_cast : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := by push_cast; rfl
  apply le_antisymm
  · refine sup_le ?_ ?_ <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    · have hαz : α = (α * ζ) ^ (b * (p ^ r : ℤ)) := by
        have h1 : (1 : ℤ) = (p ^ f - 1 : ℤ) * a + (p ^ r : ℤ) * b := by linarith [hab]
        calc α = α ^ (1 : ℤ) := (zpow_one α).symm
          _ = α ^ ((p ^ f - 1 : ℤ) * a + (p ^ r : ℤ) * b) := by rw [← h1]
          _ = (α ^ (p ^ f - 1 : ℤ)) ^ a * α ^ ((p ^ r : ℤ) * b) := by
              rw [zpow_add₀ (hα.ne_zero hpf1), zpow_mul]
          _ = α ^ (b * (p ^ r : ℤ)) * (ζ ^ (p ^ r : ℤ)) ^ b := by
              rw [← hpf_cast, zpow_natCast, hα.pow_eq_one, one_zpow, one_mul,
                mul_comm (p ^ r : ℤ) b, ← hpr_cast, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
          _ = (α * ζ) ^ (b * (p ^ r : ℤ)) := by
              rw [mul_zpow, mul_comm b (p ^ r : ℤ), zpow_mul ζ, mul_comm (p ^ r : ℤ) b]
      have hmem := zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] (α * ζ))
        (b * (p ^ r : ℤ))
      rwa [← hαz] at hmem
    · have hζz : ζ = (α * ζ) ^ (a * (p ^ f - 1 : ℤ)) := by
        have h1 : (1 : ℤ) = (p ^ f - 1 : ℤ) * a + (p ^ r : ℤ) * b := by linarith [hab]
        calc ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
          _ = ζ ^ ((p ^ f - 1 : ℤ) * a + (p ^ r : ℤ) * b) := by rw [← h1]
          _ = ζ ^ (a * (p ^ f - 1 : ℤ)) * (ζ ^ (p ^ r : ℤ)) ^ b := by
              rw [zpow_add₀ (hζ.ne_zero hpr0), zpow_mul ζ (p ^ r : ℤ) b,
                mul_comm (p ^ f - 1 : ℤ) a]
          _ = (α ^ (p ^ f - 1 : ℤ)) ^ a * ζ ^ (a * (p ^ f - 1 : ℤ)) := by
              rw [← hpr_cast, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one,
                ← hpf_cast, zpow_natCast, hα.pow_eq_one, one_zpow, one_mul]
          _ = (α * ζ) ^ (a * (p ^ f - 1 : ℤ)) := by
              rw [mul_zpow, mul_comm a (p ^ f - 1 : ℤ), zpow_mul α]
      have hmem := zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] (α * ζ))
        (a * (p ^ f - 1 : ℤ))
      rwa [← hζz] at hmem
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact mul_mem
      ((le_sup_left : IntermediateField.adjoin ℚ_[p] {α} ≤
          IntermediateField.adjoin ℚ_[p] {α} ⊔ IntermediateField.adjoin ℚ_[p] {ζ})
        (IntermediateField.mem_adjoin_simple_self ℚ_[p] α))
      ((le_sup_right : IntermediateField.adjoin ℚ_[p] {ζ} ≤
          IntermediateField.adjoin ℚ_[p] {α} ⊔ IntermediateField.adjoin ℚ_[p] {ζ})
        (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ))

/-- **Proposition 1 (1b)**: the same equality `F(ζ_{p^r}) = ℚ_[p](ζ_n)` holds for any finite
unramified intermediate field `F ⊆ Ω` over `ℚ_[p]`, with `n = (p ^ [F : ℚ_[p]] - 1) * p ^ r`. -/
theorem unramified_intermediateField_sup_cyclotomic_eq [IsAlgClosed Ω]
    (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeExtension ℚ_[p] F] [IsUnramified ℚ_[p] F]
    (r : ℕ) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r))
    {ζn : Ω} (hζn : IsPrimitiveRoot ζn ((p ^ Module.finrank ℚ_[p] F - 1) * p ^ r)) :
    F ⊔ IntermediateField.adjoin ℚ_[p] {ζ} = IntermediateField.adjoin ℚ_[p] {ζn} := by
  have hF : F = unramifiedExtension ℚ_[p] Ω (Module.finrank ℚ_[p] F) :=
    IntermediateField.eq_unramifiedExtension_finrank F
  have hfpos : 1 ≤ Module.finrank ℚ_[p] F := Module.finrank_pos
  rw [hF]
  exact unramifiedExtension_sup_cyclotomic_eq hfpos r hζ hζn

/-- **Proposition 1 (2)**: for every `n ≥ 1`, writing `n = p ^ r * m` with `r = padicValNat p n`
and `m = n / p ^ r`, and setting `f = m.totient ≥ 1`, any `n`-th cyclotomic extension `ℚ_[p](ζn)`
lies in `F_f(ζp)` for a primitive `p ^ r`-th root of unity `ζp`. -/
theorem cyclotomic_le_unramifiedExtension_sup_cyclotomic {n : ℕ} (hn : 1 ≤ n)
    {ζn : Ω} (hζn : IsPrimitiveRoot ζn n)
    {ζp : Ω} (hζp : IsPrimitiveRoot ζp (p ^ padicValNat p n)) :
    IntermediateField.adjoin ℚ_[p] {ζn} ≤
      unramifiedExtension ℚ_[p] Ω (n / p ^ padicValNat p n).totient ⊔
        IntermediateField.adjoin ℚ_[p] {ζp} := by
  set r := padicValNat p n
  set m := n / p ^ r
  have hn0 : n ≠ 0 := by omega
  have hdvd : p ^ r ∣ n := by
    rw [show r = multiplicity p n from Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  have hnm : n = m * p ^ r := (Nat.div_mul_cancel hdvd).symm
  have hm0 : m ≠ 0 := fun h ↦ hn0 (by rw [hnm, h, zero_mul])
  have hpndvd : ¬ p ∣ m := by
    rintro ⟨k, hk⟩
    apply pow_succ_multiplicity_not_dvd hn0 (p := p)
    rw [← Nat.padicValNat_def]
    refine ⟨k, ?_⟩
    calc n = m * p ^ r := hnm
      _ = (p * k) * p ^ r := by rw [hk]
      _ = p ^ (padicValNat p n + 1) * k := by rw [pow_succ']; ring
  have hcop : Nat.Coprime m (p ^ r) :=
    (hp.out.coprime_iff_not_dvd.mpr hpndvd).symm.pow_right r
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hf_ne : m.totient ≠ 0 := (Nat.totient_pos.mpr hm_pos).ne'
  have hm_dvd : m ∣ p ^ m.totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).mp (Nat.ModEq.pow_totient
      (hp.out.coprime_iff_not_dvd.mpr hpndvd)).symm
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  let a := Nat.gcdA m (p ^ r)
  let b := Nat.gcdB m (p ^ r)
  have hab : a * (m : ℤ) + b * (p ^ r : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab m (p ^ r)
    rw [hcop.gcd_eq_one, Nat.cast_one, Nat.cast_pow] at hg
    dsimp only [a, b]
    linarith
  have hpart1 : ζn ^ m ∈ unramifiedExtension ℚ_[p] Ω m.totient ⊔
      IntermediateField.adjoin ℚ_[p] {ζp} := by
    refine (le_sup_right : IntermediateField.adjoin ℚ_[p] {ζp} ≤
      unramifiedExtension ℚ_[p] Ω m.totient ⊔ IntermediateField.adjoin ℚ_[p] {ζp}) ?_
    rw [adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one (pow_ne_zero r hp.out.ne_zero) hζp]
    refine IntermediateField.subset_adjoin _ _ ?_
    change (ζn ^ m) ^ p ^ r = 1
    rw [← pow_mul, ← hnm, hζn.pow_eq_one]
  have hpart2 : ζn ^ p ^ r ∈ unramifiedExtension ℚ_[p] Ω m.totient ⊔
      IntermediateField.adjoin ℚ_[p] {ζp} := by
    refine (le_sup_left : unramifiedExtension ℚ_[p] Ω m.totient ≤
      unramifiedExtension ℚ_[p] Ω m.totient ⊔ IntermediateField.adjoin ℚ_[p] {ζp}) ?_
    rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one (K := ℚ_[p]) hf_ne,
      Padic.natCard_residueField]
    refine IntermediateField.subset_adjoin _ _ ?_
    change (ζn ^ p ^ r) ^ (p ^ m.totient - 1) = 1
    obtain ⟨k, hk⟩ := hm_dvd
    have hmulpow : p ^ r * (p ^ m.totient - 1) = n * k := by
      rw [hk, hnm]
      ring
    rw [← pow_mul, hmulpow, pow_mul, hζn.pow_eq_one, one_pow]
  have hdecomp : ζn = (ζn ^ m) ^ a * (ζn ^ p ^ r) ^ b := by
    have hpr_cast : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := by push_cast; rfl
    have h1 : (1 : ℤ) = (m : ℤ) * a + (p ^ r : ℤ) * b := by linarith [hab]
    calc ζn = ζn ^ (1 : ℤ) := (zpow_one ζn).symm
      _ = ζn ^ ((m : ℤ) * a + (p ^ r : ℤ) * b) := by rw [← h1]
      _ = (ζn ^ (m : ℤ)) ^ a * (ζn ^ (p ^ r : ℤ)) ^ b := by
          rw [zpow_add₀ (hζn.ne_zero hn0), zpow_mul, zpow_mul]
      _ = (ζn ^ m) ^ a * (ζn ^ p ^ r) ^ b := by
          rw [← hpr_cast, zpow_natCast, zpow_natCast]
  rw [hdecomp]
  exact mul_mem (zpow_mem hpart1 a) (zpow_mem hpart2 b)

end CyclotomicEquiv

/-! ### Norm groups of unramified extensions and `ℚ_[p](ζ_{p^r})` -/

section NormGroups

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma 2 (Openness and index of local norm subgroups)**: for any finite abelian Galois
extension `K / ℚ_[p]`, `normGroup ℚ_[p] K` is open in `ℚ_[p]ˣ` of finite index `[K : ℚ_[p]]`. -/
theorem isOpen_and_index_normGroup_padic (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [IsAbelianGalois ℚ_[p] K] :
    IsOpen (normGroup ℚ_[p] K : Set ℚ_[p]ˣ) ∧
      (normGroup ℚ_[p] K).index = Module.finrank ℚ_[p] K :=
  ⟨TauCeti.isOpen_normGroup, TauCeti.ClassFieldTheory.index_normGroup_of_isMulCommutative ℚ_[p] K⟩

/-- **Lemma 3 (Norm group of a finite unramified extension)**: for `f ≥ 1` and
`F = unramifiedExtension ℚ_[p] Ω f` in an algebraically closed extension `Ω / ℚ_[p]`,
`F / ℚ_[p]` is finite abelian Galois of degree `f`, and
`N_{F/ℚ_[p]}(Fˣ) = ⟨p ^ f⟩ · ℤ_[p]ˣ = {x ∈ ℚ_[p]ˣ | f ∣ v_p(x)}`. -/
theorem isAbelianGalois_and_normGroup_unramifiedExtension {Ω : Type*} [Field Ω]
    [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] {f : ℕ} (hf : 1 ≤ f) :
    IsAbelianGalois ℚ_[p] (unramifiedExtension ℚ_[p] Ω f) ∧
      Module.finrank ℚ_[p] (unramifiedExtension ℚ_[p] Ω f) = f ∧
      normGroup ℚ_[p] (unramifiedExtension ℚ_[p] Ω f) =
        Subgroup.zpowers
            ((Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ f) ⊔
          unitFiltration ℚ_[p] 0 ∧
      ∀ x : ℚ_[p]ˣ,
        x ∈ normGroup ℚ_[p] (unramifiedExtension ℚ_[p] Ω f) ↔
          (f : ℤ) ∣ (normalizedValuation ℚ_[p] x).toAdd := by
  have hf0 : f ≠ 0 := by omega
  let F := unramifiedExtension ℚ_[p] Ω f
  let _ : ValuativeRel F := finiteIntermediateFieldValuativeRel ℚ_[p] Ω F
  let _ : TopologicalSpace F := finiteIntermediateFieldTopology ℚ_[p] Ω F
  have _ : IsNonarchimedeanLocalField F :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω F
  have _ : ValuativeExtension ℚ_[p] F := finiteIntermediateField_valuativeExtension ℚ_[p] Ω F
  have _ : IsUnramified ℚ_[p] F := isUnramified_unramifiedExtension
  have _ : IsCyclic Gal(F/ℚ_[p]) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨frobeniusAlgEquiv, zpowers_frobeniusAlgEquiv⟩
  have hab : IsAbelianGalois ℚ_[p] F := {}
  have hdeg : Module.finrank ℚ_[p] F = f := finrank_unramifiedExtension hf0
  have hinertia : inertiaDegree ℚ_[p] F = f := by
    rw [IsUnramified.inertiaDegree_eq_finrank, hdeg]
  have hmem_dvd : ∀ x : ℚ_[p]ˣ, x ∈ normGroup ℚ_[p] F ↔
      (f : ℤ) ∣ (normalizedValuation ℚ_[p] x).toAdd := by
    intro x
    rw [TauCeti.mem_normGroup_iff_dvd_normalizedValuation, hinertia]
  let pUnit := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hpval : normalizedValuation ℚ_[p] pUnit = Multiplicative.ofAdd 1 :=
    normalizedValuation_natCast_unit p
  have hnorm_eq : normGroup ℚ_[p] F = Subgroup.zpowers (pUnit ^ f) ⊔ unitFiltration ℚ_[p] 0 := by
    apply le_antisymm
    · intro x hx
      obtain ⟨q, hq⟩ := (hmem_dvd x).mp hx
      have hunit : x * pUnit ^ (-(normalizedValuation ℚ_[p] x).toAdd) ∈ unitFiltration ℚ_[p] 0 :=
        mul_zpow_neg_mem_unitFiltration_zero hpval x
      have hx_eq : x = (pUnit ^ f) ^ q *
          (x * pUnit ^ (-(normalizedValuation ℚ_[p] x).toAdd)) := by
        rw [← zpow_natCast, ← zpow_mul, ← hq, mul_left_comm, ← zpow_add, add_neg_cancel,
          zpow_zero, mul_one]
      rw [hx_eq]
      exact mul_mem (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers (pUnit ^ f) q))
        (Subgroup.mem_sup_right hunit)
    · refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le, hmem_dvd]
        simp [hpval]
      · intro u hu
        have hv0 := normalizedValuation_coe_unitFiltration_zero ℚ_[p] ⟨u, hu⟩
        rw [hmem_dvd, hv0, toAdd_one]
        exact dvd_zero _
  exact ⟨hab, hdeg, hnorm_eq, hmem_dvd⟩

/-- **Lemma 4 (Degree, irreducibility, and norm of `1 - ζ_{p^r}` in `ℚ_[p](ζ_{p^r})`)**:
for `r ≥ 1` and a primitive `p ^ r`-th root of unity `ζ` in an extension `Ω / ℚ_[p]`,
`cyclotomic (p ^ r) ℚ_[p]` is irreducible, `[ℚ_[p](ζ) : ℚ_[p]] = φ(p ^ r) = (p - 1) * p ^ (r - 1)`,
and `Algebra.norm ℚ_[p] (1 - ζ) = p`. -/
theorem finrank_and_norm_cyclotomic_padic_prime_pow {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    {r : ℕ} (hr : 1 ≤ r) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    Irreducible (Polynomial.cyclotomic (p ^ r) ℚ_[p]) ∧
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) = (p ^ r).totient ∧
      (p ^ r).totient = (p - 1) * p ^ (r - 1) ∧
      Algebra.norm ℚ_[p]
          (1 - (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩ :
            IntermediateField.adjoin ℚ_[p] {ζ})) = (p : ℚ_[p]) := by
  have hirr : Irreducible (Polynomial.cyclotomic (p ^ r) ℚ_[p]) :=
    TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p r
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  have _ : IsCyclotomicExtension {p ^ r} ℚ_[p] E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have hfin : Module.finrank ℚ_[p] E = (p ^ r).totient :=
    IsCyclotomicExtension.finrank E hirr
  have htot : (p ^ r).totient = (p - 1) * p ^ (r - 1) := by
    rw [Nat.totient_prime_pow hp.out hr, mul_comm]
  have hnorm : Algebra.norm ℚ_[p]
      (1 - (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩ : E)) = (p : ℚ_[p]) := by
    let ζ' : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
    have hζ' : IsPrimitiveRoot ζ' (p ^ r) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    by_cases h2 : p ^ r = 2
    · have hp2 : p = 2 ∧ r = 1 := by
        have hple : p ≤ 2 := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
            _ = 2 := h2
        have hpeq : p = 2 := le_antisymm hple hp.out.two_le
        subst hpeq
        have hr1 : r = 1 := by
          by_contra hrne
          have hr2 : 2 ≤ r := by omega
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hr2
          omega
        exact ⟨rfl, hr1⟩
      rcases hp2 with ⟨rfl, rfl⟩
      have hζneg : ζ' = -1 := by
        have hsq : ζ' ^ 2 = 1 := by simpa using hζ'.pow_eq_one
        have hne : ζ' ≠ 1 := hζ'.ne_one (by decide)
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact (hne h).elim
        · exact h
      have hdeg1 : Module.finrank ℚ_[2] E = 1 := by
        rw [hfin, htot]
        norm_num
      have hsub : (1 : E) - ζ' = algebraMap ℚ_[2] E 2 := by
        rw [hζneg, sub_neg_eq_add, map_ofNat]
        norm_num
      rw [hsub, Algebra.norm_algebraMap, hdeg1, pow_one]
      norm_num
    · have heven : Even (Module.finrank ℚ_[p] E) := by
        rw [hfin, htot]
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · have hr2 : 2 ≤ r := by
            by_contra hr1
            have : r = 1 := by omega
            subst this
            exact h2 (by decide)
          exact (even_two.pow_of_ne_zero (by omega)).mul_left _
        · have hevenp : Even (p - 1) := by
            rw [Nat.even_sub hp.out.one_le, Nat.even_iff, Nat.even_iff]
            omega
          exact hevenp.mul_right _
      have hsubnorm := hζ'.sub_one_norm_isPrimePow (hp.out.isPrimePow.pow (by omega)) hirr h2
      rw [hp.out.pow_minFac (by omega)] at hsubnorm
      have h1 : (1 : E) - ζ' = algebraMap ℚ_[p] E (-1) * (ζ' - 1) := by
        simp [sub_eq_add_neg]
      rw [h1, map_mul, Algebra.norm_algebraMap, heven.neg_one_pow, one_mul, hsubnorm]
  exact ⟨hirr, hfin, htot, hnorm⟩

/-- **Lemma 5 (Powers in `p`-adic principal unit groups)**:
(1) `U(ℚ_[p], k + 1) ≤ U(ℚ_[p], k) ^ p` for `k ≥ 1` (`k ≥ 2` if `p = 2`), so
    `U(ℚ_[p], r) ≤ U(ℚ_[p], 1) ^ (p ^ (r - 1))` for odd `p, r ≥ 1` and
    `U(ℚ_[2], r) ≤ U(ℚ_[2], 2) ^ (2 ^ (r - 2))` for `p = 2, r ≥ 2`.
(2) For odd `p`, `U(ℚ_[p], 1) ≤ U(ℚ_[p], 0) ^ (p - 1)`.
(3) For `p = 2`, `U(ℚ_[2], 3) ≤ U(ℚ_[2], 0) ^ 2`. -/
theorem padic_principal_unit_pow_le :
    (∀ (k : ℕ), 1 ≤ k → (p = 2 → 2 ≤ k) →
        unitFiltration ℚ_[p] (k + 1) ≤ (unitFiltration ℚ_[p] k).map (powMonoidHom p)) ∧
      (p ≠ 2 → ∀ r : ℕ, 1 ≤ r →
        unitFiltration ℚ_[p] r ≤ (unitFiltration ℚ_[p] 1).map (powMonoidHom (p ^ (r - 1)))) ∧
      (∀ r : ℕ, 2 ≤ r →
        unitFiltration ℚ_[2] r ≤ (unitFiltration ℚ_[2] 2).map (powMonoidHom (2 ^ (r - 2)))) ∧
      (p ≠ 2 → unitFiltration ℚ_[p] 1 ≤ (unitFiltration ℚ_[p] 0).map (powMonoidHom (p - 1))) ∧
      (unitFiltration ℚ_[2] 3 ≤ (unitFiltration ℚ_[2] 0).map (powMonoidHom 2)) := by
  have hstep : ∀ (k : ℕ), 1 ≤ k → (p = 2 → 2 ≤ k) →
      unitFiltration ℚ_[p] (k + 1) ≤ (unitFiltration ℚ_[p] k).map (powMonoidHom p) := by
    intro k hk hk2
    have hpK : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hval : natCastValuation ℚ_[p] p hpK = 1 := Padic.natCastValuation_self p
    have hi : natCastValuation ℚ_[p] p hpK < (p - 1) * k := by
      rw [hval]
      rcases hp.out.eq_two_or_odd with rfl | _
      · have := hk2 rfl; omega
      · have hp3 : 2 ≤ p - 1 := by have := hp.out.two_le; omega
        nlinarith
    have hpow := TauCeti.map_powMonoidHom_unitFiltration_of_prime hp.out hpK hi
    rw [hval] at hpow
    exact hpow.ge
  refine ⟨hstep, ?_, ?_, ?_, ?_⟩
  · intro hpodd r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => exact fun x hx ↦ ⟨x, hx, by simp [powMonoidHom]⟩
    | succ m ih =>
      have h1 := hstep (m + 1) (by omega) (fun h ↦ (hpodd h).elim)
      have h2 := Subgroup.map_mono (f := powMonoidHom p) (ih (by omega))
      refine h1.trans (h2.trans_eq ?_)
      rw [Subgroup.map_map]; congr 1; ext x; simp [powMonoidHom, pow_succ, pow_mul]
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => exact fun x hx ↦ ⟨x, hx, by simp [powMonoidHom]⟩
    | succ m ih =>
      have hpK2 : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num
      have hval2 : natCastValuation ℚ_[2] 2 hpK2 = 1 := Padic.natCastValuation_self 2
      have hpow := TauCeti.map_powMonoidHom_unitFiltration_of_prime Nat.prime_two hpK2
        (i := m + 2) (by rw [hval2]; omega)
      rw [hval2] at hpow
      have h2 := Subgroup.map_mono (f := powMonoidHom 2) (ih (by omega))
      refine hpow.ge.trans (h2.trans_eq ?_)
      rw [Subgroup.map_map]; congr 1; ext x; simp [powMonoidHom, pow_succ, pow_mul]
  · intro _
    have hm_ndvd : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
      have hp2 := hp.out.two_le
      have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
      intro ⟨k, hk⟩
      rw [hp1] at hk
      have hk1 : 1 ≤ k := by nlinarith
      nlinarith
    have hunit : IsUnit ((p - 1 : ℕ) : 𝒪[ℚ_[p]]) := by
      simpa using (Padic.isUnit_intCast_integerRing (p := p) hm_ndvd)
    exact (TauCeti.map_powMonoidHom_unitFiltration_succ_of_isUnit hunit 0).ge.trans
      (Subgroup.map_mono (unitFiltration_antitone (by omega)))
  · have hpK2 : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num
    have hval2 : natCastValuation ℚ_[2] 2 hpK2 = 1 := Padic.natCastValuation_self 2
    have hpow := TauCeti.map_powMonoidHom_unitFiltration_of_prime Nat.prime_two hpK2
      (i := 2) (by rw [hval2]; decide)
    rw [hval2] at hpow
    exact hpow.ge.trans (Subgroup.map_mono (unitFiltration_antitone (by omega)))

/-- **Lemma 6 (1) (Galois property of `ℚ_[p](ζ_{p^r})`)**: for `r : ℕ` and a primitive
`p ^ r`-th root of unity `ζ`, `ℚ_[p](ζ) / ℚ_[p]` is finite abelian Galois. -/
theorem isAbelianGalois_cyclotomic_prime_pow_padic {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    (r : ℕ) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) ∧
      IsAbelianGalois ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) := by
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  have _ : IsCyclotomicExtension {p ^ r} ℚ_[p] E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have hfin : FiniteDimensional ℚ_[p] E := IsCyclotomicExtension.finiteDimensional {p ^ r} ℚ_[p] E
  have _ : IsGalois ℚ_[p] E := IsCyclotomicExtension.isGalois {p ^ r} ℚ_[p] E
  let ζ' : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
  have hζ' : IsPrimitiveRoot ζ' (p ^ r) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have _ : IsMulCommutative Gal(E/ℚ_[p]) :=
    ⟨⟨fun σ τ ↦ hζ'.autToPow_injective ℚ_[p] (by rw [map_mul, map_mul, mul_comm])⟩⟩
  exact ⟨hfin, {}⟩

/-- **Lemma 6 (2) (Norm group of `ℚ_[p](ζ_{p^r})`)**: for `r : ℕ` and a primitive `p ^ r`-th root
of unity `ζ`, `N_{ℚ_[p](ζ)/ℚ_[p]}(ℚ_[p](ζ)ˣ) = ⟨p⟩ · U(ℚ_[p], r)`. -/
theorem normGroup_cyclotomic_prime_pow_padic {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    (r : ℕ) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    @normGroup ℚ_[p] ↥(IntermediateField.adjoin ℚ_[p] {ζ}) _ _ _
        (isAbelianGalois_cyclotomic_prime_pow_padic r hζ).left =
      Subgroup.zpowers (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ⊔
        unitFiltration ℚ_[p] r := by
  let pUnit := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
    have hEbot : E = ⊥ := by
      simp only [E, hζ1]
      rw [IntermediateField.adjoin_eq_bot_iff]
      exact Set.singleton_subset_iff.mpr (one_mem _)
    have _ : FiniteDimensional ℚ_[p] E := (isAbelianGalois_cyclotomic_prime_pow_padic 0 hζ).left
    have htop1 : normGroup ℚ_[p] E = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_normGroup_iff]
      have hfin1 : Module.finrank ℚ_[p] E = 1 := by
        rw [hEbot, IntermediateField.finrank_bot]
      refine ⟨Units.mk0 (algebraMap ℚ_[p] E x) (by simp), ?_⟩
      simp [Algebra.norm_algebraMap, hfin1]
    have htop2 : Subgroup.zpowers pUnit ⊔ unitFiltration ℚ_[p] 0 = ⊤ := by
      rw [sup_comm]
      exact unitFiltration_zero_sup_zpowers_eq_top (normalizedValuation_natCast_unit p)
    rw [htop1, htop2]
  · obtain ⟨_, _⟩ := isAbelianGalois_cyclotomic_prime_pow_padic r hζ
    obtain ⟨_, hdeg, htot, hnorm_p⟩ := finrank_and_norm_cyclotomic_padic_prime_pow hr hζ
    let ζ' : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
    have hζ' : IsPrimitiveRoot ζ' (p ^ r) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    have hp_mem : pUnit ∈ normGroup ℚ_[p] E := by
      rw [mem_normGroup_iff]
      have hne : (1 : E) - ζ' ≠ 0 := sub_ne_zero.mpr (hζ'.ne_one (by
        have := Nat.one_lt_pow hr.ne' hp.out.one_lt; omega)).symm
      exact ⟨Units.mk0 (1 - ζ') hne, by simpa [pUnit] using hnorm_p⟩
    have hU_le : unitFiltration ℚ_[p] r ≤ normGroup ℚ_[p] E := by
      rcases eq_or_ne p 2 with rfl | hpodd
      · by_cases hr1 : r = 1
        · subst hr1
          have hfin1 : Module.finrank ℚ_[2] E = 1 := by rw [hdeg, htot]; norm_num
          intro x _
          rw [mem_normGroup_iff]
          exact ⟨Units.mk0 (algebraMap ℚ_[2] E x) (by simp),
            by simp [Algebra.norm_algebraMap, hfin1]⟩
        · have hr2 : 2 ≤ r := by omega
          let ζ4 := ζ ^ 2 ^ (r - 2)
          have hζ4 : IsPrimitiveRoot ζ4 (2 ^ 2) := by
            have hmul : 2 ^ r = 2 ^ (r - 2) * 2 ^ 2 := by
              rw [← pow_add]
              congr 1
              omega
            exact hζ.pow (by positivity) hmul
          let E2 := IntermediateField.adjoin ℚ_[2] {ζ4}
          obtain ⟨_, _⟩ := isAbelianGalois_cyclotomic_prime_pow_padic 2 hζ4
          obtain ⟨hirrE2, hdegE2, htotE2, _⟩ :=
            finrank_and_norm_cyclotomic_padic_prime_pow (p := 2) (r := 2) (by decide) hζ4
          have hfin2 : Module.finrank ℚ_[2] E2 = 2 := by rw [hdegE2, htotE2]; norm_num
          have hU2 : unitFiltration ℚ_[2] 2 ≤ normGroup ℚ_[2] E2 := by
            intro w hw
            rw [mem_unitFiltration_padic_iff_unitsToZModPow_eq_one] at hw
            obtain ⟨u, huw, hu2⟩ := hw
            have hdvd4 : (4 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := by
              have h0 : PadicInt.toZModPow 2 ((u : ℤ_[2]) - 1) = 0 := by
                rw [map_sub, map_one, ← PadicInt.coe_unitsToZModPow_apply, hu2, Units.val_one,
                  sub_self]
              simpa [show (2 : ℤ_[2]) ^ 2 = 4 by norm_num] using
                (PadicInt.toZModPow_eq_zero_iff_dvd 2 ((u : ℤ_[2]) - 1)).mp h0
            obtain ⟨c, hc⟩ := hdvd4
            have hc_cases : (2 : ℤ_[2]) ∣ c ∨ (2 : ℤ_[2]) ∣ c - 1 := by
              generalize hcz : PadicInt.toZMod c = x
              fin_cases x
              · left
                exact (PadicInt.toZMod_eq_zero_iff_dvd c).mp hcz
              · right
                have hsub : PadicInt.toZMod (c - 1) = 0 := by
                  rw [map_sub, map_one, hcz]
                  rfl
                simpa using (PadicInt.toZMod_eq_zero_iff_dvd (c - 1)).mp hsub
            obtain ⟨_, _, _, _, hpow23⟩ := padic_principal_unit_pow_le (p := 2)
            rcases hc_cases with ⟨d, rfl⟩ | ⟨d, hd⟩
            · have hw3 : w ∈ unitFiltration ℚ_[2] 3 := by
                rw [mem_unitFiltration_padic_iff_unitsToZModPow_eq_one]
                refine ⟨u, huw, Units.ext ?_⟩
                simp only [PadicInt.coe_unitsToZModPow_apply, Units.val_one]
                rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow 3), ← map_sub,
                  PadicInt.toZModPow_eq_zero_iff_dvd]
                refine ⟨d, ?_⟩
                calc (u : ℤ_[2]) - 1 = 4 * (2 * d) := hc
                  _ = (2 : ℤ_[2]) ^ 3 * d := by ring
              obtain ⟨a, _, ha⟩ := hpow23 hw3
              rw [mem_normGroup_iff]
              refine ⟨Units.mk0 (algebraMap ℚ_[2] E2 (a : ℚ_[2])) (by simp), ?_⟩
              simp only [Units.val_mk0, Algebra.norm_algebraMap, hfin2]
              simpa [powMonoidHom] using congrArg Units.val ha
            · have hz8 : (8 : ℤ_[2]) ∣ ((u : ℤ_[2]) - 4) - 1 := by
                refine ⟨d, ?_⟩
                have h1 : (u : ℤ_[2]) - 1 = 4 * (1 + 2 * d) := by
                  rw [hc, show c = 1 + 2 * d by linear_combination hd]
                linear_combination h1
              have hz_mod : PadicInt.toZModPow 3 ((u : ℤ_[2]) - 4) = 1 := by
                rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow 3), ← map_sub,
                  PadicInt.toZModPow_eq_zero_iff_dvd]
                simpa [show (2 : ℤ_[2]) ^ 3 = 8 by norm_num] using hz8
              have hz_unit : IsUnit ((u : ℤ_[2]) - 4) := by
                rw [← isUnit_map_iff (PadicInt.toZModPow 3), hz_mod]
                exact isUnit_one
              obtain ⟨z, hzu⟩ := hz_unit
              have hz3 : Units.mk0 ((z : ℤ_[2]) : ℚ_[2])
                  (PadicInt.coe_ne_zero.mpr z.ne_zero) ∈ unitFiltration ℚ_[2] 3 := by
                rw [mem_unitFiltration_padic_iff_unitsToZModPow_eq_one]
                refine ⟨z, rfl, Units.ext ?_⟩
                rw [PadicInt.coe_unitsToZModPow_apply, hzu, hz_mod, Units.val_one]
              obtain ⟨a, _, ha⟩ := hpow23 hz3
              have ha2 : (a : ℚ_[2]) ^ 2 = (w : ℚ_[2]) - 4 := by
                have ha' := congrArg Units.val ha
                simp only [powMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
                  Units.val_mk0] at ha'
                have h4 : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by norm_cast
                rw [ha', hzu, PadicInt.coe_sub, huw, h4]
              let ζ4' : E2 := ⟨ζ4, IntermediateField.mem_adjoin_simple_self ℚ_[2] ζ4⟩
              have hζ4' : IsPrimitiveRoot ζ4' 4 := by
                simpa using
                  (IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ4 : IsPrimitiveRoot ζ4' (2 ^ 2))
              have hsqneg1 : ζ4' ^ 2 = -1 := by
                have hpow4 : ζ4' ^ 4 = 1 := hζ4'.pow_eq_one
                have hne2 : ζ4' ^ 2 ≠ 1 := by
                  intro h
                  have h24 := hζ4'.dvd_of_pow_eq_one 2 h
                  omega
                have hfac : (ζ4' ^ 2 - 1) * (ζ4' ^ 2 + 1) = 0 := by
                  calc (ζ4' ^ 2 - 1) * (ζ4' ^ 2 + 1) = ζ4' ^ 4 - 1 := by ring
                    _ = 0 := sub_eq_zero.mpr hpow4
                rcases mul_eq_zero.mp hfac with h0 | h0
                · exact (hne2 (sub_eq_zero.mp h0)).elim
                · exact eq_neg_of_add_eq_zero_left h0
              have hyne : (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4') ≠ 0 := by
                intro hy0
                have hconj : (algebraMap ℚ_[2] E2 (a : ℚ_[2]) - 2 * ζ4') *
                    (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4') =
                    algebraMap ℚ_[2] E2 (w : ℚ_[2]) := by
                  have hsq : (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 + 4 =
                      algebraMap ℚ_[2] E2 (w : ℚ_[2]) := by
                    calc (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 + 4
                        = algebraMap ℚ_[2] E2 ((a : ℚ_[2]) ^ 2 + 4) := by
                          rw [map_add, map_pow, map_ofNat]
                      _ = algebraMap ℚ_[2] E2 (w : ℚ_[2]) := by rw [ha2, sub_add_cancel]
                  calc (algebraMap ℚ_[2] E2 (a : ℚ_[2]) - 2 * ζ4') *
                          (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4')
                      = (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 - 4 * ζ4' ^ 2 := by ring
                    _ = (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 + 4 := by rw [hsqneg1]; ring
                    _ = algebraMap ℚ_[2] E2 (w : ℚ_[2]) := hsq
                rw [hy0, mul_zero] at hconj
                exact w.ne_zero (by simpa using hconj.symm)
              rw [mem_normGroup_iff]
              refine ⟨Units.mk0 (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4') hyne, ?_⟩
              simp only [Units.val_mk0]
              have hE2norm : Algebra.norm ℚ_[2] (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4') =
                  (a : ℚ_[2]) ^ 2 + 4 := by
                classical
                have _ : IsCyclotomicExtension {4} ℚ_[2] E2 := by
                  simpa [show 2 ^ 2 = 4 by norm_num] using
                    hζ4.intermediateField_adjoin_isCyclotomicExtension ℚ_[2]
                have hirr4 : Irreducible (Polynomial.cyclotomic 4 ℚ_[2]) := by
                  simpa [show 2 ^ 2 = 4 by norm_num] using hirrE2
                let e4 : Gal(E2/ℚ_[2]) ≃* (ZMod 4)ˣ :=
                  IsCyclotomicExtension.autEquivPow E2 hirr4
                have hcard : Fintype.card Gal(E2/ℚ_[2]) = 2 := by
                  rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hfin2]
                let σ : Gal(E2/ℚ_[2]) := e4.symm (-1)
                have hσ1 : σ ≠ 1 := by
                  intro h
                  have h' := congrArg e4 h
                  simp only [σ, MulEquiv.apply_symm_apply, map_one] at h'
                  exact absurd h' (by decide)
                have hσζ4 : σ ζ4' = -ζ4' := by
                  have hzeta := (IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E2 hirr4 σ
                    hζ4'.pow_eq_one)
                  have hval : (e4 σ : ZMod 4).val = 3 := by
                    simp [σ]
                  rw [hzeta, hval]
                  calc ζ4' ^ 3 = ζ4' ^ 2 * ζ4' := by ring
                    _ = (-1) * ζ4' := by rw [hsqneg1]
                    _ = -ζ4' := by ring
                have huniv : (Finset.univ : Finset Gal(E2/ℚ_[2])) = {1, σ} := by
                  symm
                  refine Finset.eq_univ_of_card _ ?_
                  rw [Finset.card_pair hσ1.symm, hcard]
                apply (algebraMap ℚ_[2] E2).injective
                rw [Algebra.norm_eq_prod_automorphisms, huniv,
                  Finset.prod_pair hσ1.symm, AlgEquiv.one_apply, map_add, map_mul,
                  AlgEquiv.commutes, map_ofNat, hσζ4]
                calc (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * ζ4') *
                        (algebraMap ℚ_[2] E2 (a : ℚ_[2]) + 2 * (-ζ4'))
                    = (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 - 4 * ζ4' ^ 2 := by ring
                  _ = (algebraMap ℚ_[2] E2 (a : ℚ_[2])) ^ 2 + 4 := by rw [hsqneg1]; ring
                  _ = algebraMap ℚ_[2] E2 ((a : ℚ_[2]) ^ 2 + 4) := by
                      rw [map_add, map_pow, map_ofNat]
              rw [hE2norm, ha2, sub_add_cancel]
          intro w hw
          obtain ⟨_, _, hpow2, _, _⟩ := padic_principal_unit_pow_le (p := 2)
          obtain ⟨u, hu2, huw⟩ := hpow2 r hr2 hw
          have hu_norm := hU2 hu2
          rw [mem_normGroup_iff] at hu_norm ⊢
          obtain ⟨β, hβ⟩ := hu_norm
          have hE2le : E2 ≤ E := by
            rw [IntermediateField.adjoin_le_iff]
            intro x hx
            rw [Set.mem_singleton_iff.mp hx]
            exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[2] ζ) _
          let ι : E2 →ₐ[ℚ_[2]] E := IntermediateField.inclusion hE2le
          let _ : Algebra E2 E := ι.toAlgebra
          have _ : IsScalarTower ℚ_[2] E2 E :=
            IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
          have hfinE_eq : Module.finrank ℚ_[2] E = 2 ^ (r - 1) := by
            rw [hdeg, htot]
            norm_num
          have hfin_rel : Module.finrank E2 E = 2 ^ (r - 2) := by
            have hmul := Module.finrank_mul_finrank ℚ_[2] E2 E
            rw [hfin2, hfinE_eq] at hmul
            have hpow : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
              rw [← pow_succ']
              congr 1
              omega
            nlinarith
          refine ⟨Units.map ι.toMonoidHom β, ?_⟩
          have hι_eq : ((Units.map ι.toMonoidHom β : Eˣ) : E) = algebraMap E2 E (β : E2) := rfl
          have hnorm_tr : Algebra.norm ℚ_[2] (algebraMap E2 E (β : E2)) =
              Algebra.norm ℚ_[2] (Algebra.norm E2 (algebraMap E2 E (β : E2))) :=
            (Algebra.norm_norm (R := ℚ_[2]) (S := E2) (a := algebraMap E2 E (β : E2))).symm
          rw [hι_eq, hnorm_tr, Algebra.norm_algebraMap, hfin_rel, map_pow, hβ]
          simpa [powMonoidHom] using congrArg Units.val huw
      · intro w hw
        obtain ⟨_, hpow_odd, _, hv_odd, _⟩ := padic_principal_unit_pow_le (p := p)
        obtain ⟨v, hv1, hvw⟩ := hpow_odd hpodd r hr hw
        obtain ⟨a, _, hav⟩ := hv_odd hpodd hv1
        rw [mem_normGroup_iff]
        refine ⟨Units.mk0 (algebraMap ℚ_[p] E (a : ℚ_[p])) (by simp), ?_⟩
        rw [Units.val_mk0, Algebra.norm_algebraMap, hdeg, htot]
        have ha_eq : (a : ℚ_[p]) ^ ((p - 1) * p ^ (r - 1)) = w := by
          have hav' := congrArg Units.val hav
          have hvw' := congrArg Units.val hvw
          simp only [powMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
            Units.val_pow_eq_pow_val] at hav' hvw'
          rw [pow_mul, hav', hvw']
        exact ha_eq
    have hH_le : Subgroup.zpowers pUnit ⊔ unitFiltration ℚ_[p] r ≤ normGroup ℚ_[p] E :=
      sup_le ((Subgroup.zpowers_le).mpr hp_mem) hU_le
    have hH_index : (Subgroup.zpowers pUnit ⊔ unitFiltration ℚ_[p] r).index = (p ^ r).totient := by
      rw [sup_comm, TauCeti.index_unitFiltration_sup_zpowers (normalizedValuation_natCast_unit p) r]
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [TauCeti.relIndex_unitFiltration_succ_zero, Padic.natCard_residueField,
        Nat.totient_prime_pow hp.out hr, mul_comm, Nat.add_sub_cancel]
    have hN_index : (normGroup ℚ_[p] E).index = (p ^ r).totient := by
      rw [TauCeti.ClassFieldTheory.index_normGroup_of_isMulCommutative ℚ_[p] E, hdeg]
    have hrel : (Subgroup.zpowers pUnit ⊔ unitFiltration ℚ_[p] r).relIndex (normGroup ℚ_[p] E) =
        1 := by
      have hmul := Subgroup.relIndex_mul_index hH_le
      rw [hH_index, hN_index] at hmul
      exact Nat.mul_right_cancel (Nat.totient_pos.mpr (pow_pos hp.out.pos r))
        (hmul.trans (one_mul _).symm)
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel) hH_le

private lemma normGroup_sup_eq_inf
    {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] (F Er : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] F] [IsAbelianGalois ℚ_[p] F]
    [FiniteDimensional ℚ_[p] Er] [IsAbelianGalois ℚ_[p] Er] :
    normGroup ℚ_[p] ↥(F ⊔ Er) = normGroup ℚ_[p] F ⊓ normGroup ℚ_[p] Er := by
  have _ : FiniteDimensional ℚ_[p] ↥(F ⊔ Er) := IntermediateField.finiteDimensional_sup F Er
  have _ : IsAbelianGalois ℚ_[p] ↥(F ⊔ Er) := inferInstance
  let ι : ↥(F ⊔ Er) →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := IsSepClosed.lift
  let ιF : F →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := ι.comp (IntermediateField.inclusion le_sup_left)
  let ιEr : Er →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := ι.comp (IntermediateField.inclusion le_sup_right)
  ext x
  obtain ⟨σ, hσ⟩ := exists_lift_absoluteGaloisGroup (artinMap ℚ_[p] x)
  rw [TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap
    (K := ℚ_[p]) (L := ↥(F ⊔ Er)) ι σ hσ, Subgroup.mem_inf,
    TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap
      (K := ℚ_[p]) (L := F) ιF σ hσ,
    TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap
      (K := ℚ_[p]) (L := Er) ιEr σ hσ]
  set g := absoluteGaloisGroupRestrictEquiv ℚ_[p] σ
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← AlgHom.restrictNormalHom_restrictNormalHom ι (IntermediateField.inclusion le_sup_left)
        g, h, map_one]
    · rw [← AlgHom.restrictNormalHom_restrictNormalHom ι (IntermediateField.inclusion le_sup_right)
        g, h, map_one]
  · rintro ⟨h1, h2⟩
    have hcomp : g.toAlgHom.comp ι = ι := by
      refine IntermediateField.algHom_ext_of_eq_adjoin ℚ_[p] (S := F ⊔ Er)
        (s := (F : Set Ω) ∪ (Er : Set Ω)) ?_ ?_
      · rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self,
          IntermediateField.adjoin_self]
      · rintro z (hz | hz)
        · have hz1 : g (ιF ⟨z, hz⟩) = ιF ⟨z, hz⟩ := by
            rw [← ιF.restrictNormalHom_commutes g ⟨z, hz⟩, h1, AlgEquiv.one_apply]
          exact hz1
        · have hz2 : g (ιEr ⟨z, hz⟩) = ιEr ⟨z, hz⟩ := by
            rw [← ιEr.restrictNormalHom_commutes g ⟨z, hz⟩, h2, AlgEquiv.one_apply]
          exact hz2
    refine AlgEquiv.ext fun z ↦ ι.injective ?_
    calc ι ((ι.restrictNormalHom g) z) = g (ι z) := ι.restrictNormalHom_commutes g z
      _ = ι z := AlgHom.congr_fun hcomp z

/-- **Proposition 2 (Galois and norm group of `F_f(ζ_{p^r})`)**: for `f ≥ 1`, `r : ℕ`,
`F = unramifiedExtension ℚ_[p] Ω f`, and a primitive `p ^ r`-th root of unity `ζ`,
`M = F(ζ)` is finite abelian Galois over `ℚ_[p]` and
`N_{M/ℚ_[p]}(Mˣ) = ⟨p ^ f⟩ · U(ℚ_[p], r)`. -/
theorem isAbelianGalois_and_normGroup_unramifiedExtension_sup_cyclotomic {Ω : Type*} [Field Ω]
    [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] {f : ℕ} (hf : 1 ≤ f) (r : ℕ)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    FiniteDimensional ℚ_[p]
        ↥(unramifiedExtension ℚ_[p] Ω f ⊔ IntermediateField.adjoin ℚ_[p] {ζ}) ∧
      IsAbelianGalois ℚ_[p]
        ↥(unramifiedExtension ℚ_[p] Ω f ⊔ IntermediateField.adjoin ℚ_[p] {ζ}) ∧
      @normGroup ℚ_[p]
          ↥(unramifiedExtension ℚ_[p] Ω f ⊔ IntermediateField.adjoin ℚ_[p] {ζ}) _ _ _
          (@IntermediateField.finiteDimensional_sup ℚ_[p] Ω _ _ _
            (unramifiedExtension ℚ_[p] Ω f) (IntermediateField.adjoin ℚ_[p] {ζ}) inferInstance
            (isAbelianGalois_cyclotomic_prime_pow_padic r hζ).left) =
        Subgroup.zpowers
            ((Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ f) ⊔
          unitFiltration ℚ_[p] r := by
  let F := unramifiedExtension ℚ_[p] Ω f
  let Er := IntermediateField.adjoin ℚ_[p] {ζ}
  obtain ⟨hF_ab, _, hFunr_norm, hFunr_mem⟩ :=
    isAbelianGalois_and_normGroup_unramifiedExtension (p := p) (Ω := Ω) hf
  obtain ⟨hEr_fin, hEr_ab⟩ := isAbelianGalois_cyclotomic_prime_pow_padic (Ω := Ω) r hζ
  have hM_fin : FiniteDimensional ℚ_[p] ↥(F ⊔ Er) := IntermediateField.finiteDimensional_sup F Er
  have hM_ab : IsAbelianGalois ℚ_[p] ↥(F ⊔ Er) := inferInstance
  let pUnit := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hM_norm : normGroup ℚ_[p] ↥(F ⊔ Er) =
      Subgroup.zpowers (pUnit ^ f) ⊔ unitFiltration ℚ_[p] r := by
    rw [normGroup_sup_eq_inf F Er, normGroup_cyclotomic_prime_pow_padic r hζ]
    apply le_antisymm
    · rintro x ⟨hxF, hxEr⟩
      obtain ⟨q, hq⟩ := (hFunr_mem x).mp hxF
      rw [sup_comm] at hxEr
      have hunit : x * pUnit ^ (-(normalizedValuation ℚ_[p] x).toAdd) ∈ unitFiltration ℚ_[p] r :=
        (TauCeti.mem_unitFiltration_sup_zpowers_iff (normalizedValuation_natCast_unit p)).mp hxEr
      have hx_eq : x = (pUnit ^ f) ^ q *
          (x * pUnit ^ (-(normalizedValuation ℚ_[p] x).toAdd)) := by
        rw [← zpow_natCast, ← zpow_mul, ← hq, mul_left_comm, ← zpow_add, add_neg_cancel,
          zpow_zero, mul_one]
      rw [hx_eq]
      exact mul_mem (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers (pUnit ^ f) q))
        (Subgroup.mem_sup_right hunit)
    · refine le_inf ?_ ?_
      · rw [hFunr_norm]
        exact sup_le_sup_left (unitFiltration_antitone (Nat.zero_le r)) _
      · refine sup_le ?_ le_sup_right
        rw [Subgroup.zpowers_le]
        exact Subgroup.mem_sup_left ⟨(f : ℤ), by dsimp only; rw [zpow_natCast]⟩
  exact ⟨hM_fin, hM_ab, hM_norm⟩

end NormGroups

/-! ### The Local Kronecker–Weber Theorem and its corollaries -/

section MainTheorem

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma 7 (Norm-subgroup criterion for inclusion of abelian extensions)**: for finite abelian
Galois intermediate fields `L, M ⊆ Ω` over `ℚ_[p]`,
`L ≤ M ↔ N_{M/ℚ_[p]}(Mˣ) ≤ N_{L/ℚ_[p]}(Lˣ)`. -/
theorem le_iff_normGroup_le {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    (L M : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois ℚ_[p] L]
    [FiniteDimensional ℚ_[p] M] [IsAbelianGalois ℚ_[p] M] :
    L ≤ M ↔ normGroup ℚ_[p] M ≤ normGroup ℚ_[p] L := by
  constructor
  · intro hLM x hx
    rw [mem_normGroup_iff] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    let ι : L →ₐ[ℚ_[p]] M := IntermediateField.inclusion hLM
    let _ : Algebra L M := ι.toAlgebra
    have _ : IsScalarTower ℚ_[p] L M := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
    have hnormL_ne : Algebra.norm L (y : M) ≠ 0 := by
      intro h0
      have htr := Algebra.norm_norm (R := ℚ_[p]) (S := L) (a := (y : M))
      rw [h0, Algebra.norm_zero] at htr
      exact x.ne_zero (by rw [← hy, ← htr])
    refine ⟨Units.mk0 (Algebra.norm L (y : M)) hnormL_ne, ?_⟩
    simpa [Algebra.norm_norm] using hy
  · intro hnorm
    let K := L ⊔ M
    have _ : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_sup L M
    have _ : IsAbelianGalois ℚ_[p] K := inferInstance
    let ι : K →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := IsSepClosed.lift
    let ιL : L →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := ι.comp (IntermediateField.inclusion le_sup_left)
    let ιM : M →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := ι.comp (IntermediateField.inclusion le_sup_right)
    let L' : IntermediateField ℚ_[p] K := (IntermediateField.inclusion le_sup_left).fieldRange
    let M' : IntermediateField ℚ_[p] K := (IntermediateField.inclusion le_sup_right).fieldRange
    have hfix : M'.fixingSubgroup ≤ L'.fixingSubgroup := by
      intro τ hτ
      obtain ⟨x', hx⟩ := TauCeti.ClassFieldTheory.surjective_localArtinMap ℚ_[p] K ι
        (Additive.ofMul (Group.Abelianization.of τ))
      let x : ℚ_[p]ˣ := Additive.toMul x'
      obtain ⟨σ, hσ⟩ := exists_lift_absoluteGaloisGroup (artinMap ℚ_[p] x)
      have hres := (TauCeti.ClassFieldTheory.artinMap_restrict ℚ_[p] K ι x σ hσ).symm.trans hx
      have hτ_eq : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) = τ := by
        have hab := Additive.ofMul.injective hres
        exact Group.Abelianization.of_injective hab
      have hxM : x ∈ normGroup ℚ_[p] M := by
        rw [TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap
          (K := ℚ_[p]) (L := M) ιM σ hσ]
        refine AlgEquiv.ext fun y ↦ ?_
        have hEq :
            ιM ((ιM.restrictNormalHom (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ)) y) =
              ιM ((1 : Gal(M/ℚ_[p])) y) := by
          have h1 := ιM.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) y
          have h2 := ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ)
            (IntermediateField.inclusion le_sup_right y)
          rw [h1]
          change (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ)
              (ι (IntermediateField.inclusion le_sup_right y)) =
            ι (IntermediateField.inclusion le_sup_right y)
          rw [← h2, hτ_eq]
          have hmem : IntermediateField.inclusion le_sup_right y ∈ M' := ⟨y, rfl⟩
          exact congrArg (fun a : K ↦ ι a) (hτ ⟨_, hmem⟩)
        exact ιM.injective hEq
      have hxL : x ∈ normGroup ℚ_[p] L := hnorm hxM
      rw [TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap
        (K := ℚ_[p]) (L := L) ιL σ hσ] at hxL
      rintro ⟨_, y, rfl⟩
      have hy := congrArg (fun φ : Gal(L/ℚ_[p]) ↦ φ y) hxL
      have hy' : ι (τ (IntermediateField.inclusion le_sup_left y)) =
          ι (IntermediateField.inclusion le_sup_left y) := by
        have h1 := ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ)
          (IntermediateField.inclusion le_sup_left y)
        have h2 := ιL.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) y
        rw [← hτ_eq]
        calc ι ((ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ))
              (IntermediateField.inclusion le_sup_left y))
            = (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) (ιL y) := h1
          _ = ιL ((ιL.restrictNormalHom (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ)) y) := h2.symm
          _ = ιL y := by rw [hy]; rfl
          _ = ι (IntermediateField.inclusion le_sup_left y) := rfl
      exact ι.injective hy'
    have hL'M' : L' ≤ M' := by
      rw [← IsGalois.fixedField_fixingSubgroup L', ← IsGalois.fixedField_fixingSubgroup M']
      exact IntermediateField.fixedField_antitone hfix
    intro a ha
    have hmem : (⟨a, (le_sup_left : L ≤ L ⊔ M) ha⟩ : K) ∈ L' := ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨⟨b, hb⟩, hbeq⟩ := hL'M' hmem
    have hval := congrArg Subtype.val hbeq
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_inclusion] at hval
    exact hval ▸ hb

/-- **Theorem 1 (1) (Local Kronecker–Weber over `ℚ_[p]`, unramified-cyclotomic form)**:
every finite abelian Galois intermediate field `L ⊆ Ω` of an algebraically closed extension
`Ω / ℚ_[p]` is contained in `F_f(ζ_{p^r})` for `f = [ℚ_[p]ˣ : N_{L/ℚ_[p]}(Lˣ)] = [L : ℚ_[p]]`,
some `r : ℕ`, and a primitive `p ^ r`-th root of unity `ζ`. -/
theorem exists_le_unramifiedExtension_sup_cyclotomic {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    [IsAlgClosed Ω] (L : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois ℚ_[p] L] :
    ∃ (f r : ℕ) (ζ : Ω), 1 ≤ f ∧ IsPrimitiveRoot ζ (p ^ r) ∧
      L ≤ unramifiedExtension ℚ_[p] Ω f ⊔ IntermediateField.adjoin ℚ_[p] {ζ} := by
  obtain ⟨hopen, _⟩ := isOpen_and_index_normGroup_padic (p := p) L
  have _ : (normGroup ℚ_[p] L).FiniteIndex := TauCeti.finiteIndex_normGroup
  obtain ⟨r, hfpos, hr⟩ := exists_zpowers_sup_unitFiltration_le_of_isOpen_of_finiteIndex
    (normGroup ℚ_[p] L) hopen
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have _ : NeZero ((p ^ r : ℕ) : Ω) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ r)
  obtain ⟨hM_fin, hM_ab, hM_norm⟩ :=
    isAbelianGalois_and_normGroup_unramifiedExtension_sup_cyclotomic (p := p) (Ω := Ω) hfpos r hζ
  have _ : FiniteDimensional ℚ_[p]
      ↥(unramifiedExtension ℚ_[p] Ω (normGroup ℚ_[p] L).index ⊔
        IntermediateField.adjoin ℚ_[p] {ζ}) :=
    hM_fin
  have _ : IsAbelianGalois ℚ_[p]
      ↥(unramifiedExtension ℚ_[p] Ω (normGroup ℚ_[p] L).index ⊔
        IntermediateField.adjoin ℚ_[p] {ζ}) :=
    hM_ab
  refine ⟨(normGroup ℚ_[p] L).index, r, ζ, hfpos, hζ, ?_⟩
  rw [le_iff_normGroup_le, hM_norm]
  exact hr

/-- **Theorem 1 (2) (Local Kronecker–Weber over `ℚ_[p]`, cyclotomic form)**:
every finite abelian Galois intermediate field `L ⊆ Ω` of an algebraically closed extension
`Ω / ℚ_[p]` is contained in `ℚ_[p](ζ_n)` for some `n ≥ 1` and every primitive `n`-th root of unity
`ζ_n ∈ Ω`. -/
theorem exists_le_cyclotomic_of_isAbelianGalois {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    [IsAlgClosed Ω] (L : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois ℚ_[p] L] :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ {ζ : Ω}, IsPrimitiveRoot ζ n →
      L ≤ IntermediateField.adjoin ℚ_[p] {ζ} := by
  obtain ⟨f, r, ζp, hf, hζp, hL⟩ := exists_le_unramifiedExtension_sup_cyclotomic (p := p) L
  have hpf1 : 1 ≤ p ^ f - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hp.out.one_lt)
  have hn : 1 ≤ (p ^ f - 1) * p ^ r := Nat.mul_pos hpf1 (pow_pos hp.out.pos r)
  refine ⟨(p ^ f - 1) * p ^ r, hn, fun {ζn} hζn ↦ ?_⟩
  rwa [← unramifiedExtension_sup_cyclotomic_eq hf r hζp hζn]

/-- **Theorem 1 (3) (Characterization of finite abelian extensions of `ℚ_[p]`)**:
for an arbitrary intermediate field `L ⊆ Ω` of an algebraically closed extension `Ω / ℚ_[p]`, the
following are equivalent:
(a) `L / ℚ_[p]` is finite abelian Galois;
(b) `L ⊆ ℚ_[p](ζ_n)` for some `n ≥ 1` and primitive `n`-th root of unity `ζ_n ∈ Ω`;
(c) `L ⊆ F(ζ_{p^r})` for some finite unramified intermediate field `F ⊆ Ω` over `ℚ_[p]`, `r : ℕ`,
and primitive `p ^ r`-th root of unity `ζ_{p^r} ∈ Ω`. -/
theorem tfae_finiteDimensional_isAbelianGalois_padic {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    [IsAlgClosed Ω] (L : IntermediateField ℚ_[p] Ω) :
    List.TFAE
      [FiniteDimensional ℚ_[p] L ∧ IsAbelianGalois ℚ_[p] L,
       ∃ (n : ℕ) (ζ : Ω), 1 ≤ n ∧ IsPrimitiveRoot ζ n ∧ L ≤ IntermediateField.adjoin ℚ_[p] {ζ},
       ∃ (F : IntermediateField ℚ_[p] Ω) (r : ℕ) (ζ : Ω),
         ∃ _ : FiniteDimensional ℚ_[p] F,
           let _ := finiteIntermediateFieldValuativeRel ℚ_[p] Ω F
           let _ := finiteIntermediateFieldTopology ℚ_[p] Ω F
           have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω F
           have _ := finiteIntermediateField_valuativeExtension ℚ_[p] Ω F
           IsUnramified ℚ_[p] F ∧ IsPrimitiveRoot ζ (p ^ r) ∧
             L ≤ F ⊔ IntermediateField.adjoin ℚ_[p] {ζ}] := by
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  tfae_have 1 → 3 := by
    rintro ⟨_, _⟩
    obtain ⟨f, r, ζ, _, hζ, hL⟩ := exists_le_unramifiedExtension_sup_cyclotomic (p := p) L
    let F := unramifiedExtension ℚ_[p] Ω f
    refine ⟨F, r, ζ, inferInstance, ?_, hζ, hL⟩
    let _ := finiteIntermediateFieldValuativeRel ℚ_[p] Ω F
    let _ := finiteIntermediateFieldTopology ℚ_[p] Ω F
    have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω F
    have _ := finiteIntermediateField_valuativeExtension ℚ_[p] Ω F
    exact isUnramified_unramifiedExtension
  tfae_have 3 → 2 := by
    rintro ⟨F, r, ζ, _, hFunr, hζ, hL⟩
    let _ := finiteIntermediateFieldValuativeRel ℚ_[p] Ω F
    let _ := finiteIntermediateFieldTopology ℚ_[p] Ω F
    have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω F
    have _ := finiteIntermediateField_valuativeExtension ℚ_[p] Ω F
    have hfpos : 1 ≤ Module.finrank ℚ_[p] F := Module.finrank_pos
    have hpf1 : 1 ≤ p ^ Module.finrank ℚ_[p] F - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow Module.finrank_pos.ne' hp.out.one_lt)
    have hn : 1 ≤ (p ^ Module.finrank ℚ_[p] F - 1) * p ^ r :=
      Nat.mul_pos hpf1 (pow_pos hp.out.pos r)
    have _ : NeZero (((p ^ Module.finrank ℚ_[p] F - 1) * p ^ r : ℕ) : Ω) :=
      ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    obtain ⟨ζn, hζn⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω
      ((p ^ Module.finrank ℚ_[p] F - 1) * p ^ r)
    refine ⟨_, ζn, hn, hζn, ?_⟩
    rwa [← unramified_intermediateField_sup_cyclotomic_eq F r hζ hζn]
  tfae_have 2 → 1 := by
    rintro ⟨n, ζ, hn, hζ, hL⟩
    have _ : NeZero n := ⟨by omega⟩
    let C := IntermediateField.adjoin ℚ_[p] {ζ}
    have _ : IsCyclotomicExtension {n} ℚ_[p] C :=
      hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
    have _ : FiniteDimensional ℚ_[p] C := IsCyclotomicExtension.finiteDimensional {n} ℚ_[p] C
    have _ : IsGalois ℚ_[p] C := IsCyclotomicExtension.isGalois {n} ℚ_[p] C
    let ζ' : C := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
    have hζ' : IsPrimitiveRoot ζ' n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    have _ : IsMulCommutative Gal(C/ℚ_[p]) :=
      ⟨⟨fun σ τ ↦ hζ'.autToPow_injective ℚ_[p] (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have _ : IsAbelianGalois ℚ_[p] C := {}
    have hLab : IsAbelianGalois ℚ_[p] L := .of_algHom (IntermediateField.inclusion hL)
    have hLfin : FiniteDimensional ℚ_[p] L :=
      Module.Finite.of_injective (IntermediateField.inclusion hL).toLinearMap
        (IntermediateField.inclusion hL).injective
    exact ⟨hLfin, hLab⟩
  tfae_finish

/-- **Corollary 1 (1) (Maximal abelian extension of `ℚ_[p]` as cyclotomic union)**:
inside an algebraically closed extension `Ω / ℚ_[p]`,
`(ℚ_[p])^{ab} = ℚ_[p](μ_∞(Ω)) = ⨆ n : ℕ+, ℚ_[p](μ_n(Ω))`. -/
theorem maximalAbelianExtension_padic_eq_adjoin_rootsOfUnity {Ω : Type*} [Field Ω]
    [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] :
    maximalAbelianExtension ℚ_[p] Ω =
      IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1} ∧
      maximalAbelianExtension ℚ_[p] Ω =
        ⨆ n : ℕ+, IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ (n : ℕ) = 1} := by
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have heq : IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1} =
      ⨆ n : ℕ+, IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ (n : ℕ) = 1} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨n, hn, hz⟩
      exact le_iSup (fun m : ℕ+ ↦ IntermediateField.adjoin ℚ_[p] {w : Ω | w ^ (m : ℕ) = 1})
        ⟨n, hn⟩ (IntermediateField.subset_adjoin _ _ hz)
    · refine iSup_le fun n ↦ IntermediateField.adjoin_le_iff.mpr fun z hz ↦
        IntermediateField.subset_adjoin _ _ ⟨n, n.pos, hz⟩
  have hmain : maximalAbelianExtension ℚ_[p] Ω =
      IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1} := by
    apply le_antisymm
    · intro x hx
      let Mab := maximalAbelianExtension ℚ_[p] Ω
      have _ : Normal ℚ_[p] Mab := IsGalois.to_normal
      have _ : Algebra.IsAlgebraic ℚ_[p] Mab := Normal.toIsAlgebraic
      let xM : Mab := ⟨x, hx⟩
      have hxint : IsIntegral ℚ_[p] xM := Algebra.IsIntegral.isIntegral xM
      have hxintΩ : IsIntegral ℚ_[p] x := hxint.map Mab.val
      let f := minpoly ℚ_[p] x
      have hfeq : minpoly ℚ_[p] xM = f := IntermediateField.minpoly_eq xM
      have hsplit : (f.map (algebraMap ℚ_[p] Mab)).Splits := by
        rw [← hfeq]
        exact (inferInstance : Normal ℚ_[p] Mab).splits xM
      have hfne : f ≠ 0 := minpoly.ne_zero hxintΩ
      let K : IntermediateField ℚ_[p] Ω := IntermediateField.adjoin ℚ_[p] (f.rootSet Ω)
      have hK_le : K ≤ Mab := by
        rw [IntermediateField.adjoin_le_iff, ← hsplit.image_rootSet Mab.val]
        exact fun _ ⟨yM, _, hy⟩ ↦ hy ▸ yM.property
      have _ : IsAbelianGalois ℚ_[p] K :=
        (TauCeti.le_maximalAbelianExtension_iff).mp hK_le
      have _ : FiniteDimensional ℚ_[p] K :=
        IntermediateField.finiteDimensional_adjoin fun z hz ↦
          (isAlgebraic_of_mem_rootSet hz).isIntegral
      obtain ⟨n, hn, hKn⟩ := exists_le_cyclotomic_of_isAbelianGalois (p := p) K
      have _ : NeZero ((n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
      have hxK : x ∈ K :=
        IntermediateField.subset_adjoin _ _ ((Polynomial.mem_rootSet_of_ne hfne).mpr
          (minpoly.aeval ℚ_[p] x))
      have hx_adjoin := hKn hζ hxK
      rw [adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one (by omega) hζ] at hx_adjoin
      have hmono : IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ n = 1} ≤
          IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ m : ℕ, 1 ≤ m ∧ z ^ m = 1} :=
        IntermediateField.adjoin_le_iff.mpr fun z hz ↦
          IntermediateField.subset_adjoin _ _ ⟨n, hn, hz⟩
      exact hmono hx_adjoin
    · rw [heq]
      refine iSup_le fun n ↦ ?_
      have _ : NeZero ((n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr n.ne_zero⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (n : ℕ)
      rw [← adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one n.ne_zero hζ]
      have htfae := (tfae_finiteDimensional_isAbelianGalois_padic (p := p)
        (IntermediateField.adjoin ℚ_[p] {ζ})).out 2 1
      obtain ⟨_, _⟩ := htfae.mp ⟨n, ζ, n.pos, hζ, le_rfl⟩
      exact IntermediateField.le_maximalAbelianExtension _
  exact ⟨hmain, hmain.trans heq⟩

/-- **Corollary 1 (2) (Maximal abelian extension as `ℚ_[p]^{unr}(μ_{p^∞})`)**:
inside an algebraically closed extension `Ω / ℚ_[p]`,
`(ℚ_[p])^{ab} = ℚ_[p]^{unr}(μ_{p^∞}(Ω)) = ⨆ f : ℕ+, ⨆ r : ℕ, F_f(μ_{p^r})`. -/
theorem maximalAbelianExtension_padic_eq_maximalUnramifiedExtension_sup_adjoin
    {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] :
    maximalAbelianExtension ℚ_[p] Ω =
      maximalUnramifiedExtension ℚ_[p] Ω ⊔
        IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ r : ℕ, z ^ p ^ r = 1} ∧
      maximalAbelianExtension ℚ_[p] Ω =
        ⨆ (f : ℕ+) (r : ℕ),
          unramifiedExtension ℚ_[p] Ω (f : ℕ) ⊔
            IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ p ^ r = 1} := by
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have heq : maximalUnramifiedExtension ℚ_[p] Ω ⊔
        IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ r : ℕ, z ^ p ^ r = 1} =
      ⨆ (f : ℕ+) (r : ℕ),
        unramifiedExtension ℚ_[p] Ω (f : ℕ) ⊔
          IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ p ^ r = 1} := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [maximalUnramifiedExtension_le_iff]
        intro f
        rcases eq_or_ne f 0 with rfl | hf
        · rw [unramifiedExtension_zero]
          exact bot_le
        · exact le_trans le_sup_left (le_iSup₂ (f := fun (f : ℕ+) (r : ℕ) ↦
            unramifiedExtension ℚ_[p] Ω (f : ℕ) ⊔
              IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ p ^ r = 1}) ⟨f, Nat.pos_of_ne_zero hf⟩ 0)
      · rw [IntermediateField.adjoin_le_iff]
        rintro z ⟨r, hz⟩
        refine le_iSup₂ (f := fun (f : ℕ+) (r : ℕ) ↦
          unramifiedExtension ℚ_[p] Ω (f : ℕ) ⊔
            IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ p ^ r = 1}) ⟨1, by decide⟩ r ?_
        exact (le_sup_right : IntermediateField.adjoin ℚ_[p] {w : Ω | w ^ p ^ r = 1} ≤
          unramifiedExtension ℚ_[p] Ω 1 ⊔
            IntermediateField.adjoin ℚ_[p] {w : Ω | w ^ p ^ r = 1})
          (IntermediateField.subset_adjoin _ _ hz)
    · refine iSup₂_le fun f r ↦ sup_le ?_ ?_
      · exact le_sup_of_le_left (unramifiedExtension_le_maximalUnramifiedExtension ℚ_[p] Ω f)
      · refine le_sup_of_le_right (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_)
        exact IntermediateField.subset_adjoin _ _ ⟨r, hz⟩
  rw [(maximalAbelianExtension_padic_eq_adjoin_rootsOfUnity (p := p)).left]
  have hmain : IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1} =
      maximalUnramifiedExtension ℚ_[p] Ω ⊔
        IntermediateField.adjoin ℚ_[p] {z : Ω | ∃ r : ℕ, z ^ p ^ r = 1} := by
    rw [heq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨n, hn, hz⟩
      have _ : NeZero ((n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
      obtain ⟨ζn, hζn⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
      set r := padicValNat p n
      set m := n / p ^ r
      have hn0 : n ≠ 0 := by omega
      have hdvd : p ^ r ∣ n := by
        rw [show r = multiplicity p n from Nat.padicValNat_def]
        exact pow_multiplicity_dvd p n
      have hnm : n = m * p ^ r := (Nat.div_mul_cancel hdvd).symm
      have hm0 : m ≠ 0 := fun h ↦ hn0 (by rw [hnm, h, zero_mul])
      have hfpos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
      have _ : NeZero ((p ^ r : ℕ) : Ω) :=
        ⟨Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)⟩
      obtain ⟨ζp, hζp⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ r)
      have hle := cyclotomic_le_unramifiedExtension_sup_cyclotomic hn hζn hζp
      have hz_mem : z ∈ IntermediateField.adjoin ℚ_[p] {ζn} := by
        rw [adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one (by omega) hζn]
        exact IntermediateField.subset_adjoin _ _ hz
      have hz_sup := hle hz_mem
      rw [adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one (pow_ne_zero r hp.out.ne_zero) hζp] at hz_sup
      exact le_iSup₂ (f := fun (f : ℕ+) (r : ℕ) ↦
        unramifiedExtension ℚ_[p] Ω (f : ℕ) ⊔
          IntermediateField.adjoin ℚ_[p] {z : Ω | z ^ p ^ r = 1}) ⟨m.totient, hfpos⟩ r hz_sup
    · refine iSup₂_le fun f r ↦ ?_
      have _ : NeZero ((p ^ r : ℕ) : Ω) :=
        ⟨Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)⟩
      obtain ⟨ζp, hζp⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ r)
      have hn0 : (p ^ (f : ℕ) - 1) * p ^ r ≠ 0 := mul_ne_zero
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow f.ne_zero hp.out.one_lt))
        (pow_ne_zero r hp.out.ne_zero)
      have _ : NeZero (((p ^ (f : ℕ) - 1) * p ^ r : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hn0⟩
      obtain ⟨ζn, hζn⟩ :=
        HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω ((p ^ (f : ℕ) - 1) * p ^ r)
      rw [← adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one (pow_ne_zero r hp.out.ne_zero) hζp,
        unramifiedExtension_sup_cyclotomic_eq f.pos r hζp hζn,
        adjoin_isPrimitiveRoot_eq_adjoin_pow_eq_one hn0 hζn]
      exact IntermediateField.adjoin_le_iff.mpr fun z hz ↦
        IntermediateField.subset_adjoin _ _ ⟨_, Nat.pos_of_ne_zero hn0, hz⟩
  exact ⟨hmain, hmain.trans heq⟩

/-- **Corollary 2 (1) (Abstract embedding form, cyclotomic target)**:
for any abstract finite abelian Galois extension `L / ℚ_[p]`, there exists `n ≥ 1` such that `L`
admits a `ℚ_[p]`-algebra embedding into any `n`-th cyclotomic extension `C / ℚ_[p]`. -/
theorem exists_nonempty_algHom_cyclotomic {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois ℚ_[p] L] :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (C : Type*) [Field C] [Algebra ℚ_[p] C]
      [IsCyclotomicExtension {n} ℚ_[p] C], Nonempty (L →ₐ[ℚ_[p]] C) := by
  let Ω := AlgebraicClosure ℚ_[p]
  have _ : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  let ι : L →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let L' : IntermediateField ℚ_[p] Ω := ι.fieldRange
  let eL : L ≃ₐ[ℚ_[p]] L' := ι.equivFieldRange
  have _ : FiniteDimensional ℚ_[p] L' := eL.toLinearEquiv.finiteDimensional
  have _ : IsAbelianGalois ℚ_[p] L' := IsAbelianGalois.of_algHom eL.symm.toAlgHom
  obtain ⟨n, hn, hLn⟩ := exists_le_cyclotomic_of_isAbelianGalois (p := p) L'
  refine ⟨n, hn, fun C _ _ _ ↦ ?_⟩
  have _ : NeZero n := ⟨by omega⟩
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have _ : NeZero ((n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  have _ : IsCyclotomicExtension {n} ℚ_[p] E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have _ : IsSplittingField ℚ_[p] E (X ^ n - 1 : ℚ_[p][X]) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ_[p] E
  have _ : IsSplittingField ℚ_[p] C (X ^ n - 1 : ℚ_[p][X]) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ_[p] C
  let ψ : E ≃ₐ[ℚ_[p]] C :=
    (IsSplittingField.algEquiv E (X ^ n - 1 : ℚ_[p][X])).trans
      (IsSplittingField.algEquiv C (X ^ n - 1 : ℚ_[p][X])).symm
  exact ⟨(ψ.toAlgHom.comp (IntermediateField.inclusion (hLn hζ))).comp eL.toAlgHom⟩

/-- **Corollary 2 (2) (Abstract embedding form, unramified + `p`-power cyclotomic target)**:
for any abstract finite abelian Galois extension `L / ℚ_[p]`, there exist a finite unramified
extension `F / ℚ_[p]` and an integer `r : ℕ` such that `L` admits a `ℚ_[p]`-algebra embedding into
any `p ^ r`-th cyclotomic extension `K / F`. -/
theorem exists_unramified_nonempty_algHom_cyclotomic {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois ℚ_[p] L] :
    ∃ (F : Type) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
      (_ : IsNonarchimedeanLocalField F) (_ : Algebra ℚ_[p] F) (_ : ValuativeExtension ℚ_[p] F)
      (_ : FiniteDimensional ℚ_[p] F) (_ : IsUnramified ℚ_[p] F) (r : ℕ),
      ∀ (K : Type*) [Field K] [Algebra F K] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] F K]
        [IsCyclotomicExtension {p ^ r} F K], Nonempty (L →ₐ[ℚ_[p]] K) := by
  let Ω := AlgebraicClosure ℚ_[p]
  have _ : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  let ι : L →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let L' : IntermediateField ℚ_[p] Ω := ι.fieldRange
  let eL : L ≃ₐ[ℚ_[p]] L' := ι.equivFieldRange
  have _ : FiniteDimensional ℚ_[p] L' := eL.toLinearEquiv.finiteDimensional
  have _ : IsAbelianGalois ℚ_[p] L' := IsAbelianGalois.of_algHom eL.symm.toAlgHom
  obtain ⟨f, r, ζ, _, hζ, hL'⟩ := exists_le_unramifiedExtension_sup_cyclotomic (p := p) L'
  let F := unramifiedExtension ℚ_[p] Ω f
  let _ : ValuativeRel F := finiteIntermediateFieldValuativeRel ℚ_[p] Ω F
  let _ : TopologicalSpace F := finiteIntermediateFieldTopology ℚ_[p] Ω F
  have _ : IsNonarchimedeanLocalField F :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω F
  have _ : ValuativeExtension ℚ_[p] F := finiteIntermediateField_valuativeExtension ℚ_[p] Ω F
  have _ : IsUnramified ℚ_[p] F := isUnramified_unramifiedExtension
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, r, fun K _ _ _ _ _ ↦ ?_⟩
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let _ : Algebra F Ω := F.val.toAlgebra
  have _ : IsScalarTower ℚ_[p] F Ω := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let EF : IntermediateField F Ω := IntermediateField.adjoin F {ζ}
  have _ : IsCyclotomicExtension {p ^ r} F EF := hζ.intermediateField_adjoin_isCyclotomicExtension F
  have _ : IsSplittingField F EF (X ^ p ^ r - 1 : F[X]) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (p ^ r) F EF
  have _ : IsSplittingField F K (X ^ p ^ r - 1 : F[X]) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (p ^ r) F K
  let ψ : EF →ₐ[ℚ_[p]] K :=
    ((IsSplittingField.algEquiv EF (X ^ p ^ r - 1 : F[X])).trans
      (IsSplittingField.algEquiv K (X ^ p ^ r - 1 : F[X])).symm).toAlgHom.restrictScalars ℚ_[p]
  have hL'EF : ∀ x ∈ L', x ∈ EF := by
    intro x hx
    have hE_le : F ⊔ IntermediateField.adjoin ℚ_[p] {ζ} ≤ EF.restrictScalars ℚ_[p] := by
      refine sup_le (fun y hy ↦ (algebraMap F EF ⟨y, hy⟩).property) ?_
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.mem_adjoin_simple_self F ζ
    exact hE_le (hL' hx)
  let emb : L' →ₐ[ℚ_[p]] EF :=
    { toFun := fun x ↦ ⟨x.val, hL'EF x.val x.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact ⟨(ψ.comp emb).comp eL.toAlgHom⟩

end MainTheorem

/-! ### Non-vacuity and concrete boundary checks -/

section Examples

private example : unitFiltration ℚ_[2] 1 = unitFiltration ℚ_[2] 0 :=
  unitFiltration_padic_two_one_eq_zero

private example :
    @normGroup ℚ_[2] ↥(IntermediateField.adjoin ℚ_[2] {(1 : AlgebraicClosure ℚ_[2])}) _ _ _
      (isAbelianGalois_cyclotomic_prime_pow_padic (p := 2) 0 (by simp)).left = ⊤ := by
  have h1 : IsPrimitiveRoot (1 : AlgebraicClosure ℚ_[2]) (2 ^ 0) := by simp
  have h := normGroup_cyclotomic_prime_pow_padic (p := 2) 0 h1
  exact h.trans (by
    rw [sup_comm]
    exact unitFiltration_zero_sup_zpowers_eq_top (normalizedValuation_natCast_unit 2))

end Examples

end

end PaperLib.NumberTheory.ClassFieldTheory
