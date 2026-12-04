/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.ContinuousKummer
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.TateTwistModules
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic

/-!
# Unramified-Outside-`S` Cyclotomic Character, Tate Twists, and Direct-Limit Kummer Sequence

This module constructs the unramified-outside-`S` `p`-adic cyclotomic character and Tate-twist
modules over `G_{F, S}`, proves the direct-limit degree-`1` Kummer short exact sequence for
`S`-integers, and provides a global non-vacuity witness over `F = ℚ`, all unconditionally under
standard Lean axioms:

1. **Unramified-outside-`S` `p`-adic cyclotomic character**: for a number field `F` and a set `S`
   of finite places such that no prime outside `S` divides `p`, the `p`-adic cyclotomic character
   factors through `G_{F, S} = Gal(F_S / F)` as `unramifiedCyclotomicCharacter`, yielding the
   Tate-twist modules `ℤ_p(i)`, `ℚ_p(i)`, `(ℤ / p^n ℤ)(i)`, and `(ℚ_p / ℤ_p)(i)` over `G_{F, S}`,
   together with `H⁰_cont(G_{ℚ, S}, ℤ_p(i)) = 0` and
   `H¹_cont(G_{ℚ, S}, ℤ_p(i))_tors ≃+ ZMod (w_i^{(p)}(ℚ))` for every `i ≠ 0`.
2. **Direct-limit `S`-integer Kummer exact sequence**: establishes
   `0 → Rˣ ⊗[ℤ] (ℚ_p / ℤ_p) → colim_k H¹_cont(G_{F, S}, μ_{p^k}) → ClassGroup(R)[p^∞] → 0`
   for `R = S.integer F`, complementing the inverse-limit sequence in `ContinuousKummer`.
3. **Global non-vacuity witness**: witnesses joint satisfiability of all global Kummer hypotheses
   over `F = ℚ` for every prime `p`.

## Main definitions

- `PaperLib.NumberTheory.JannsenCohomology.unramifiedCyclotomicCharacter`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedTateTwistModPow`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedTateTwistPadicInt`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedTateTwistPadic`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedTateTwistPadicDiv`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedTateTwistH1TorsionEquivZModRat`
- `PaperLib.NumberTheory.JannsenCohomology.unramifiedKummerH1DirectMap`

## Main results

- `JannsenCohomology.subsingleton_contCohomologyZero_unramifiedTateTwistPadicInt_rat`
- `PaperLib.NumberTheory.JannsenCohomology.directLimitSUnitsKummerShortExact`

## References

* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapters VII–VIII.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti NumberField IsDedekindDomain
open scoped TensorProduct

/-! ## Section 1: Unramified-Outside-`S` `p`-Adic Cyclotomic Character over `G_{F, S}` -/

section UnramifiedCyclotomic

variable {F : Type} [Field F] [NumberField F]
  (τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (S : Set (HeightOneSpectrum (𝓞 F)))

private lemma localCyclotomicCharacter_eq_one_of_mem_inertiaNormalSubgroup
    (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal)
    {g : AbsoluteGaloisGroup F} (hg : g ∈ inertiaNormalSubgroup τ S) :
    continuousLocalCyclotomicCharacter p F ((absoluteGaloisGroupRestrictEquiv F).symm g) = 1 := by
  set u : ℤ_[p]ˣ :=
    continuousLocalCyclotomicCharacter p F ((absoluteGaloisGroupRestrictEquiv F).symm g)
  have hmem : ∀ k : ℕ, u ∈ unitsPrincipal p k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; rw [unitsPrincipal_zero]; trivial
    rw [mem_unitsPrincipal_iff_toZModPow]
    have hpk : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (p ^ k)
    have hsep : IsSeparable F (ζ : AlgebraicClosure F) := Algebra.IsSeparable.isSeparable F _
    let ζS : SeparableClosure F := ⟨ζ, hsep⟩
    have hζS_pow : ζS ^ (p ^ k) = 1 := Subtype.ext hζ.pow_eq_one
    have hζS_ne : ζS ≠ 0 := fun h0 ↦ hζ.ne_zero (NeZero.ne (p ^ k))
      (by simpa [ζS] using congrArg Subtype.val h0)
    let ζU : (SeparableClosure F)ˣ := Units.mk0 ζS hζS_ne
    let x : KummerCoeff F (p ^ k) :=
      Additive.ofMul ⟨ζU, (mem_rootsOfUnity (p ^ k) ζU).2 (Units.ext hζS_pow)⟩
    have hfix := inertiaNormalSubgroup_smul_kummerCoeff τ S
      (prime_pow_notMem_ideal_of_notMem S hSp k) hg x
    have hfix_val : g ζS = ζS := by
      have h1 := congrArg (fun y : KummerCoeff F (p ^ k) ↦
        ((y.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)) hfix
      simpa [x, ζU] using h1
    have hσ_fix : ((absoluteGaloisGroupRestrictEquiv F).symm g).toRingEquiv
        (ζ : AlgebraicClosure F) = ζ := by
      have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g ζS
      rw [hfix_val] at hcoe
      exact hcoe
    have hspec := cyclotomicCharacter.spec (L := AlgebraicClosure F) p
      ((absoluteGaloisGroupRestrictEquiv F).symm g).toRingEquiv (ζ : AlgebraicClosure F)
      hζ.pow_eq_one
    rw [← localCyclotomicCharacter_apply, ← continuousLocalCyclotomicCharacter_apply] at hspec
    change ((absoluteGaloisGroupRestrictEquiv F).symm g).toRingEquiv (ζ : AlgebraicClosure F) =
      (ζ : AlgebraicClosure F) ^ (PadicInt.toZModPow k (u : ℤ_[p])).val at hspec
    rw [hσ_fix] at hspec
    have hpow1 : (ζ : AlgebraicClosure F) ^ (PadicInt.toZModPow k (u : ℤ_[p])).val =
        (ζ : AlgebraicClosure F) ^ 1 := by
      rw [pow_one]; exact hspec.symm
    have hval : (PadicInt.toZModPow k (u : ℤ_[p])).val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk) hpow1
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow k (u : ℤ_[p])), hval, Nat.cast_one]
  have hbot : u ∈ (⊥ : Subgroup ℤ_[p]ˣ) := by
    rw [← iInf_unitsPrincipal_eq_bot (p := p)]
    exact Subgroup.mem_iInf.2 hmem
  exact Subgroup.mem_bot.1 hbot

/-- The `p`-adic cyclotomic character on `G_{F, S}` whenever no prime outside `S` divides `p`. -/
def unramifiedCyclotomicCharacter (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    GaloisGroupUnramifiedOutside τ S →ₜ* ℤ_[p]ˣ where
  toMonoidHom := QuotientGroup.lift (inertiaNormalSubgroup τ S)
    ((continuousLocalCyclotomicCharacter p F).toMonoidHom.comp
      (absoluteGaloisGroupRestrictEquiv F).symm.toMonoidHom)
    fun g hg ↦ localCyclotomicCharacter_eq_one_of_mem_inertiaNormalSubgroup τ S p hSp hg
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk (inertiaNormalSubgroup τ S)).continuous_iff]
    exact (continuousLocalCyclotomicCharacter p F).continuous.comp
      (absoluteGaloisGroupRestrictEquiv F).symm.continuous

@[simp]
theorem unramifiedCyclotomicCharacter_mk (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (g : AbsoluteGaloisGroup F) :
    unramifiedCyclotomicCharacter τ S p hSp (QuotientGroup.mk g) =
      continuousLocalCyclotomicCharacter p F ((absoluteGaloisGroupRestrictEquiv F).symm g) := by
  rfl

/-- `(ℤ / p^n ℤ)(i)` as a discrete continuous `G_{F, S}`-module. -/
abbrev unramifiedTateTwistModPow (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (i : ℤ) (n : ℕ) : Type :=
  TateTwistModPow p (unramifiedCyclotomicCharacter τ S p hSp) i n

/-- `ℤ_p(i)` as a topological `G_{F, S}`-module. -/
abbrev unramifiedTateTwistPadicInt (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (i : ℤ) : Type :=
  TateTwistPadicInt p (unramifiedCyclotomicCharacter τ S p hSp) i

/-- `ℚ_p(i)` as a topological `G_{F, S}`-module. -/
abbrev unramifiedTateTwistPadic (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (i : ℤ) : Type :=
  TateTwistPadic p (unramifiedCyclotomicCharacter τ S p hSp) i

/-- `(ℚ_p / ℤ_p)(i)` as a discrete continuous `G_{F, S}`-module. -/
abbrev unramifiedTateTwistPadicDiv (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (i : ℤ) : Type :=
  TateTwistPadicDiv p (unramifiedCyclotomicCharacter τ S p hSp) i

attribute [-instance] DivisionRing.toRatAlgebra in
private lemma cyclotomicWeightExp_unramified_rat
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 ℚ) ∉ v.asIdeal) {i : ℤ} (hi : i ≠ 0) :
    cyclotomicWeightExp p (unramifiedCyclotomicCharacter τ S p hSp) i =
      cyclotomicWeightExp p (continuousLocalCyclotomicCharacter p ℚ) i := by
  have hiff : ∀ k : ℕ,
      (∀ g : GaloisGroupUnramifiedOutside τ S,
        unramifiedCyclotomicCharacter τ S p hSp g ^ i ∈ unitsPrincipal p k) ↔
      (∀ σ : Field.absoluteGaloisGroup ℚ,
        continuousLocalCyclotomicCharacter p ℚ σ ^ i ∈ unitsPrincipal p k) := fun k ↦ by
    refine ⟨fun h σ ↦ ?_, fun h g ↦ ?_⟩
    · have h1 := h (QuotientGroup.mk (absoluteGaloisGroupRestrictEquiv ℚ σ))
      rwa [unramifiedCyclotomicCharacter_mk, ContinuousMulEquiv.symm_apply_apply] at h1
    · induction g using QuotientGroup.induction_on with
      | H g₀ =>
        rw [unramifiedCyclotomicCharacter_mk]
        exact h ((absoluteGaloisGroupRestrictEquiv ℚ).symm g₀)
  obtain ⟨σ₀, hσ₀⟩ := exists_localCyclotomicCharacter_rat_zpow_ne_one p hi
  set e := cyclotomicWeightExp p (continuousLocalCyclotomicCharacter p ℚ) i
  have hall : ∀ σ : Field.absoluteGaloisGroup ℚ,
      continuousLocalCyclotomicCharacter p ℚ σ ^ i ∈ unitsPrincipal p e := fun σ ↦ by
    rw [mem_unitsPrincipal_iff]
    exact (pow_dvd_sub_one_iff_le_cyclotomicWeightExp
      (continuousLocalCyclotomicCharacter p ℚ) i ⟨σ₀, hσ₀⟩ e).2 le_rfl σ
  have hex : ∃ σ : Field.absoluteGaloisGroup ℚ,
      continuousLocalCyclotomicCharacter p ℚ σ ^ i ∉ unitsPrincipal p (e + 1) := by
    by_contra hall'
    push Not at hall'
    have hle : e + 1 ≤ e :=
      (pow_dvd_sub_one_iff_le_cyclotomicWeightExp
        (continuousLocalCyclotomicCharacter p ℚ) i ⟨σ₀, hσ₀⟩ (e + 1)).1
        fun τ' ↦ (mem_unitsPrincipal_iff (p := p)).1 (hall' τ')
    omega
  exact cyclotomicWeightExp_eq_of_mem_of_exists_notMem
    (unramifiedCyclotomicCharacter τ S p hSp) i ((hiff e).2 hall)
    (by
      obtain ⟨τ', hτ'⟩ := hex
      exact ⟨QuotientGroup.mk (absoluteGaloisGroupRestrictEquiv ℚ τ'), by
        rwa [unramifiedCyclotomicCharacter_mk, ContinuousMulEquiv.symm_apply_apply]⟩)

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Vanishing of `H⁰_cont(G_{ℚ, S}, ℤ_p(i))` for every prime `p`, every `S` containing `p`, and
every nonzero twist `i : ℤ`. -/
theorem subsingleton_contCohomologyZero_unramifiedTateTwistPadicInt_rat
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 ℚ) ∉ v.asIdeal) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (unramifiedTateTwistPadicInt τ S p hSp i) 0) := by
  obtain ⟨σ, hσ⟩ := exists_localCyclotomicCharacter_rat_zpow_ne_one p hi
  exact subsingleton_contCohomologyZero_tateTwistPadicInt _ i
    ⟨QuotientGroup.mk (absoluteGaloisGroupRestrictEquiv ℚ σ), by
      rwa [unramifiedCyclotomicCharacter_mk, ContinuousMulEquiv.symm_apply_apply]⟩

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Torsion of `H¹_cont(G_{ℚ, S}, ℤ_p(i))` equals `ZMod (w_i^{(p)}(ℚ))` for every `i ≠ 0`. -/
def unramifiedTateTwistH1TorsionEquivZModRat
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 ℚ) ∉ v.asIdeal) {i : ℤ} (hi : i ≠ 0) :
    AddCommGroup.torsion (contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (unramifiedTateTwistPadicInt τ S p hSp i) 1) ≃+
      ZMod (cyclotomicWeightModulus p (continuousLocalCyclotomicCharacter p ℚ) i) :=
  let hχ : ∃ g : GaloisGroupUnramifiedOutside τ S,
      unramifiedCyclotomicCharacter τ S p hSp g ^ i ≠ 1 := by
    obtain ⟨σ, hσ⟩ := exists_localCyclotomicCharacter_rat_zpow_ne_one p hi
    exact ⟨QuotientGroup.mk (absoluteGaloisGroupRestrictEquiv ℚ σ), by
      rwa [unramifiedCyclotomicCharacter_mk, ContinuousMulEquiv.symm_apply_apply]⟩
  (tateTwistH1TorsionEquivZMod (unramifiedCyclotomicCharacter τ S p hSp) i hχ).trans
    (AddEquiv.cast (by
      rw [cyclotomicWeightModulus_def, cyclotomicWeightModulus_def,
        cyclotomicWeightExp_unramified_rat τ S p hSp hi]))

end UnramifiedCyclotomic

/-! ## Section 2: Direct-Limit `S`-Integer Kummer Sequence and Global Non-Vacuity Witness -/

section DirectLimitHelpers

private lemma modPowDirect_neZero (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private def modPowQMk (p : ℕ) {M : Type*} [AddCommGroup M] (k : ℕ) :
    M →+ (M ⧸ pPowSubmodule p M k) :=
  (pPowSubmodule p M k).mkQ.toAddMonoidHom

private lemma modPowQMk_eq_iff (p : ℕ) {M : Type*} [AddCommGroup M] (k : ℕ) (a b : M) :
    modPowQMk p k a = modPowQMk p k b ↔ ∃ y : M, p ^ k • y = a - b :=
  (Submodule.Quotient.eq _).trans (mem_pPowSubmodule_iff p k (a - b))

private def modPowQLift (p : ℕ) {M N : Type*} [AddCommGroup M] [AddCommGroup N] (k : ℕ)
    (f : M →+ N) (hf : ∀ m : M, f (p ^ k • m) = 0) : (M ⧸ pPowSubmodule p M k) →+ N :=
  (Submodule.liftQ (pPowSubmodule p M k) f.toIntLinearMap fun x hx ↦ by
    obtain ⟨y, rfl⟩ := (mem_pPowSubmodule_iff p k x).1 hx
    exact hf y).toAddMonoidHom

private def modPowQDirectMap (p : ℕ) (M : Type*) [AddCommGroup M] (i j : ℕ) (h : i ≤ j) :
    (M ⧸ pPowSubmodule p M i) →+ (M ⧸ pPowSubmodule p M j) :=
  modPowQLift p i
    { toFun := fun m ↦ modPowQMk p j (p ^ (j - i) • m)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' := fun _ _ ↦ by rw [smul_add, map_add] }
    fun y ↦ (modPowQMk_eq_iff p j _ 0).2 ⟨y, by
      rw [sub_zero, ← mul_smul, ← pow_add, Nat.sub_add_cancel h]⟩

private local instance instDirectedSystemModPowQ (p : ℕ) (M : Type*) [AddCommGroup M] :
    DirectedSystem (fun k ↦ M ⧸ pPowSubmodule p M k) (fun i j h ↦ modPowQDirectMap p M i j h) where
  map_self i x := by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      change modPowQMk p i (p ^ (i - i) • m) = modPowQMk p i m
      rw [Nat.sub_self, pow_zero, one_smul]
  map_map i j k hkj hji x := by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      change modPowQMk p i (p ^ (i - j) • (p ^ (j - k) • m)) = modPowQMk p i (p ^ (i - k) • m)
      rw [← mul_smul, ← pow_add, Nat.sub_add_sub_cancel hji hkj]

private lemma padic_mul_pow_norm_le_one_utk (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {k : ℕ}
    (hk : (-x.valuation).toNat ≤ k) : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, mul_zero, norm_zero]; exact zero_le_one
  · rw [Padic.norm_le_one_iff_val_nonneg,
      Padic.valuation_mul (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hx,
      Padic.valuation_pow, Padic.valuation_p, mul_one]; omega

private lemma mem_padicIntRange_iff_utk (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    x ∈ (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

private def directLimitModPowQEquivTensor (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] :
    AddCommGroup.DirectLimit (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) ≃+
      M ⊗[ℤ] PadicDiv p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let qMk (x : ℚ_[p]) : PadicDiv p := QuotientAddGroup.mk x
  let φ : AddCommGroup.DirectLimit (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) →+
      M ⊗[ℤ] PadicDiv p :=
    AddCommGroup.DirectLimit.lift _ _ _ (fun k ↦ modPowQLift p k
      ⟨⟨fun m ↦ m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ))), TensorProduct.zero_tmul _ _⟩,
        fun _ _ ↦ TensorProduct.add_tmul _ _ _⟩ fun y ↦ by
        change (p ^ k • y) ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ))) = 0
        rw [← natCast_zsmul, TensorProduct.smul_tmul]
        have h0 : ((p ^ k : ℕ) : ℤ) • qMk ((p : ℚ_[p]) ^ (-(k : ℤ))) = 0 := by
          change QuotientAddGroup.mk (((p ^ k : ℕ) : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ))) =
            (0 : PadicDiv p)
          rw [QuotientAddGroup.eq_zero_iff, mem_padicIntRange_iff_utk, zsmul_eq_mul,
            Int.cast_natCast, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel,
            zpow_zero, norm_one]
        rw [h0, TensorProduct.tmul_zero]) fun i j hij x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H m =>
        change (p ^ (j - i) • m) ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(j : ℤ))) =
          m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(i : ℤ)))
        rw [← natCast_zsmul, TensorProduct.smul_tmul]; congr 1
        change QuotientAddGroup.mk (((p ^ (j - i) : ℕ) : ℤ) • (p : ℚ_[p]) ^ (-(j : ℤ))) = _
        congr 1; rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hp0]
        congr 1; omega
  let step (m : M) (k : ℕ) (x : ℚ_[p]) (hx : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :=
    AddCommGroup.DirectLimit.of (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) k
      (((PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * x) hx)).val : ℤ) •
        modPowQMk p k m)
  have hstep_eq (m : M) (x : ℚ_[p]) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
      (h₁ : ‖(p : ℚ_[p]) ^ k₁ * x‖ ≤ 1) (h₂ : ‖(p : ℚ_[p]) ^ k₂ * x‖ ≤ 1) :
      step m k₁ x h₁ = step m k₂ x h₂ := by
    have := modPowDirect_neZero p k₁; have := modPowDirect_neZero p k₂
    let z₁ := Padic.lift ((p : ℚ_[p]) ^ k₁ * x) h₁; let z₂ := Padic.lift ((p : ℚ_[p]) ^ k₂ * x) h₂
    have hz : z₂ = (p : ℤ_[p]) ^ (k₂ - k₁) * z₁ := PadicInt.ext (by
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_lift,
        PadicInt.coe_lift, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk])
    obtain ⟨r, hr⟩ := padicInt_eq_toZModPow_add p k₁ z₁
    have hdiff_z : z₂ - (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p])) =
        (p : ℤ_[p]) ^ k₂ * r := by
      calc z₂ - (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p]))
          = (p : ℤ_[p]) ^ (k₂ - k₁) * (((PadicInt.toZModPow k₁ z₁).val : ℤ_[p]) +
              (p : ℤ_[p]) ^ k₁ * r) -
            (p : ℤ_[p]) ^ (k₂ - k₁) * ((PadicInt.toZModPow k₁ z₁).val : ℤ_[p]) := by
              rw [hz, ← hr, Nat.cast_mul, Nat.cast_pow]
        _ = (p : ℤ_[p]) ^ (k₂ - k₁) * ((p : ℤ_[p]) ^ k₁ * r) := by
              rw [mul_add, add_sub_cancel_left]
        _ = (p : ℤ_[p]) ^ k₂ * r := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    have hz2 : PadicInt.toZModPow k₂ z₂ =
        PadicInt.toZModPow k₂ (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p])) :=
      ((PadicInt.toZModPow_eq_iff_dvd_sub k₂).2 ⟨r, hdiff_z⟩).symm
    dsimp only [step]
    rw [← AddCommGroup.DirectLimit.of_f (hij := hk)]; congr 1
    rw [map_zsmul]; change ((PadicInt.toZModPow k₁ z₁).val : ℤ) •
        modPowQMk p k₂ (p ^ (k₂ - k₁) • m) =
      ((PadicInt.toZModPow k₂ z₂).val : ℤ) • modPowQMk p k₂ m
    rw [← natCast_zsmul, map_zsmul, smul_smul, mul_comm]
    exact zsmul_mk_modPow_eq_of_zmod_eq p k₂ (by
      rw [hz2, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, Nat.cast_mul]) m
  let ψMap (m : M) : PadicDiv p →ₗ[ℤ]
      AddCommGroup.DirectLimit (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) :=
    (QuotientAddGroup.lift (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range
      { toFun := fun x ↦ step m (-x.valuation).toNat x (padic_mul_pow_norm_le_one_utk p x le_rfl)
        map_zero' := by
          have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
          change step m _ 0 _ = 0
          rw [← hstep_eq m 0 (Nat.zero_le _) h0 (padic_mul_pow_norm_le_one_utk p 0 le_rfl)]
          have hmk0 : modPowQMk p 0 m = 0 :=
            (modPowQMk_eq_iff p 0 m 0).2 ⟨m, by rw [sub_zero, pow_zero, one_smul]⟩
          dsimp only [step]; rw [hmk0, zsmul_zero, map_zero]
        map_add' := fun x y ↦ by
          let k := max ((-x.valuation).toNat)
            (max ((-y.valuation).toNat) ((-(x + y).valuation).toNat))
          have hkx : (-x.valuation).toNat ≤ k := le_max_left _ _
          have hky : (-y.valuation).toNat ≤ k := (le_max_left _ _).trans (le_max_right _ _)
          have hkxy : (-(x + y).valuation).toNat ≤ k := (le_max_right _ _).trans (le_max_right _ _)
          have hx := padic_mul_pow_norm_le_one_utk p x hkx
          have hy := padic_mul_pow_norm_le_one_utk p y hky
          have hxy := padic_mul_pow_norm_le_one_utk p (x + y) hkxy
          rw [hstep_eq m (x + y) hkxy _ hxy, hstep_eq m x hkx _ hx, hstep_eq m y hky _ hy]
          dsimp only [step]; rw [← map_add]; congr 1
          have := modPowDirect_neZero p k; rw [← add_zsmul]
          have hlift : Padic.lift ((p : ℚ_[p]) ^ k * (x + y)) hxy =
              Padic.lift ((p : ℚ_[p]) ^ k * x) hx + Padic.lift ((p : ℚ_[p]) ^ k * y) hy :=
            PadicInt.ext (by rw [PadicInt.coe_add, PadicInt.coe_lift, PadicInt.coe_lift,
              PadicInt.coe_lift, mul_add])
          exact zsmul_mk_modPow_eq_of_zmod_eq p k (by
            rw [hlift, map_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]) m }
      fun x hx ↦ by
        have h0 : ‖(p : ℚ_[p]) ^ 0 * x‖ ≤ 1 := by
          rw [pow_zero, one_mul]; exact (mem_padicIntRange_iff_utk p x).1 hx
        change step m (-x.valuation).toNat x (padic_mul_pow_norm_le_one_utk p x le_rfl) = 0
        rw [← hstep_eq m x (Nat.zero_le _) h0 (padic_mul_pow_norm_le_one_utk p x le_rfl)]
        have hmk0 : modPowQMk p 0 m = 0 :=
          (modPowQMk_eq_iff p 0 m 0).2 ⟨m, by rw [sub_zero, pow_zero, one_smul]⟩
        dsimp only [step]; rw [hmk0, zsmul_zero, map_zero]).toIntLinearMap
  let ψ : M ⊗[ℤ] PadicDiv p →ₗ[ℤ]
      AddCommGroup.DirectLimit (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) :=
    TensorProduct.lift
      { toFun := ψMap
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun y ↦ by
          induction y using QuotientAddGroup.induction_on with
          | H x => change step (m₁ + m₂) _ x _ = step m₁ _ x _ + step m₂ _ x _
                   dsimp only [step]; rw [← map_add]; congr 1; rw [map_add, zsmul_add]
        map_smul' := fun r m ↦ LinearMap.ext fun y ↦ by
          induction y using QuotientAddGroup.induction_on with
          | H x =>
            change step (r • m) _ x _ = r • step m _ x _
            dsimp only [step]
            rw [map_zsmul (modPowQMk p _), zsmul_comm,
              map_zsmul (AddCommGroup.DirectLimit.of
                (fun k ↦ M ⧸ pPowSubmodule p M k) (modPowQDirectMap p M) _)] }
  refine AddEquiv.ofBijective φ (Function.bijective_iff_has_inverse.2 ⟨ψ, fun z ↦ ?_, fun t ↦ ?_⟩)
  · induction z using AddCommGroup.DirectLimit.induction_on with
    | ih k q =>
      induction q using Submodule.Quotient.induction_on with
      | H m =>
        rw [AddCommGroup.DirectLimit.lift_of]
        change step m _ ((p : ℚ_[p]) ^ (-(k : ℤ))) _ =
          AddCommGroup.DirectLimit.of _ _ k (modPowQMk p k m)
        have h1 : ‖(p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))‖ ≤ 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, norm_one]
        have hk : (-((p : ℚ_[p]) ^ (-(k : ℤ))).valuation).toNat ≤ k := by
          rw [Padic.valuation_zpow, Padic.valuation_p, mul_one, neg_neg, Int.toNat_natCast]
        rw [hstep_eq m ((p : ℚ_[p]) ^ (-(k : ℤ))) hk _ h1]
        have hlift : Padic.lift ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))) h1 = 1 :=
          PadicInt.ext (by rw [PadicInt.coe_lift, PadicInt.coe_one, ← zpow_natCast,
            ← zpow_add₀ hp0, add_neg_cancel, zpow_zero])
        dsimp only [step]; rw [hlift]; congr 1; have := modPowDirect_neZero p k
        exact (zsmul_mk_modPow_eq_of_zmod_eq p k
          (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, map_one, Int.cast_one]) m).trans
          (one_smul _ _)
  · induction t using TensorProduct.inductionOn with
    | tmul m y =>
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        set k := (-x.valuation).toNat; have hx := padic_mul_pow_norm_le_one_utk p x le_rfl
        let z := Padic.lift ((p : ℚ_[p]) ^ k * x) hx
        obtain ⟨r, hr⟩ := padicInt_eq_toZModPow_add p k z
        have hxr : x - ((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ)) =
            (r : ℚ_[p]) := by
          have hz : (p : ℚ_[p]) ^ k * x =
              ((PadicInt.toZModPow k z).val : ℚ_[p]) + (p : ℚ_[p]) ^ k * (r : ℚ_[p]) := by
            have hzc := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hr
            rwa [PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_lift, PadicInt.coe_mul,
              PadicInt.coe_pow, PadicInt.coe_natCast] at hzc
          have hinv : (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
          apply mul_left_cancel₀ (pow_ne_zero k hp0)
          calc (p : ℚ_[p]) ^ k *
                (x - ((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ)))
              = (p : ℚ_[p]) ^ k * x -
                  ((PadicInt.toZModPow k z).val : ℚ_[p]) *
                    ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))) := by
                rw [mul_sub, zsmul_eq_mul, Int.cast_natCast]; ring
            _ = (p : ℚ_[p]) ^ k * (r : ℚ_[p]) := by
                rw [hinv, mul_one, hz, add_sub_cancel_left]
        change φ (step m k x hx) = m ⊗ₜ[ℤ] qMk x
        dsimp only [step]; rw [AddCommGroup.DirectLimit.lift_of, map_zsmul]
        change ((PadicInt.toZModPow k z).val : ℤ) • (m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ)))) =
          m ⊗ₜ[ℤ] qMk x
        rw [← TensorProduct.tmul_smul]; congr 1
        refine QuotientAddGroup.eq.2 ?_
        change -(((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ))) + x ∈
          (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range
        rw [neg_add_eq_sub, hxr]
        exact ⟨r, rfl⟩
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma contCochainComplexCoeffMap_f_apply_utk.{u, v, w}
    {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
    (f : M →ₗ[R] N) (hf : Continuous f)
    (hef : ∀ g m, f (g • m) = g • f m) (k : ℕ) (c : ContCochain G M k) (g : Fin k → G) :
    (show ContCochain G N k from ((contCochainComplexCoeffMap R G f hf hef).f k).hom c) g =
      f (c g) :=
  (congrArg (fun φ : ContCochain G M k →ₗ[R] ContCochain G N k ↦ φ c g)
    (contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) f hf hef k)).trans
    (contCochainMap_apply _ _ _ _ _ _)

private lemma contCochainComplex_hom_ext_utk.{u, v, w}
    {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
    {φ ψ : contCochainComplex R G M ⟶ contCochainComplex R G N}
    (h : ∀ (j : ℕ) (c : ContCochain G M j) (g : Fin j → G),
      (show ContCochain G N j from (φ.f j).hom c) g =
        (show ContCochain G N j from (ψ.f j).hom c) g) : φ = ψ := by
  ext j : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun c ↦ ContinuousMap.ext fun g ↦ h j c g

end DirectLimitHelpers

section DirectLimitSUnitsKummer

variable {F : Type} [Field F] [NumberField F]
  (τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (S : Set (HeightOneSpectrum (𝓞 F)))

private def kummerCoeffInclLE (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    KummerCoeff F (p ^ i) →+[AbsoluteGaloisGroup F] KummerCoeff F (p ^ j) where
  toFun y := Additive.ofMul ⟨y.toMul.1,
    (mem_rootsOfUnity (p ^ j) y.toMul.1).2 (by
      rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' h], pow_mul,
        (mem_rootsOfUnity (p ^ i) y.toMul.1).1 y.toMul.2, one_pow])⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def unramifiedKummerInclLE (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    UnramifiedKummerCoeff τ S (p ^ i) →ₗ[ℤ] UnramifiedKummerCoeff τ S (p ^ j) where
  toFun x := ⟨kummerCoeffInclLE (F := F) p h x.1, fun g ↦ by
    rw [Subgroup.smul_def, ← map_smul]; exact congrArg _ (x.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma unramifiedKummerInclLE_smul (p : ℕ) {i j : ℕ} (h : i ≤ j)
    (g : GaloisGroupUnramifiedOutside τ S) (x : UnramifiedKummerCoeff τ S (p ^ i)) :
    unramifiedKummerInclLE τ S p h (g • x) = g • unramifiedKummerInclLE τ S p h x := by
  induction g using QuotientGroup.induction_on with
  | H γ =>
    apply Subtype.ext
    change kummerCoeffInclLE (F := F) p h
        ((FixedPoints.addSubgroup (inertiaNormalSubgroup τ S) (KummerCoeff F (p ^ i))).subtype
          (QuotientGroup.mk' (inertiaNormalSubgroup τ S) γ • x)) =
      (FixedPoints.addSubgroup (inertiaNormalSubgroup τ S) (KummerCoeff F (p ^ j))).subtype
        (QuotientGroup.mk' (inertiaNormalSubgroup τ S) γ • unramifiedKummerInclLE τ S p h x)
    rw [Subgroup.fixedPoints_subtype_mk'_smul, Subgroup.fixedPoints_subtype_mk'_smul]
    exact map_smul _ _ _

/-- Transition homomorphism `H¹_cont(G_{F, S}, μ_{p^i}) →+ H¹_cont(G_{F, S}, μ_{p^j})` for `i ≤ j`
induced by the inclusion `μ_{p^i} ↪ μ_{p^j}`. -/
def unramifiedKummerH1DirectMap (p : ℕ) (i j : ℕ) (h : i ≤ j) :
    contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ i)) 1 →+
      contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ j)) 1 :=
  (contCohomologyCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
    (unramifiedKummerInclLE τ S p h) continuous_of_discreteTopology
    (unramifiedKummerInclLE_smul τ S p h) 1).hom.toAddMonoidHom

private local instance instDirectedSystemUnramifiedKummerH1 (p : ℕ) :
    DirectedSystem
      (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ k)) 1)
      (fun i j h ↦ unramifiedKummerH1DirectMap τ S p i j h) where
  map_self k x := by
    have hid : contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
        (unramifiedKummerInclLE τ S p (le_refl k)) continuous_of_discreteTopology
        (unramifiedKummerInclLE_smul τ S p (le_refl k)) = 𝟙 _ :=
      contCochainComplex_hom_ext_utk fun j c g ↦
        contCochainComplexCoeffMap_f_apply_utk _ _ _ j c g
    have hEq : HomologicalComplex.homologyMap
        (contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
          (unramifiedKummerInclLE τ S p (le_refl k)) continuous_of_discreteTopology
          (unramifiedKummerInclLE_smul τ S p (le_refl k))) 1 = 𝟙 _ := by
      rw [hid, HomologicalComplex.homologyMap_id]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hEq) x
  map_map i j k hkj hji x := by
    have hcomp : contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
          (unramifiedKummerInclLE τ S p hkj) continuous_of_discreteTopology
          (unramifiedKummerInclLE_smul τ S p hkj) ≫
        contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
          (unramifiedKummerInclLE τ S p hji) continuous_of_discreteTopology
          (unramifiedKummerInclLE_smul τ S p hji) =
        contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
          (unramifiedKummerInclLE τ S p (hkj.trans hji)) continuous_of_discreteTopology
          (unramifiedKummerInclLE_smul τ S p (hkj.trans hji)) :=
      contCochainComplex_hom_ext_utk fun d c g ↦
        (contCochainComplexCoeffMap_f_apply_utk (unramifiedKummerInclLE τ S p hji)
          continuous_of_discreteTopology (unramifiedKummerInclLE_smul τ S p hji) d
          (show ContCochain (GaloisGroupUnramifiedOutside τ S)
              (UnramifiedKummerCoeff τ S (p ^ j)) d from
            ((contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
              (unramifiedKummerInclLE τ S p hkj) continuous_of_discreteTopology
              (unramifiedKummerInclLE_smul τ S p hkj)).f d).hom c) g).trans <|
          (congrArg (unramifiedKummerInclLE τ S p hji)
            (contCochainComplexCoeffMap_f_apply_utk (unramifiedKummerInclLE τ S p hkj)
              continuous_of_discreteTopology (unramifiedKummerInclLE_smul τ S p hkj) d c g)).trans
          (contCochainComplexCoeffMap_f_apply_utk (unramifiedKummerInclLE τ S p (hkj.trans hji))
            continuous_of_discreteTopology (unramifiedKummerInclLE_smul τ S p (hkj.trans hji))
            d c g).symm
    have hEq : HomologicalComplex.homologyMap
          (contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
            (unramifiedKummerInclLE τ S p hkj) continuous_of_discreteTopology
            (unramifiedKummerInclLE_smul τ S p hkj)) 1 ≫
        HomologicalComplex.homologyMap
          (contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
            (unramifiedKummerInclLE τ S p hji) continuous_of_discreteTopology
            (unramifiedKummerInclLE_smul τ S p hji)) 1 =
        HomologicalComplex.homologyMap
          (contCochainComplexCoeffMap ℤ (GaloisGroupUnramifiedOutside τ S)
            (unramifiedKummerInclLE τ S p (hkj.trans hji)) continuous_of_discreteTopology
            (unramifiedKummerInclLE_smul τ S p (hkj.trans hji))) 1 := by
      rw [← HomologicalComplex.homologyMap_comp, hcomp]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hEq) x

private lemma explicitInfl1_unramifiedKummerInclLE (p : ℕ) {i j : ℕ} (h : i ≤ j)
    (hsmul : ∀ (g : GaloisGroupUnramifiedOutside τ S) (m : UnramifiedKummerCoeff τ S (p ^ i)),
      (unramifiedKummerInclLE τ S p h).toAddMonoidHom
        ((ContinuousMonoidHom.id (GaloisGroupUnramifiedOutside τ S)) g • m) =
        g • (unramifiedKummerInclLE τ S p h).toAddMonoidHom m)
    (y : ContCohomology.H1 (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ i))) :
    ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
        (inertiaNormalSubgroup τ S)
        (ContCohomology.explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _)
          (unramifiedKummerInclLE τ S p h).toAddMonoidHom continuous_of_discreteTopology
          hsmul y) =
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
        (kummerCoeffInclLE (F := F) p h) continuous_of_discreteTopology
        (ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
          (inertiaNormalSubgroup τ S) y) := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitInfl1_mk,
      ContCohomology.explicitInfl1_mk, ContCohomology.explicitCoeff1_mk]
    congr 1; apply Subtype.ext; funext g
    rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply]
    exact ((ContCohomology.cocyclesMap1_apply _ _ _ _ _ _ _ _ _ g).trans
      (by rw [ContCohomology.cocyclesMap1_apply]; rfl)).symm

omit [NumberField F] in
private lemma explicitCoeff1_kummerCoeffInclLE_kummerMap (p : ℕ) {i j : ℕ} (h : i ≤ j)
    (hhi : IsUnit ((p ^ i : ℕ) : F)) (hhj : IsUnit ((p ^ j : ℕ) : F)) (a : Fˣ) :
    ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
        (kummerCoeffInclLE (F := F) p h) continuous_of_discreteTopology
        ((kummerMap F (p ^ i) hhi a).toAdd) =
      (kummerMap F (p ^ j) hhj (a ^ p ^ (j - i))).toAdd := by
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map (K := F) (n := p ^ i) hhi a
  have hα_j : α ^ (p ^ j) =
      Units.map (algebraMap F (SeparableClosure F)).toMonoidHom (a ^ p ^ (j - i)) := by
    rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' h],
      pow_mul, hα, map_pow]
  rw [kummerMap_eq_kummerCocycleClass hhi hα,
    kummerMap_eq_kummerCocycleClass hhj hα_j,
    kummerCocycleClass_def, kummerCocycleClass_def]
  change ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
      (kummerCoeffInclLE (F := F) p h) continuous_of_discreteTopology
      (QuotientAddGroup.mk ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩) =
    QuotientAddGroup.mk ⟨kummerCocycle hα_j, kummerCocycle_mem_Z1 hα_j⟩
  rw [ContCohomology.explicitCoeff1_mk]
  congr 1; apply Subtype.ext; funext g
  have hcm := ContCohomology.cocyclesMap1_apply (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
      (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup F))
      ((kummerCoeffInclLE (F := F) p h : KummerCoeff F (p ^ i) →+ KummerCoeff F (p ^ j)))
      continuous_of_discreteTopology
      (fun g m ↦ map_smul (kummerCoeffInclLE (F := F) p h) g m)
      ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩ g
  apply Additive.toMul.injective
  apply Subtype.ext
  have hval : ((ContCohomology.cocyclesMap1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
      (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup F))
      ((kummerCoeffInclLE (F := F) p h : KummerCoeff F (p ^ i) →+ KummerCoeff F (p ^ j)))
      continuous_of_discreteTopology
      (fun g m ↦ map_smul (kummerCoeffInclLE (F := F) p h) g m)
      ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩ :
        AbsoluteGaloisGroup F → KummerCoeff F (p ^ j)) g) =
      kummerCoeffInclLE (F := F) p h (kummerCocycle hα g) := hcm
  have hval' :=
    congrArg (fun z : KummerCoeff F (p ^ j) ↦ (z.toMul : (SeparableClosure F)ˣ)) hval
  refine hval'.trans ?_
  change ((kummerCocycle hα g).toMul : (SeparableClosure F)ˣ) =
    ((kummerCocycle hα_j g).toMul : (SeparableClosure F)ˣ)
  rw [toMul_kummerCocycle, toMul_kummerCocycle]

private lemma selmer_unramifiedKummerH1DirectMap (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) {i j : ℕ} (h : i ≤ j)
    (x : contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ i)) 1)
    (a : Fˣ)
    (ha : ((contCohomologyOneUnramifiedKummerEquivSelmer τ S
        (isUnit_prime_pow_numberField (F := F) p i)
        (prime_pow_notMem_ideal_of_notMem S hSp i) x).toMul :
        Fˣ ⧸ (powMonoidHom (p ^ i) : Fˣ →* Fˣ).range) = QuotientGroup.mk a) :
    ((contCohomologyOneUnramifiedKummerEquivSelmer τ S
        (isUnit_prime_pow_numberField (F := F) p j)
        (prime_pow_notMem_ideal_of_notMem S hSp j)
        (unramifiedKummerH1DirectMap τ S p i j h x)).toMul :
        Fˣ ⧸ (powMonoidHom (p ^ j) : Fˣ →* Fˣ).range) =
      QuotientGroup.mk (a ^ p ^ (j - i)) := by
  have hhi := isUnit_prime_pow_numberField (F := F) p i
  have hhj := isUnit_prime_pow_numberField (F := F) p j
  have hSi := prime_pow_notMem_ideal_of_notMem S hSp i
  have hSj := prime_pow_notMem_ideal_of_notMem S hSp j
  let e_i := contCohomologyOneUnramifiedKummerEquivSelmer τ S hhi hSi
  let e_j := contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj
  let y := unramifiedKummerH1DirectMap τ S p i j h x
  obtain ⟨b, hb⟩ : ∃ b : Fˣ, (QuotientGroup.mk b : Fˣ ⧸
      (powMonoidHom (p ^ j) : Fˣ →* Fˣ).range) = (e_j y).toMul.1 :=
    QuotientGroup.mk_surjective (e_j y).toMul.1
  have ha_mem : (QuotientGroup.mk a : Fˣ ⧸ (powMonoidHom (p ^ i) : Fˣ →* Fˣ).range) ∈
      selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ i) := ha ▸ (e_i x).toMul.2
  have hb_mem : (QuotientGroup.mk b : Fˣ ⧸ (powMonoidHom (p ^ j) : Fˣ →* Fˣ).range) ∈
      selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ j) := hb ▸ (e_j y).toMul.2
  have hx_eq : e_i.symm (Additive.ofMul ⟨QuotientGroup.mk a, ha_mem⟩) = x := by
    have hs : Additive.ofMul (⟨QuotientGroup.mk a, ha_mem⟩ :
        selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ i)) = e_i x := by
      apply Additive.toMul.injective
      exact Subtype.ext ha.symm
    rw [hs]
    exact e_i.symm_apply_apply x
  have hxj_eq : e_j.symm (Additive.ofMul ⟨QuotientGroup.mk b, hb_mem⟩) = y := by
    have hs : Additive.ofMul (⟨QuotientGroup.mk b, hb_mem⟩ :
        selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ j)) = e_j y := by
      apply Additive.toMul.injective
      exact Subtype.ext hb
    rw [hs]
    exact e_j.symm_apply_apply y
  have hk_i : ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
        (inertiaNormalSubgroup τ S)
        (contCohomologyOneEquiv (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ i)) x) =
      (kummerMap F (p ^ i) hhi a).toAdd :=
    (congrArg (fun z ↦ ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
      (inertiaNormalSubgroup τ S)
      (contCohomologyOneEquiv (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ i)) z)) hx_eq.symm).trans
      (explicitInfl1_contCohomologyOneUnramifiedKummerEquivSelmer_symm τ S hhi hSi a ha_mem)
  have hk_j : ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
        (inertiaNormalSubgroup τ S)
        (contCohomologyOneEquiv (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ j)) y) =
      (kummerMap F (p ^ j) hhj b).toAdd :=
    (congrArg (fun z ↦ ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
      (inertiaNormalSubgroup τ S)
      (contCohomologyOneEquiv (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ j)) z)) hxj_eq.symm).trans
      (explicitInfl1_contCohomologyOneUnramifiedKummerEquivSelmer_symm τ S hhj hSj b hb_mem)
  have hcomm : ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
        (inertiaNormalSubgroup τ S)
        (contCohomologyOneEquiv (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ j)) y) =
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ i))
        (kummerCoeffInclLE (F := F) p h) continuous_of_discreteTopology
        ((kummerMap F (p ^ i) hhi a).toAdd) :=
    (congrArg (ContCohomology.explicitInfl1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ j))
        (inertiaNormalSubgroup τ S))
      (contCohomologyOneEquiv_map (ContinuousMonoidHom.id _)
        (unramifiedKummerInclLE τ S p h) continuous_of_discreteTopology
        (unramifiedKummerInclLE_smul τ S p h) x)).trans
      ((explicitInfl1_unramifiedKummerInclLE τ S p h (unramifiedKummerInclLE_smul τ S p h) _).trans
        (congrArg _ hk_i))
  have hEq_map : kummerMap F (p ^ j) hhj b = kummerMap F (p ^ j) hhj (a ^ p ^ (j - i)) :=
    Multiplicative.toAdd.injective (hk_j.symm.trans (hcomm.trans
      (explicitCoeff1_kummerCoeffInclLE_kummerMap p h hhi hhj a)))
  have hquot : kummerMap F (p ^ j) hhj (b * (a ^ p ^ (j - i))⁻¹) = 1 := by
    rw [map_mul, map_inv, hEq_map, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (kummerMap_eq_one_iff (K := F) (n := p ^ j) hhj _).1 hquot
  change (e_j y).toMul.1 = _
  rw [← hb]
  exact (QuotientGroup.eq).2 ⟨c⁻¹, by
    rw [powMonoidHom_apply, inv_pow, hc, mul_inv_rev, inv_inv, mul_comm]⟩

private def sUnitLeftMap (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (k : ℕ) :
    (Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k) →+
      contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ k)) 1 :=
  let hhk := isUnit_prime_pow_numberField (F := F) p k
  let hSk := prime_pow_notMem_ideal_of_notMem S hSp k
  let base : Additive (S.integer F)ˣ →+
      contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ k)) 1 :=
    (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhk hSk).symm.toAddMonoidHom.comp
      (MonoidHom.toAdditive ((selmerGroup.fromSUnit F S (p ^ k)).comp
        (S.unitEquivUnitsInteger F).symm.toMonoidHom))
  modPowQLift p k base fun m ↦ by
    change (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhk hSk).symm
      (Additive.ofMul (selmerGroup.fromSUnit F S (p ^ k)
        ((S.unitEquivUnitsInteger F).symm (p ^ k • m).toMul))) = 0
    rw [toMul_nsmul, map_pow, ← selmerGroup.fromSUnitLift_mk]
    have hq1 : (QuotientGroup.mk (((S.unitEquivUnitsInteger F).symm m.toMul) ^ (p ^ k)) :
        S.unit F ⧸ (powMonoidHom (p ^ k) : S.unit F →* S.unit F).range) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨(S.unitEquivUnitsInteger F).symm m.toMul, rfl⟩
    rw [hq1, map_one]; exact map_zero _

private lemma sUnitLeftMap_injective (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (k : ℕ) :
    Function.Injective (sUnitLeftMap τ S p hSp k) := by
  have hhk := isUnit_prime_pow_numberField (F := F) p k
  have hSk := prime_pow_notMem_ideal_of_notMem S hSp k
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H u =>
    have h1 : selmerGroup.fromSUnit F S (p ^ k) ((S.unitEquivUnitsInteger F).symm u.toMul) = 1 := by
      have h0 := (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhk hSk).symm.injective
        (hq.trans (map_zero _).symm)
      exact congrArg Additive.toMul h0
    rw [← selmerGroup.fromSUnitLift_mk] at h1
    have h2 : (QuotientGroup.mk ((S.unitEquivUnitsInteger F).symm u.toMul) :
        S.unit F ⧸ (powMonoidHom (p ^ k) : S.unit F →* S.unit F).range) = 1 :=
      selmerGroup.fromSUnitLift_injective F S (p ^ k) (h1.trans (map_one _).symm)
    obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).1 h2
    have hu : (S.unitEquivUnitsInteger F w) ^ (p ^ k) = u.toMul := by
      apply (S.unitEquivUnitsInteger F).symm.injective
      rw [map_pow, MulEquiv.symm_apply_apply]; exact hw
    exact (modPowQMk_eq_iff p k u 0).2 ⟨Additive.ofMul (S.unitEquivUnitsInteger F w), by
      rw [sub_zero]; apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul, hu]⟩

private lemma direct_selmer_comm_left (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) {i j : ℕ} (h : i ≤ j) :
    (sUnitLeftMap τ S p hSp j).comp (modPowQDirectMap p (Additive (S.integer F)ˣ) i j h) =
    (unramifiedKummerH1DirectMap τ S p i j h).comp (sUnitLeftMap τ S p hSp i) := by
  refine AddMonoidHom.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H u =>
    have hhi := isUnit_prime_pow_numberField (F := F) p i
    have hhj := isUnit_prime_pow_numberField (F := F) p j
    have hSi := prime_pow_notMem_ideal_of_notMem S hSp i
    have hSj := prime_pow_notMem_ideal_of_notMem S hSp j
    apply (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj).injective
    apply Additive.toMul.injective
    apply Subtype.ext
    let w : S.unit F := (S.unitEquivUnitsInteger F).symm u.toMul
    have hL : ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj
        (sUnitLeftMap τ S p hSp j
          (modPowQDirectMap p (Additive (S.integer F)ˣ) i j h (modPowQMk p i u)))).toMul :
        Fˣ ⧸ (powMonoidHom (p ^ j) : Fˣ →* Fˣ).range) =
        QuotientGroup.mk ((w : Fˣ) ^ p ^ (j - i)) := by
      change ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj
        ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj).symm
          (Additive.ofMul (selmerGroup.fromSUnit F S (p ^ j)
            ((S.unitEquivUnitsInteger F).symm (p ^ (j - i) • u).toMul))))).toMul :
          Fˣ ⧸ (powMonoidHom (p ^ j) : Fˣ →* Fˣ).range) = _
      rw [AddEquiv.apply_symm_apply, toMul_ofMul, toMul_nsmul, map_pow, selmerGroup.coe_fromSUnit]
      rfl
    have hx_i : ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhi hSi
        (sUnitLeftMap τ S p hSp i (modPowQMk p i u))).toMul :
        Fˣ ⧸ (powMonoidHom (p ^ i) : Fˣ →* Fˣ).range) = QuotientGroup.mk (w : Fˣ) := by
      change ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhi hSi
        ((contCohomologyOneUnramifiedKummerEquivSelmer τ S hhi hSi).symm
          (Additive.ofMul (selmerGroup.fromSUnit F S (p ^ i) w)))).toMul :
          Fˣ ⧸ (powMonoidHom (p ^ i) : Fˣ →* Fˣ).range) = _
      rw [AddEquiv.apply_symm_apply, toMul_ofMul, selmerGroup.coe_fromSUnit]
    have hR := selmer_unramifiedKummerH1DirectMap τ S p hSp h
      (sUnitLeftMap τ S p hSp i (modPowQMk p i u)) (w : Fˣ) hx_i
    exact hL.trans hR.symm

private def sUnitRightMap (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (k : ℕ) :
    contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ k)) 1 →+
      pPowerTorsion p ℤ (Additive (ClassGroup (S.integer F))) :=
  have := modPowDirect_neZero p k
  let toCl : selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ k) →*
      ClassGroup (S.integer F) := selmerGroup.toClassGroup F S (p ^ k)
  let toTor : Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ k)) →+
      pPowerTorsion p ℤ (Additive (ClassGroup (S.integer F))) :=
    { toFun := fun x ↦ ⟨Additive.ofMul (toCl x.toMul),
        mem_pPowerTorsion_iff.2 ⟨k, by
          rw [← ofMul_pow]
          have hmem : toCl x.toMul ∈ (powMonoidHom (p ^ k) :
              ClassGroup (S.integer F) →* ClassGroup (S.integer F)).ker := by
            rw [← selmerGroup.range_toClassGroup F S (p ^ k)]; exact ⟨x.toMul, rfl⟩
          exact congrArg Additive.ofMul hmem⟩⟩
      map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one toCl))
      map_add' := fun x y ↦ Subtype.ext (congrArg Additive.ofMul (map_mul toCl x.toMul y.toMul)) }
  toTor.comp (contCohomologyOneUnramifiedKummerEquivSelmer τ S
    (isUnit_prime_pow_numberField (F := F) p k)
    (prime_pow_notMem_ideal_of_notMem S hSp k)).toAddMonoidHom

private lemma direct_selmer_comm_right (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (i j : ℕ) (h : i ≤ j)
    (x : contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ i)) 1) :
    sUnitRightMap τ S p hSp j (unramifiedKummerH1DirectMap τ S p i j h x) =
      sUnitRightMap τ S p hSp i x := by
  apply Subtype.ext
  apply Additive.toMul.injective
  have hhi := isUnit_prime_pow_numberField (F := F) p i
  have hhj := isUnit_prime_pow_numberField (F := F) p j
  have hSi := prime_pow_notMem_ideal_of_notMem S hSp i
  have hSj := prime_pow_notMem_ideal_of_notMem S hSp j
  set s_i := (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhi hSi x).toMul
  set s_j := (contCohomologyOneUnramifiedKummerEquivSelmer τ S hhj hSj
    (unramifiedKummerH1DirectMap τ S p i j h x)).toMul
  obtain ⟨u, hu⟩ := selmerGroup.fromUnitsNDivisible_surjective F S (p ^ i) s_i
  have hs_i_coe : (s_i : Fˣ ⧸ (powMonoidHom (p ^ i) : Fˣ →* Fˣ).range) =
      QuotientGroup.mk (u : Fˣ) := by
    rw [← hu, selmerGroup.coe_fromUnitsNDivisible]
  have hs_j_coe := selmer_unramifiedKummerH1DirectMap τ S p hSp h x (u : Fˣ) hs_i_coe
  have hu' : ((u : Fˣ) ^ p ^ (j - i)) ∈
      TauCeti.AlgebraicGeometry.WeilDivisor.unitsNDivisible (S.integer F) F (p ^ j) := by
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible]
    intro v
    rw [← coe_toPrincipalIdeal (R := S.integer F) (K := F) ((u : Fˣ) ^ p ^ (j - i)), map_pow,
      Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, coe_toPrincipalIdeal,
      show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' h],
      Nat.cast_mul, mul_comm]
    exact mul_dvd_mul_left _ ((TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible.1 u.2) v)
  have hs_j_eq : s_j =
      selmerGroup.fromUnitsNDivisible F S (p ^ j) ⟨(u : Fˣ) ^ p ^ (j - i), hu'⟩ :=
    Subtype.ext (hs_j_coe.trans
      (selmerGroup.coe_fromUnitsNDivisible F S (p ^ j) ⟨(u : Fˣ) ^ p ^ (j - i), hu'⟩).symm)
  change selmerGroup.toClassGroup F S (p ^ j) s_j = selmerGroup.toClassGroup F S (p ^ i) s_i
  rw [hs_j_eq, ← hu, selmerGroup.toClassGroup_fromUnitsNDivisible,
    selmerGroup.toClassGroup_fromUnitsNDivisible,
    TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass_apply,
    TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass_apply]
  congr 1
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.count_nthRootHom,
    TauCeti.AlgebraicGeometry.WeilDivisor.count_nthRootHom,
    TauCeti.AlgebraicGeometry.WeilDivisor.coe_unitsNDivisibleToNDivisible,
    TauCeti.AlgebraicGeometry.WeilDivisor.coe_unitsNDivisibleToNDivisible]
  have hdvd : ((p ^ i : ℕ) : ℤ) ∣
      FractionalIdeal.count F v
        ((toPrincipalIdeal (S.integer F) F (u : Fˣ) :
          (FractionalIdeal (nonZeroDivisors (S.integer F)) F)ˣ) :
          FractionalIdeal (nonZeroDivisors (S.integer F)) F) := by
    rw [coe_toPrincipalIdeal]
    exact TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible.1 u.2 v
  obtain ⟨c, hc⟩ := hdvd
  have hpi0 : ((p ^ i : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (pow_ne_zero i (Fact.out : p.Prime).ne_zero)
  have hpj0 : ((p ^ j : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
  change FractionalIdeal.count F v
      ((toPrincipalIdeal (S.integer F) F ((u : Fˣ) ^ p ^ (j - i)) :
        (FractionalIdeal (nonZeroDivisors (S.integer F)) F)ˣ) :
        FractionalIdeal (nonZeroDivisors (S.integer F)) F) / ((p ^ j : ℕ) : ℤ) =
    FractionalIdeal.count F v
      ((toPrincipalIdeal (S.integer F) F (u : Fˣ) :
        (FractionalIdeal (nonZeroDivisors (S.integer F)) F)ˣ) :
        FractionalIdeal (nonZeroDivisors (S.integer F)) F) / ((p ^ i : ℕ) : ℤ)
  rw [map_pow, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, hc,
    Int.mul_ediv_cancel_left c hpi0]
  have hmul : ((p ^ (j - i) : ℕ) : ℤ) * (((p ^ i : ℕ) : ℤ) * c) = ((p ^ j : ℕ) : ℤ) * c := by
    rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel h]
  rw [hmul, Int.mul_ediv_cancel_left c hpj0]

private lemma sUnitLeftMap_exact_right (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (k : ℕ)
    (x : contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k)) 1) :
    sUnitRightMap τ S p hSp k x = 0 ↔
      ∃ q : Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k,
        sUnitLeftMap τ S p hSp k q = x := by
  have hhk := isUnit_prime_pow_numberField (F := F) p k
  have hSk := prime_pow_notMem_ideal_of_notMem S hSp k
  let eSel := contCohomologyOneUnramifiedKummerEquivSelmer τ S hhk hSk
  constructor
  · intro hz
    have hker : (eSel x).toMul ∈ (selmerGroup.toClassGroup F S (p ^ k)).ker :=
      congrArg (fun a : pPowerTorsion p ℤ (Additive (ClassGroup (S.integer F))) ↦
        (a : Additive (ClassGroup (S.integer F))).toMul) hz
    rw [selmerGroup.ker_toClassGroup] at hker
    obtain ⟨w, hw⟩ := hker
    refine ⟨modPowQMk p k (Additive.ofMul (S.unitEquivUnitsInteger F w)), ?_⟩
    change eSel.symm (Additive.ofMul (selmerGroup.fromSUnit F S (p ^ k)
      ((S.unitEquivUnitsInteger F).symm (S.unitEquivUnitsInteger F w)))) = x
    have h1 : Additive.ofMul (selmerGroup.fromSUnit F S (p ^ k)
        ((S.unitEquivUnitsInteger F).symm (S.unitEquivUnitsInteger F w))) = eSel x := by
      rw [MulEquiv.symm_apply_apply, hw, ofMul_toMul]
    rw [h1]
    exact eSel.symm_apply_apply x
  · rintro ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      apply Subtype.ext
      apply Additive.toMul.injective
      change selmerGroup.toClassGroup F S (p ^ k)
        (eSel (eSel.symm (Additive.ofMul (selmerGroup.fromSUnit F S (p ^ k)
          ((S.unitEquivUnitsInteger F).symm m.toMul))))).toMul = 1
      rw [eSel.apply_symm_apply, toMul_ofMul]
      have hmem : selmerGroup.fromSUnit F S (p ^ k)
          ((S.unitEquivUnitsInteger F).symm m.toMul) ∈
          (selmerGroup.toClassGroup F S (p ^ k)).ker := by
        rw [selmerGroup.ker_toClassGroup]; exact ⟨_, rfl⟩
      exact hmem

private def sUnitDirectι₀ (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    AddCommGroup.DirectLimit
        (fun k ↦ Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k)
        (modPowQDirectMap p (Additive (S.integer F)ˣ)) →+
      AddCommGroup.DirectLimit
        (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ k)) 1)
        (unramifiedKummerH1DirectMap τ S p) :=
  AddCommGroup.DirectLimit.map (sUnitLeftMap τ S p hSp)
    (fun _ _ h ↦ direct_selmer_comm_left τ S p hSp h)

private def sUnitDirectπ (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    AddCommGroup.DirectLimit
        (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ k)) 1)
        (unramifiedKummerH1DirectMap τ S p) →+
      pPowerTorsion p ℤ (Additive (ClassGroup (S.integer F))) :=
  AddCommGroup.DirectLimit.lift _ _ _ (sUnitRightMap τ S p hSp)
    (direct_selmer_comm_right τ S p hSp)

private lemma sUnitDirectι₀_of (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal)
    (k : ℕ) (a : Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k) :
    sUnitDirectι₀ τ S p hSp
        (AddCommGroup.DirectLimit.of
          (fun k ↦ Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k)
          (modPowQDirectMap p (Additive (S.integer F)ˣ)) k a) =
      AddCommGroup.DirectLimit.of
        (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
          (UnramifiedKummerCoeff τ S (p ^ k)) 1)
        (unramifiedKummerH1DirectMap τ S p) k (sUnitLeftMap τ S p hSp k a) :=
  AddCommGroup.DirectLimit.map_apply_of (sUnitLeftMap τ S p hSp)
    (fun _ _ h ↦ direct_selmer_comm_left τ S p hSp h) a

private lemma sUnitDirectπ_of (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal)
    (k : ℕ)
    (x : contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k)) 1) :
    sUnitDirectπ τ S p hSp
        (AddCommGroup.DirectLimit.of
          (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
            (UnramifiedKummerCoeff τ S (p ^ k)) 1)
          (unramifiedKummerH1DirectMap τ S p) k x) =
      sUnitRightMap τ S p hSp k x :=
  AddCommGroup.DirectLimit.lift_of _ (sUnitRightMap τ S p hSp)
    (direct_selmer_comm_right τ S p hSp) k x

private lemma sUnitDirectι₀_injective (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Function.Injective (sUnitDirectι₀ τ S p hSp) := by
  intro x y hxy
  rw [← sub_eq_zero]
  have h0 : sUnitDirectι₀ τ S p hSp (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  induction hdiff : x - y using AddCommGroup.DirectLimit.induction_on with
  | ih k a =>
    rw [hdiff, sUnitDirectι₀_of] at h0
    obtain ⟨j, hkj, hj⟩ := AddCommGroup.DirectLimit.of.zero_exact k _ h0
    have hc := DFunLike.congr_fun (direct_selmer_comm_left τ S p hSp hkj) a
    dsimp only [AddMonoidHom.comp_apply] at hc
    rw [← hc] at hj
    rw [← AddCommGroup.DirectLimit.of_f (hij := hkj),
      sUnitLeftMap_injective τ S p hSp j (hj.trans (map_zero _).symm), map_zero]

private lemma directLimitSUnits_exact_aux_mp (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal)
    (z : AddCommGroup.DirectLimit
      (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ k)) 1)
      (unramifiedKummerH1DirectMap τ S p))
    (hz : sUnitDirectπ τ S p hSp z = 0) :
    z ∈ Set.range (sUnitDirectι₀ τ S p hSp) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih k x =>
    rw [sUnitDirectπ_of] at hz
    obtain ⟨q, hq⟩ := (sUnitLeftMap_exact_right τ S p hSp k x).1 hz
    refine ⟨AddCommGroup.DirectLimit.of
      (fun k ↦ Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k)
      (modPowQDirectMap p (Additive (S.integer F)ˣ)) k q, ?_⟩
    rw [sUnitDirectι₀_of, hq]

private lemma directLimitSUnits_exact_aux_mpr (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal)
    (u : AddCommGroup.DirectLimit
      (fun k ↦ Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k)
      (modPowQDirectMap p (Additive (S.integer F)ˣ))) :
    sUnitDirectπ τ S p hSp (sUnitDirectι₀ τ S p hSp u) = 0 := by
  induction u using AddCommGroup.DirectLimit.induction_on with
  | ih k q =>
    rw [sUnitDirectι₀_of, sUnitDirectπ_of]
    exact (sUnitLeftMap_exact_right τ S p hSp k _).2 ⟨q, rfl⟩

private lemma directLimitSUnits_exact_aux (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Function.Exact (sUnitDirectι₀ τ S p hSp) (sUnitDirectπ τ S p hSp) := fun z ↦
  ⟨directLimitSUnits_exact_aux_mp τ S p hSp z,
    fun ⟨u, hu⟩ ↦ hu ▸ directLimitSUnits_exact_aux_mpr τ S p hSp u⟩

private lemma directLimitSUnits_surj_aux (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Function.Surjective (sUnitDirectπ τ S p hSp) := by
  rintro ⟨y, hy⟩
  obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 hy
  have := modPowDirect_neZero p k
  have hhk := isUnit_prime_pow_numberField (F := F) p k
  have hSk := prime_pow_notMem_ideal_of_notMem S hSp k
  let eSel := contCohomologyOneUnramifiedKummerEquivSelmer τ S hhk hSk
  have hmem : y.toMul ∈ (selmerGroup.toClassGroup F S (p ^ k)).range := by
    rw [selmerGroup.range_toClassGroup F S (p ^ k), MonoidHom.mem_ker, powMonoidHom_apply]
    have h1 := congrArg Additive.toMul ((ofMul_pow (p ^ k) y.toMul).trans (by
      simpa only [ofMul_toMul] using hk))
    rw [toMul_ofMul, toMul_zero] at h1
    exact h1
  obtain ⟨s, hs⟩ := hmem
  refine ⟨AddCommGroup.DirectLimit.of
    (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k)) 1)
    (unramifiedKummerH1DirectMap τ S p) k (eSel.symm (Additive.ofMul s)), ?_⟩
  rw [sUnitDirectπ_of]
  apply Subtype.ext
  change Additive.ofMul (selmerGroup.toClassGroup F S (p ^ k)
    (eSel (eSel.symm (Additive.ofMul s))).toMul) = y
  rw [eSel.apply_symm_apply, toMul_ofMul, hs, ofMul_toMul]

/-- **Direct-limit degree-`1` Kummer short exact sequence for `R = S.integer F`**:
`0 → Additive Rˣ ⊗[ℤ] (ℚ_p / ℤ_p) → colim_k H¹_cont(G_{F, S}, μ_{p^k}) → ClassGroup(R)[p^∞] → 0`. -/
theorem directLimitSUnitsKummerShortExact (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    ∃ (ι : Additive (S.integer F)ˣ ⊗[ℤ] PadicDiv p →+
        AddCommGroup.DirectLimit
          (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
            (UnramifiedKummerCoeff τ S (p ^ k)) 1)
          (unramifiedKummerH1DirectMap τ S p))
      (π : AddCommGroup.DirectLimit
          (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
            (UnramifiedKummerCoeff τ S (p ^ k)) 1)
          (unramifiedKummerH1DirectMap τ S p) →+
        pPowerTorsion p ℤ (Additive (ClassGroup (S.integer F)))),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π :=
  shortExact_transport
    ⟨sUnitDirectι₀_injective τ S p hSp, directLimitSUnits_exact_aux τ S p hSp,
      directLimitSUnits_surj_aux τ S p hSp⟩
    (directLimitModPowQEquivTensor p (Additive (S.integer F)ˣ)).symm
    (AddEquiv.refl _) (AddEquiv.refl _)

end DirectLimitSUnitsKummer

/-! ## Section 3: Global Non-Vacuity Witness -/

section GlobalWitness

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Global non-vacuity witness for the continuous Kummer isomorphism over `F = ℚ`: for every prime
`p`, there exist local embeddings `τ` and a finite set of places `S` containing all primes above
`p`, such that `Additive (S.integer ℚ)ˣ ⊗[ℤ] ℤ_[p] ≃+ H¹_cont(G_{ℚ, S}, ℤ_p(1))` and
`T_p(ClassGroup (S.integer ℚ)) = 0`. -/
private theorem globalKummerRat_nonvacuous_witness (p : ℕ) [Fact p.Prime] :
    ∃ (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
      (S : Set (HeightOneSpectrum (𝓞 ℚ))),
      S.Finite ∧ (∀ v ∉ S, (p : 𝓞 ℚ) ∉ v.asIdeal) ∧
        Subsingleton (TauCeti.TateModule p (Additive (ClassGroup (S.integer ℚ)))) ∧
        Nonempty (Additive (S.integer ℚ)ˣ ⊗[ℤ] ℤ_[p] ≃+
          limContCohomology (unramifiedKummerTower τ S p) 1) := by
  have hτ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ)) := fun v ↦ by
    let f : SeparableClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ) :=
      IsAlgClosed.lift (R := ℚ) (S := SeparableClosure ℚ)
    exact ⟨{
      toFun := fun x ↦ ⟨f x, Algebra.IsSeparable.isSeparable (v.adicCompletion ℚ) (f x)⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      commutes' := fun q ↦ Subtype.ext (f.commutes q) }⟩
  let τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) :=
    fun v ↦ Classical.choice (hτ v)
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (p : 𝓞 ℚ) ∈ v.asIdeal}
  have hSfin : S.Finite := by
    have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hfac := Ideal.finite_factors (R := 𝓞 ℚ) (I := Ideal.span {(p : 𝓞 ℚ)})
      (Ideal.span_singleton_eq_bot.not.2 hp0)
    refine hfac.subset fun v hv ↦ ?_
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hv)
  have hSp : ∀ v ∉ S, (p : 𝓞 ℚ) ∉ v.asIdeal := fun _ hv ↦ hv
  exact ⟨τ, S, hSfin, hSp, subsingleton_tateModule_classGroup_sInteger S p,
    ⟨continuousKummerSUnitsEquiv τ S p hSfin hSp⟩⟩

end GlobalWitness

end PaperLib.NumberTheory.JannsenCohomology

end
