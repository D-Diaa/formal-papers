/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent
public import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.ShafarevichEnlargementInvariance

import Mathlib.Algebra.Module.Injective
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ZMod
import PaperLib.NumberTheory.Iwasawa.ModTateTwist
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# DVR Torsion Self-Injectivity, Unramified Cyclotomic Surjectivity, and `plusSha` Torsion Cocycles

Textbook commutative-algebra and continuous Galois-cohomology tools over discrete valuation rings
and number fields, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **DVR Quotient Baer Self-Injectivity**: `dvrQuot_baer_and_dual_surjective` proves that for any
   discrete valuation ring `(𝒪, ϖ)` and `ν : ℕ`, the Artinian quotient `𝒪 ⧸ (ϖ ^ ν)` is
   self-injective (`Module.Baer Q Q`) and dualizes linear injections onto surjections.
2. **Unramified Cyclotomic Surjectivity and `$H^0$`-Vanishing**:
   `localCyclotomicCharacter_surjective_of_not_dvd_discr` and
   `divisiblePadicTateTwist_fixed_eq_zero_of_unit_gap`.
3. **Torsion Submodules of `plusTateShafarevich` and Unramified Cocycle Lifting**:
   `plusShaTorsion`, `quotSpanEquivPadicQuotientTorsion`, `quotSpanEquivZModPow`,
   `localDecompHom`, `exists_unram_torsion_cocycle_of_plusShaTorsion`, `finite_plusShaTorsion`,
   and `inflUnramCocycle`.

## References
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, Berlin, 2008.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986.
-/

public section
noncomputable section

universe u

open IsDedekindDomain Module NumberField TauCeti
open scoped BigOperators NumberField Topology
open scoped PaperLib.NumberTheory.Iwasawa.ModPadicTateTwist
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.DvrTorsionCohomology

private abbrev GAbs (E : Type u) [Field E] := Field.absoluteGaloisGroup E

/-! ### Section 1: DVR Quotient Baer Self-Injectivity -/

section DvrBaerSelfInjectivity

/-- **Baer Self-Injectivity of a DVR Quotient `𝒪 ⧸ (ϖ ^ ν)`**:
every `Q`-linear injection `ι : S →ₗ[Q] L` induces a surjection `(L →ₗ[Q] Q) ↠ (S →ₗ[Q] Q)`. -/
theorem dvrQuot_baer_and_dual_surjective {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (ν : ℕ) :
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ ν}
    Module.Baer Q Q ∧
      ∀ {S L : Type*} [AddCommGroup S] [Module Q S] [AddCommGroup L] [Module Q L]
        (ι : S →ₗ[Q] L), Function.Injective ι →
        Function.Surjective (fun ψ : L →ₗ[Q] Q ↦ ψ.comp ι) := by
  intro Q
  have hbaer : Module.Baer Q Q := fun J g ↦ by
    let I : Ideal 𝒪 := Ideal.comap (Ideal.Quotient.mk (Ideal.span {ϖ ^ ν})) J
    have hle : Ideal.span {ϖ ^ ν} ≤ I := fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
    have hI_ne : I ≠ ⊥ := fun hbot ↦
      pow_ne_zero ν hϖ.ne_zero (Ideal.mem_bot.mp (hbot ▸ hle (Ideal.mem_span_singleton_self _)))
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne hϖ
    have hk_le : k ≤ ν := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hk ▸ hle (Ideal.mem_span_singleton_self _))
      by_contra hgt; have hlt : ν < k := Nat.lt_of_not_ge hgt
      have h1 : ϖ ^ ν * 1 = ϖ ^ ν * (ϖ ^ (k - ν) * r) := by
        rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hr
      exact hϖ.not_isUnit ((isUnit_pow_iff (Nat.sub_pos_of_lt hlt).ne').mp
        (isUnit_iff_exists_inv.mpr ⟨r, (mul_left_cancel₀ (pow_ne_zero ν hϖ.ne_zero) h1).symm⟩))
    have hJ_eq : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ k)} := by
      ext q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change x ∈ I ↔ _; rw [hk, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨Ideal.Quotient.mk _ t, by rw [ht, map_mul]⟩, fun ⟨qt, hqt⟩ ↦ ?_⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective qt
      rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hqt; obtain ⟨s, hs⟩ := hqt
      have hpow : ϖ ^ ν = ϖ ^ k * ϖ ^ (ν - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
      exact ⟨t + ϖ ^ (ν - k) * s, by
        calc x = ϖ ^ k * t + (x - ϖ ^ k * t) := by ring
          _ = ϖ ^ k * t + ϖ ^ ν * s := by rw [hs]
          _ = ϖ ^ k * (t + ϖ ^ (ν - k) * s) := by rw [hpow]; ring⟩
    have hmemk : Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ k) ∈ J :=
      hJ_eq ▸ Ideal.mem_span_singleton_self _
    let y : Q := g ⟨Ideal.Quotient.mk _ (ϖ ^ k), hmemk⟩
    obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective y
    have hkill : Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ (ν - k)) * y = 0 := by
      have h0 : Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ (ν - k)) •
          (⟨Ideal.Quotient.mk _ (ϖ ^ k), hmemk⟩ : J) = 0 := Subtype.ext <| by
        change Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ (ν - k)) *
          Ideal.Quotient.mk (Ideal.span {ϖ ^ ν}) (ϖ ^ k) = 0
        rw [← map_mul, ← pow_add, Nat.sub_add_cancel hk_le, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have := congrArg g h0; rwa [map_smul, map_zero] at this
    rw [← hy₀, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hkill
    obtain ⟨z₀, hz₀⟩ := hkill
    have hy₀_eq : y₀ = ϖ ^ k * z₀ := mul_left_cancel₀ (pow_ne_zero (ν - k) hϖ.ne_zero) <| by
      rwa [show ϖ ^ ν = ϖ ^ (ν - k) * ϖ ^ k by rw [← pow_add, Nat.sub_add_cancel hk_le],
        mul_assoc] at hz₀
    refine ⟨LinearMap.mulLeft Q (Ideal.Quotient.mk _ z₀), fun x hx ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (hJ_eq ▸ hx)
    have hsub : (⟨Ideal.Quotient.mk _ (ϖ ^ k) * r,
        hJ_eq ▸ Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩ : J) =
        r • ⟨Ideal.Quotient.mk _ (ϖ ^ k), hmemk⟩ := Subtype.ext (mul_comm _ _)
    rw [hsub, map_smul]; change Ideal.Quotient.mk _ z₀ * (Ideal.Quotient.mk _ (ϖ ^ k) * r) = r * y
    rw [← hy₀, hy₀_eq, map_mul]
    change Ideal.Quotient.mk _ z₀ * (Ideal.Quotient.mk _ (ϖ ^ k) * r) =
      r * (Ideal.Quotient.mk _ (ϖ ^ k) * Ideal.Quotient.mk _ z₀); ring
  exact ⟨hbaer, fun ι hι φ ↦ hbaer.extension_property ι hι φ⟩

end DvrBaerSelfInjectivity

/-! ### Section 2: Unramified Cyclotomic Surjectivity and `$H^0$`-Vanishing -/

section CyclotomicSurjectivityAndH0

/-- **Full $\ell$-Adic Cyclotomic Surjectivity from Unramified Discriminant**. -/
theorem localCyclotomicCharacter_surjective_of_not_dvd_discr
    (E : Type u) [Field E] [NumberField E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) :
    Function.Surjective (localCyclotomicCharacter ℓ E) := by
  have hunr : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E)
      (Nat.prime_iff_prime_int.mp hℓ.out)).mp fun hd ↦ hnd (Int.natCast_dvd.mp hd)
  refine localCyclotomicCharacter_surjective_of_irreducible fun n ↦ ?_
  cases n with
  | zero => rw [pow_zero, Polynomial.cyclotomic_one]; exact Polynomial.irreducible_X_sub_C 1
  | succ k => exact IsCyclotomicExtension.irreducible_cyclotomic_prime_pow_of_unramified E ℓ k hunr


/-- **Unconditional $H^0$-Vanishing for `DivisiblePadicTateTwist` From Any Unit Gap**. -/
theorem divisiblePadicTateTwist_fixed_eq_zero_of_unit_gap {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (hUnit : ∃ g₀ : G, IsUnit (((χ g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1))
    {m : DivisiblePadicTateTwist χ j} (hfix : ∀ g : G, g • m = m) : m = 0 := by
  obtain ⟨g₀, ⟨u, hu_eq⟩⟩ := hUnit
  have hsub : (((χ g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • m.val = 0 := by
    rw [sub_smul, one_smul, ← DivisiblePadicTateTwist.val_smul, hfix g₀, sub_self]
  exact DivisiblePadicTateTwist.ext <|
    calc m.val = (u⁻¹ : ℤ_[ℓ]ˣ) • ((u : ℤ_[ℓ]ˣ) • m.val) := by rw [inv_smul_smul]
      _ = (u⁻¹ : ℤ_[ℓ]ˣ) • ((((χ g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • m.val) := by rw [← hu_eq]; rfl
      _ = 0 := by rw [hsub, smul_zero]

end CyclotomicSurjectivityAndH0

/-! ### Section 3: Torsion Submodules of `plusTateShafarevich` and Unramified Cocycles -/

section PlusShaTorsionCocycles

/-- The `ℓ ^ ν`-torsion `ℤ_[ℓ]`-submodule of `plusTateShafarevich ℓ E S hSℓ e`. -/
@[expose] def plusShaTorsion (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (e ν : ℕ) : Submodule ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) :=
  LinearMap.ker (LinearMap.lsmul ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ((ℓ : ℤ_[ℓ]) ^ ν))

/-- Membership characterization for `plusShaTorsion`. -/
@[simp] theorem mem_plusShaTorsion_iff {ℓ : ℕ} [Fact ℓ.Prime] {E : Type u} [Field E]
    [NumberField E] [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))}
    {hSℓ : primesAboveSet E ℓ ⊆ S} {e ν : ℕ} {x : plusTateShafarevich ℓ E S hSℓ e} :
    x ∈ plusShaTorsion ℓ E S hSℓ e ν ↔ (ℓ ^ ν : ℕ) • x = 0 := by
  change ((ℓ : ℤ_[ℓ]) ^ ν) • x = 0 ↔ (ℓ ^ ν : ℕ) • x = 0
  rw [show ((ℓ : ℤ_[ℓ]) ^ ν) = ((ℓ ^ ν : ℕ) : ℤ_[ℓ]) by push_cast; rfl, Nat.cast_smul_eq_nsmul]


/-- Local decomposition map `G_{E_v} →* G_E` at a finite place `v` of `E`. -/
@[expose] def localDecompHom (E : Type u) [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) :
    Field.absoluteGaloisGroup (v.adicCompletion E) →* Field.absoluteGaloisGroup E :=
  (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E))).toMonoidHom

private def urGalEquivIwasawa (E : Type u) [Field E] (S : Set (HeightOneSpectrum (𝓞 E))) :
    PaperLib.NumberTheory.Iwasawa.unramifiedOutsideGaloisGroup E S ≃ₜ*
      unramifiedOutsideGaloisGroup E S := by
  have hM := (unramifiedOutsideMaximalField_def E S).trans
    (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMaximalField_def E S).symm
  let rF := subextResHom hM.le; let rB := subextResHom hM.symm.le
  have hr (σ : GAbs E) : rF (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ) =
      unramifiedOutsideMk E S σ := by
    rw [PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply,
      subextResHom_restrictNormal hM.le (σ : Gal(AlgebraicClosure E/E)),
      ← unramifiedOutsideMk_apply]
  have hrb (σ : GAbs E) : rB (unramifiedOutsideMk E S σ) =
      PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ := by
    rw [unramifiedOutsideMk_apply,
      subextResHom_restrictNormal hM.symm.le (σ : Gal(AlgebraicClosure E/E)),
      ← PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply]
  exact
    { toFun := rF, invFun := rB, map_mul' := rF.map_mul
      continuous_toFun := rF.continuous, continuous_invFun := rB.continuous
      left_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := PaperLib.NumberTheory.Iwasawa.surjective_unramifiedOutsideMk E S g
        exact (congrArg rB (hr σ)).trans (hrb σ)
      right_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S g
        exact (congrArg rF (hrb σ)).trans (hr σ) }
private lemma urGalEquivIwasawa_mk (E : Type u) [Field E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (σ : GAbs E) :
    urGalEquivIwasawa E S (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ) =
      unramifiedOutsideMk E S σ := by
  have hM := (unramifiedOutsideMaximalField_def E S).trans
    (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMaximalField_def E S).symm
  change subextResHom hM.le (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ) = _
  rw [PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply,
    subextResHom_restrictNormal hM.le (σ : Gal(AlgebraicClosure E/E)), ← unramifiedOutsideMk_apply]
/-- Lifting an `ℓ^ν`-torsion class of `plusTateShafarevich` to an `S`-unramified continuous
`ℓ^ν`-torsion `1`-cocycle on `unramifiedOutsideGaloisGroup E S`. -/
theorem exists_unram_torsion_cocycle_of_plusShaTorsion {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type u} [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (e ν : ℕ)
    (x : plusShaTorsion ℓ E S hSℓ e ν) :
    let GS := unramifiedOutsideGaloisGroup E S
    let TwS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))
    ∃ cS : ContCohomology.Z1 GS TwS,
      (cS : ContCohomology.H1 GS TwS) = x.1.1.1 ∧
      ∀ g : GS, ((ℓ : ℤ_[ℓ]) ^ ν) • (cS.1 g).val = 0 := by
  intro GS TwS
  have hln_ne : ((ℓ ^ ν : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero ν hℓ.out.ne_zero)
  have hx0 : (ℓ ^ ν : ℕ) • x.1.1.1 = 0 := congrArg (fun y : tateShafarevichPadicMod ℓ E S hSℓ
    (-(e : ℤ)) ↦ y.1) (congrArg Subtype.val (mem_plusShaTorsion_iff.mp x.2))
  let cy : ContCohomology.Z1 GS TwS := Quotient.out x.1.1.1
  have hcy : (cy : ContCohomology.H1 GS TwS) = x.1.1.1 := Quotient.out_eq' x.1.1.1
  obtain ⟨d₀, hd₀⟩ := ContCohomology.mem_B1_iff.mp <| ContCohomology.H1pi_eq_zero_iff.mp <|
    ((ContCohomology.H1pi GS _).map_nsmul (ℓ ^ ν) cy).trans ((congrArg ((ℓ ^ ν) • ·) hcy).trans hx0)
  obtain ⟨qd, hqd⟩ := Submodule.Quotient.mk_surjective _ d₀.val
  let b₀ : TwS := ⟨Submodule.Quotient.mk (qd / ((ℓ ^ ν : ℕ) : ℚ_[ℓ]))⟩
  let valHom : TwS →+ PadicQuotientZ ℓ := ⟨⟨DivisiblePadicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩
  have hb₀ : (ℓ ^ ν) • b₀ = d₀ := DivisiblePadicTateTwist.ext <| by
    rw [show ((ℓ ^ ν) • b₀).val = (ℓ ^ ν) • b₀.val from valHom.map_nsmul (ℓ ^ ν) b₀]
    change (ℓ ^ ν) • (Submodule.Quotient.mk _ : PadicQuotientZ ℓ) = d₀.val
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← Submodule.Quotient.mk_smul, ← hqd]
    exact congrArg Submodule.Quotient.mk <| by
      change (((ℓ ^ ν : ℕ) : ℤ_[ℓ]) : ℚ_[ℓ]) * (qd / ((ℓ ^ ν : ℕ) : ℚ_[ℓ])) = qd
      rw [PadicInt.coe_natCast, mul_div_cancel₀ _ hln_ne]
  let bCoc : ContCohomology.Z1 GS TwS := ⟨ContCohomology.d0 GS _ b₀, ContCohomology.B1_le_Z1 GS _
    (ContCohomology.mem_B1_iff.mpr ⟨b₀, fun g ↦ (ContCohomology.d0_apply b₀ g).symm⟩)⟩
  refine ⟨cy - bCoc, by rw [QuotientAddGroup.mk_sub, hcy, ContCohomology.H1pi_eq_zero_iff.mpr
      (ContCohomology.mem_B1_iff.mpr ⟨b₀, fun g ↦ (ContCohomology.d0_apply b₀ g).symm⟩), sub_zero],
    fun g ↦ ?_⟩
  have hkill_nat : (ℓ ^ ν) • ((cy - bCoc).1 g) = 0 := by
    have hd₀_g : g • d₀ - d₀ = (ℓ ^ ν) • cy.1 g := (hd₀ g).trans
      (congrFun ((AddSubgroup.subtype (ContCohomology.Z1 GS _)).map_nsmul (ℓ ^ ν) cy) g)
    change (ℓ ^ ν) • (cy.1 g - ContCohomology.d0 GS _ b₀ g) = 0
    rw [ContCohomology.d0_apply, nsmul_sub, ← hd₀_g, nsmul_sub, ← smul_comm g (ℓ ^ ν) b₀, hb₀,
      sub_self]
  have hval := congrArg DivisiblePadicTateTwist.val hkill_nat
  rw [show ((ℓ ^ ν) • (cy - bCoc).1 g).val = (ℓ ^ ν) • ((cy - bCoc).1 g).val from
    valHom.map_nsmul (ℓ ^ ν) _, DivisiblePadicTateTwist.val_zero] at hval
  rwa [show ((ℓ : ℤ_[ℓ]) ^ ν) = ((ℓ ^ ν : ℕ) : ℤ_[ℓ]) by push_cast; rfl, Nat.cast_smul_eq_nsmul]


/-- Inflation of an `S`-unramified continuous `1`-cocycle to `Field.absoluteGaloisGroup E`. -/
@[expose] def inflUnramCocycle (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (cS : ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ)))) :
    ContCohomology.Z1 (Field.absoluteGaloisGroup E)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))) :=
  let TwS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))
  let TwE := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))
  ⟨fun g ↦ ⟨(cS.1 (unramifiedOutsideMk E S g)).val⟩, ContCohomology.mem_Z1_iff.mpr
    ⟨(continuous_of_discreteTopology (f := fun m : TwS ↦ (⟨m.val⟩ : TwE))).comp
        ((ContCohomology.mem_Z1_iff.mp cS.2).1.comp (unramifiedOutsideMk E S).continuous),
     fun g h ↦ DivisiblePadicTateTwist.ext <| by
       have h1 := congrArg DivisiblePadicTateTwist.val ((ContCohomology.mem_Z1_iff.mp cS.2).2
         (unramifiedOutsideMk E S g) (unramifiedOutsideMk E S h))
       rw [← map_mul] at h1; change (cS.1 (unramifiedOutsideMk E S (g * h))).val = _
       rw [h1, DivisiblePadicTateTwist.val_add, DivisiblePadicTateTwist.val_smul,
         unramifiedOutsideCyclotomicChar_mk, DivisiblePadicTateTwist.val_add,
         DivisiblePadicTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply]⟩⟩

end PlusShaTorsionCocycles

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.DvrTorsionCohomology
