/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicHermitianGenus

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Ambiguous Fractional Ideals and Rank-`1` CM Hermitian Genus

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) and let $(V, H)$ be a Hermitian space of dimension $1$ over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Identifying full $\mathcal{O}_E$-lattices in $V$ with
invertible fractional ideals of $E$ and analyzing ambiguous fractional ideals via Hilbert's
Theorem 90 and coprime local representatives, following H. Braun (*Ann. of Math.* (2) **42**
(1941), 831–868) and G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997,
§17), this module proves:

1. **Ambiguous fractional ideal subgroup indices**: `relIndex_principal_extUnitsHom` and
   `relIndex_extUnitsHom_ambFracSubgroup` compute the relative indices of extended principal
   $F$-ideals in extended fractional $F$-ideals (`classNumber F`) and of extended fractional
   $F$-ideals in `ambFracSubgroup` (`2 ^ (ramifiedSupport F E).card`).
2. **Universal rank-`1` lattice automorphism order**:
   `natCard_cmLatticeAut_eq_torsionOrder_of_rank_one` proves
   `Nat.card (CMLatticeAut H M) = Units.torsionOrder E` for *every* full $\mathcal{O}_E$-lattice
   $M \subseteq V$.
3. **Global isometry and local-global genus criteria**: `isCMLatticeIsometric_latOfFracIdeal_iff`
   characterizes global Hermitian isometry via principal coboundaries, while
   `inSameCMHermitianGenus_of_mul_conjFracUnits_eq` and
   `mul_conjFracUnits_eq_of_inSameCMHermitianGenus` show that two rank-`1` fractional-ideal
   lattices lie in the same adic CM Hermitian genus if and only if their ideals have equal
   conjugation norms.

## Main declarations

* `exists_coboundary_of_mul_conjFracUnits_eq_one`
* `relIndex_principal_extUnitsHom`
* `relIndex_extUnitsHom_ambFracSubgroup`
* `natCard_cmLatticeAut_eq_torsionOrder_of_rank_one`
* `isCMLatticeIsometric_latOfFracIdeal_iff`
* `inSameCMHermitianGenus_of_mul_conjFracUnits_eq`
* `mul_conjFracUnits_eq_of_inSameCMHermitianGenus`

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus
open scoped NumberField Pointwise TensorProduct WithZero nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneGenus
/-! ### 1. Conjugation on Fractional Ideals, Primes, and Ambiguous Subgroup Indices -/

section ConjBasic

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E}

/-- Galois conjugation ring equivalence on fractional `𝓞 E`-ideals. -/
@[expose]
def conjFracIdeal (hσ : Function.Involutive σ) :
    FractionalIdeal (𝓞 E)⁰ E ≃+* FractionalIdeal (𝓞 E)⁰ E := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let sub : Submodule (𝓞 E) E → Submodule (𝓞 E) E := fun I ↦
    { carrier := {x : E | σ x ∈ I}, zero_mem' := by simp [I.zero_mem]
      add_mem' := fun {x y} hx hy ↦ by
        change σ (x + y) ∈ I
        rw [map_add]
        exact I.add_mem hx hy
      smul_mem' := fun r {x} hx ↦ by
        have hcoe : σ (algebraMap (𝓞 E) E r) = algebraMap (𝓞 E) E (σO r) := rfl
        change σ (r • x) ∈ I
        rw [Algebra.smul_def, map_mul, hcoe, ← Algebra.smul_def]
        exact I.smul_mem (σO r) hx }
  have hfrac : ∀ {I : Submodule (𝓞 E) E}, IsFractional (𝓞 E)⁰ I → IsFractional (𝓞 E)⁰ (sub I) := by
    intro I ⟨a, ha0, ha⟩
    refine ⟨σO a, mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff σO σO.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha0)),
      fun b hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := ha (σ b) hb
    refine ⟨σO c, ?_⟩
    have h1 : σ (algebraMap (𝓞 E) E c) = σ (a • σ b) := congrArg σ hc
    rwa [Algebra.smul_def, map_mul, hσ b] at h1
  let f : FractionalIdeal (𝓞 E)⁰ E → FractionalIdeal (𝓞 E)⁰ E :=
    fun I ↦ ⟨sub I, hfrac I.isFractional⟩
  have hf_mem : ∀ (I : FractionalIdeal (𝓞 E)⁰ E) (x : E), x ∈ f I ↔ σ x ∈ I := fun _ _ ↦ Iff.rfl
  have hf_inv : Function.Involutive f := fun I ↦ FractionalIdeal.ext fun x ↦ by
    rw [hf_mem, hf_mem, hσ x]
  have hf_mono : ∀ {I J : FractionalIdeal (𝓞 E)⁰ E}, I ≤ J → f I ≤ f J := fun hIJ _ hx ↦ hIJ hx
  have hf_mul_le : ∀ I J : FractionalIdeal (𝓞 E)⁰ E, f I * f J ≤ f (I * J) := fun I J ↦
    FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦ by
      rw [hf_mem, map_mul]
      exact FractionalIdeal.mul_mem_mul hx hy
  exact
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv
      map_add' := fun I J ↦ le_antisymm
        (fun x hx ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := (FractionalIdeal.mem_add I J (σ x)).mp hx
          refine (FractionalIdeal.mem_add (f I) (f J) x).mpr
            ⟨σ a, by rwa [hf_mem, hσ], σ b, by rwa [hf_mem, hσ], ?_⟩
          rw [← map_add, hab, hσ])
        (sup_le (hf_mono le_sup_left) (hf_mono le_sup_right))
      map_mul' := fun I J ↦ le_antisymm
        (by have h := hf_mono (hf_mul_le (f I) (f J))
            rwa [hf_inv, hf_inv, hf_inv] at h)
        (hf_mul_le I J) }

private theorem conjFracIdeal_coeIdeal (hσ : Function.Involutive σ) (I : Ideal (𝓞 E)) :
    conjFracIdeal hσ (I : FractionalIdeal (𝓞 E)⁰ E) =
      ((I.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom : Ideal (𝓞 E)) :
        FractionalIdeal (𝓞 E)⁰ E) := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσO_inv : Function.Involutive σO := fun r ↦ RingOfIntegers.ext (hσ r)
  ext x
  change σ x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) ↔ _
  rw [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_coeIdeal]
  refine ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨σO r, ?_, ?_⟩, fun ⟨s, hs, hsx⟩ ↦ ⟨σO s, hs, ?_⟩⟩
  · change σO (σO r) ∈ I
    rwa [hσO_inv]
  · change σ (algebraMap (𝓞 E) E r) = x
    rw [hrx, hσ x]
  · change σ (algebraMap (𝓞 E) E s) = σ x
    rw [hsx]

private theorem conjFracIdeal_spanSingleton (hσ : Function.Involutive σ) (z : E) :
    conjFracIdeal hσ (FractionalIdeal.spanSingleton (𝓞 E)⁰ z) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (σ z) := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ext x
  change σ x ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ z ↔ _
  rw [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_spanSingleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨σO r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨σO s, ?_⟩⟩
  · change algebraMap (𝓞 E) E (σO r) * σ z = x
    have h1 := congrArg σ hr
    rwa [Algebra.smul_def, map_mul, hσ x] at h1
  · change algebraMap (𝓞 E) E (σO s) * z = σ x
    have h1 := congrArg σ hs
    rwa [Algebra.smul_def, map_mul, hσ z] at h1

/-- Galois conjugation automorphism on invertible fractional `𝓞 E`-ideals. -/
@[expose]
def conjFracUnits (hσ : Function.Involutive σ) :
    (FractionalIdeal (𝓞 E)⁰ E)ˣ ≃* (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  Units.mapEquiv (conjFracIdeal hσ).toMulEquiv

/-- Involutivity of `conjFracUnits`. -/
theorem conjFracUnits_involutive (hσ : Function.Involutive σ) :
    Function.Involutive (conjFracUnits hσ) := fun _ ↦ Units.ext ((conjFracIdeal hσ).left_inv _)

/-- Action of `conjFracUnits` on principal fractional ideals. -/
theorem conjFracUnits_toPrincipalIdeal (hσ : Function.Involutive σ) (z : Eˣ) :
    conjFracUnits hσ (toPrincipalIdeal (𝓞 E) E z) =
      toPrincipalIdeal (𝓞 E) E (Units.mk0 (σ (z : E)) ((map_ne_zero σ).mpr z.ne_zero)) := by
  apply Units.ext
  change conjFracIdeal hσ (toPrincipalIdeal (𝓞 E) E z : FractionalIdeal (𝓞 E)⁰ E) = _
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_mk0, conjFracIdeal_spanSingleton]

/-- Equal conjugation norms imply unit-norm ratio `𝔞₁⁻¹ * 𝔞₂`. -/
theorem quot_mul_conj_eq_one (hσ : Function.Involutive σ)
    {𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (h : 𝔞₁ * conjFracUnits hσ 𝔞₁ = 𝔞₂ * conjFracUnits hσ 𝔞₂) :
    (𝔞₂ * 𝔞₁⁻¹) * conjFracUnits hσ (𝔞₂ * 𝔞₁⁻¹) = 1 := by
  rw [map_mul, map_inv, mul_assoc, mul_left_comm (𝔞₁⁻¹), ← mul_assoc, ← h,
    mul_assoc, mul_left_comm (conjFracUnits hσ 𝔞₁), mul_inv_cancel, mul_one, mul_inv_cancel]

private def conjPrime (hσ : Function.Involutive σ) :
    HeightOneSpectrum (𝓞 E) ≃ HeightOneSpectrum (𝓞 E) := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσO_inv : Function.Involutive σO := fun r ↦ RingOfIntegers.ext (hσ r)
  let f : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 E) := fun P ↦
    ⟨P.asIdeal.comap σO.toRingHom, Ideal.IsPrime.comap σO.toRingHom, fun hbot ↦ P.ne_bot <| by
      rw [eq_bot_iff]
      intro r hr
      have hmem : σO r ∈ P.asIdeal.comap σO.toRingHom := by
        change σO (σO r) ∈ P.asIdeal
        rwa [hσO_inv]
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [hσO_inv r] using congrArg σO hmem⟩
  have hf_inv : Function.Involutive f := fun P ↦ HeightOneSpectrum.ext <| Ideal.ext fun r ↦ by
    change σO (σO r) ∈ P.asIdeal ↔ r ∈ P.asIdeal
    rw [hσO_inv r]
  exact ⟨f, f, hf_inv, hf_inv⟩

omit [NumberField E] in
private theorem conjPrime_asIdeal_eq_smul (hσ : Function.Involutive σ)
    (P : HeightOneSpectrum (𝓞 E)) : (conjPrime hσ P).asIdeal = σ • P.asIdeal := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ext r
  change σO r ∈ P.asIdeal ↔ r ∈ σ • P.asIdeal
  rw [Ideal.pointwise_smul_def,
    Ideal.mem_map_iff_of_surjective (MulSemiringAction.toRingHom (E ≃ₐ[F] E) (𝓞 E) σ)
      (MulSemiringAction.toRingAut (E ≃ₐ[F] E) (𝓞 E) σ).surjective]
  refine ⟨fun hr ↦ ⟨σO r, hr, RingOfIntegers.ext (hσ _)⟩, fun ⟨s, hs, hsr⟩ ↦ ?_⟩
  have h1 : σO r = s := RingOfIntegers.ext <| by
    have hc : algebraMap (𝓞 E) E r = σ (algebraMap (𝓞 E) E s) :=
      hsr ▸ NumberField.algebraMap_smul_eq_apply σ s
    change σ (algebraMap (𝓞 E) E r) = algebraMap (𝓞 E) E s
    rw [hc, hσ]
  rwa [h1]

private theorem conjFracUnits_unitOfPrime (hσ : Function.Involutive σ)
    (P : HeightOneSpectrum (𝓞 E)) :
    conjFracUnits hσ (P.unitOfPrime E) = (conjPrime hσ P).unitOfPrime E := by
  apply Units.ext
  change conjFracIdeal hσ (P.unitOfPrime E : FractionalIdeal (𝓞 E)⁰ E) =
    ((conjPrime hσ P).unitOfPrime E : FractionalIdeal (𝓞 E)⁰ E)
  rw [HeightOneSpectrum.coe_unitOfPrime, HeightOneSpectrum.coe_unitOfPrime,
    conjFracIdeal_coeIdeal]
  rfl

private theorem count_conjFracUnits (hσ : Function.Involutive σ)
    (P : HeightOneSpectrum (𝓞 E)) (𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    FractionalIdeal.count E P (conjFracUnits hσ 𝔞 : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.count E (conjPrime hσ P) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) := by
  classical
  conv_lhs => rw [FractionalIdeal.finprod_unitOfPrime_zpow_count 𝔞]
  conv_rhs => rw [FractionalIdeal.finprod_unitOfPrime_zpow_count 𝔞]
  apply finprod_induction (fun J : (FractionalIdeal (𝓞 E)⁰ E)ˣ ↦
    FractionalIdeal.count E P (conjFracUnits hσ J : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.count E (conjPrime hσ P) (J : FractionalIdeal (𝓞 E)⁰ E))
  · simp [FractionalIdeal.count_one]
  · intro a b ha hb
    simp only [map_mul, Units.val_mul,
      FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _), ha, hb]
  · intro Q
    simp only [map_zpow, conjFracUnits_unitOfPrime, Units.val_zpow_eq_zpow_val,
      HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
    have hinv_conj : Function.Involutive (conjPrime hσ) := (conjPrime hσ).left_inv
    have heq : (conjPrime hσ Q = P) ↔ (Q = conjPrime hσ P) :=
      ⟨fun h ↦ by rw [← h, hinv_conj Q], fun h ↦ by rw [h, hinv_conj P]⟩
    simp [heq]

/-- Subgroup of conjugation-invariant invertible fractional `𝓞 E`-ideals. -/
@[expose]
def ambFracSubgroup (hσ : Function.Involutive σ) :
    Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ where
  carrier := {𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ | conjFracUnits hσ 𝔞 = 𝔞}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_mul, ha, hb]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, map_inv, ha]

/-- Membership in `ambFracSubgroup hσ` unfolded to fixed-point equality under `conjFracUnits`. -/
@[scoped simp]
theorem mem_ambFracSubgroup_iff (hσ : Function.Involutive σ)
    (𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    𝔞 ∈ ambFracSubgroup hσ ↔ conjFracUnits hσ 𝔞 = 𝔞 :=
  Iff.rfl

end ConjBasic

section FactorizationAndExtension

private theorem count_finprod_unitOfPrime {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (exps : HeightOneSpectrum R → ℤ)
    (hcofin : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, exps v = 0)
    (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v
      (((∏ᶠ w : HeightOneSpectrum R, w.unitOfPrime K ^ exps w) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = exps v := by
  have hfin : (Function.mulSupport fun w : HeightOneSpectrum R ↦ w.unitOfPrime K ^ exps w).Finite :=
    (Filter.eventually_cofinite.mp hcofin).subset fun w hw h0 ↦
      hw (by dsimp only at h0 ⊢
             rw [h0, zpow_zero])
  have hcoe : (((∏ᶠ w : HeightOneSpectrum R, w.unitOfPrime K ^ exps w) :
        (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      ∏ᶠ w : HeightOneSpectrum R, (w.asIdeal : FractionalIdeal R⁰ K) ^ exps w :=
    (MonoidHom.map_finprod (Units.coeHom (FractionalIdeal R⁰ K)) hfin).trans
      (finprod_congr fun w ↦ by simp [HeightOneSpectrum.coe_unitOfPrime])
  rw [hcoe, FractionalIdeal.count_finprod K v exps hcofin]

/-- Hilbert Theorem 90 coboundary representation for norm-one fractional ideals. -/
theorem exists_coboundary_of_mul_conjFracUnits_eq_one {F E : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    {𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ} (hnorm : 𝔞 * conjFracUnits hσ 𝔞 = 1) :
    ∃ 𝔠 : (FractionalIdeal (𝓞 E)⁰ E)ˣ, 𝔞 = 𝔠 * (conjFracUnits hσ 𝔠)⁻¹ := by
  classical
  have hsum0 : ∀ P : HeightOneSpectrum (𝓞 E),
      FractionalIdeal.count E P (𝔞 : FractionalIdeal (𝓞 E)⁰ E) +
        FractionalIdeal.count E (conjPrime hσ P) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) = 0 := fun P ↦ by
    have hc := congrArg (fun u : (FractionalIdeal (𝓞 E)⁰ E)ˣ ↦
      FractionalIdeal.count E P (u : FractionalIdeal (𝓞 E)⁰ E)) hnorm
    rwa [Units.val_mul, Units.val_one, FractionalIdeal.count_mul E P 𝔞.ne_zero
      (conjFracUnits hσ 𝔞).ne_zero, FractionalIdeal.count_one, count_conjFracUnits] at hc
  let exps : HeightOneSpectrum (𝓞 E) → ℤ := fun P ↦
    if WellOrderingRel P (conjPrime hσ P) then
      FractionalIdeal.count E P (𝔞 : FractionalIdeal (𝓞 E)⁰ E)
    else 0
  have hexps_cofin : ∀ᶠ P : HeightOneSpectrum (𝓞 E) in Filter.cofinite, exps P = 0 :=
    Filter.Eventually.mono (FractionalIdeal.finite_factors (𝔞 : FractionalIdeal (𝓞 E)⁰ E))
      fun P hP ↦ by simp only [exps, hP, ite_self]
  let 𝔠 : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ᶠ P : HeightOneSpectrum (𝓞 E), P.unitOfPrime E ^ exps P
  refine ⟨𝔠, FractionalIdeal.units_ext_count fun P ↦ ?_⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val,
    FractionalIdeal.count_mul E P 𝔠.ne_zero (inv_ne_zero (conjFracUnits hσ 𝔠).ne_zero),
    FractionalIdeal.count_inv, count_conjFracUnits,
    count_finprod_unitOfPrime exps hexps_cofin P,
    count_finprod_unitOfPrime exps hexps_cofin (conjPrime hσ P)]
  have hinvP : conjPrime hσ (conjPrime hσ P) = P := (conjPrime hσ).left_inv P
  dsimp only [exps]
  rw [hinvP]
  by_cases heq : P = conjPrime hσ P
  · rw [← heq, ite_eq_right (irrefl P)]
    have h2 := hsum0 P
    rw [← heq] at h2
    omega
  · rcases trichotomous_of WellOrderingRel P (conjPrime hσ P) with hlt | hsame | hgt
    · rw [ite_eq_left hlt, ite_eq_right (asymm hlt)]
      omega
    · exact False.elim (heq hsame)
    · rw [ite_eq_right (asymm hgt), ite_eq_left hgt]
      have h2 := hsum0 P
      omega

/-- Hilbert Theorem 90 characterization of norm-one elements in a quadratic extension. -/
theorem norm_one_iff_exists_div_conj {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (c : Eˣ) :
    (c : E) * σ (c : E) = 1 ↔ ∃ y : Eˣ, (c : E) = (y : E) / σ (y : E) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hinv : Function.Involutive σ := cmInvolutive_of_ne_one hσ
  refine ⟨fun hnorm ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · by_cases hc : (c : E) = -1
    · obtain ⟨_, δ, hδ0, hσδ, -⟩ := exists_cmDiscr_anti_inv hσ
      exact ⟨Units.mk0 δ hδ0, by rw [hc, Units.val_mk0, hσδ, div_neg, div_self hδ0]⟩
    · have hw0 : (1 : E) + (c : E) ≠ 0 := fun h0 ↦ hc (by linear_combination h0)
      have hσw0 : σ ((1 : E) + (c : E)) ≠ 0 := (map_ne_zero σ).mpr hw0
      refine ⟨Units.mk0 ((1 : E) + (c : E)) hw0, ?_⟩
      rw [Units.val_mk0, eq_div_iff hσw0, map_add, map_one]
      linear_combination hnorm
  · have hy0 : (y : E) ≠ 0 := y.ne_zero
    have hσy0 : σ (y : E) ≠ 0 := (map_ne_zero σ).mpr hy0
    rw [hy, map_div₀, hinv (y : E)]
    field_simp [hy0, hσy0]

/-- Base-change homomorphism from fractional `𝓞 F`-ideal units to fractional `𝓞 E`-ideal units. -/
@[expose]
def extUnitsHom (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  Units.map (FractionalIdeal.extendedHom E (𝓞 E) :
    FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (𝓞 E)⁰ E).toMonoidHom

section NumberFieldPair

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField F] [NumberField E] in
private theorem mapRingEquiv_algebraMap_apply (σ : E ≃ₐ[F] E) (r : 𝓞 F) :
    RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 F) (𝓞 E) r) =
      algebraMap (𝓞 F) (𝓞 E) r :=
  RingOfIntegers.ext <| by
    change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) =
      algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]

omit [NumberField F] [NumberField E] in
private theorem mapRingEquiv_mem_map_asIdeal (σ : E ≃ₐ[F] E) (𝔭 : HeightOneSpectrum (𝓞 F))
    {b : 𝓞 E} (hb : b ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal) :
    RingOfIntegers.mapRingEquiv σ.toRingEquiv b ∈
      Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let J𝔭 : Ideal (𝓞 E) := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal
  have hle : J𝔭 ≤ J𝔭.comap σO.toRingHom := Ideal.map_le_iff_le_comap.mpr fun s hs ↦ by
    change σO (algebraMap (𝓞 F) (𝓞 E) s) ∈ J𝔭
    rw [mapRingEquiv_algebraMap_apply]
    exact Ideal.mem_map_of_mem _ hs
  exact hle hb

omit [NumberField F] [NumberField E] in
private theorem conjPrime_under {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (P : HeightOneSpectrum (𝓞 E)) : (conjPrime hσ P).under (𝓞 F) = P.under (𝓞 F) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun a ↦ ?_)
  change RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 F) (𝓞 E) a) ∈ P.asIdeal ↔
    algebraMap (𝓞 F) (𝓞 E) a ∈ P.asIdeal
  rw [mapRingEquiv_algebraMap_apply]

private theorem extUnitsHom_injective : Function.Injective (extUnitsHom F E) := fun a b hab ↦ by
  have : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq' rfl
  exact Units.ext (FractionalIdeal.extendedHom_injective (𝓞 F) F E (𝓞 E) (congrArg Units.val hab))

/-- Compatibility of `extUnitsHom` with principal fractional ideals. -/
theorem extUnitsHom_toPrincipalIdeal (x : Fˣ) :
    extUnitsHom F E (toPrincipalIdeal (𝓞 F) F x) =
      toPrincipalIdeal (𝓞 E) E (Units.map (algebraMap F E).toMonoidHom x) := by
  have : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq' rfl
  apply Units.ext
  simp only [extUnitsHom, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    coe_toPrincipalIdeal, FractionalIdeal.extendedHom_spanSingleton]
  congr 1
  exact IsLocalization.algebraMap_eq_map_map_submonoid (𝓞 F)⁰ (𝓞 E) F E ▸ rfl

/-- Every extended fractional ideal from `F` is Galois-invariant. -/
theorem extUnitsHom_range_le_ambFracSubgroup {σ : E ≃ₐ[F] E}
    (hσ : Function.Involutive σ) : (extUnitsHom F E).range ≤ ambFracSubgroup hσ := by
  rintro _ ⟨𝔟, rfl⟩
  change conjFracUnits hσ (extUnitsHom F E 𝔟) = extUnitsHom F E 𝔟
  refine FractionalIdeal.units_ext_count fun P ↦ ?_
  rw [count_conjFracUnits]
  change FractionalIdeal.count E (conjPrime hσ P)
      (FractionalIdeal.extendedHom E (𝓞 E) (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) =
    FractionalIdeal.count E P
      (FractionalIdeal.extendedHom E (𝓞 E) (𝔟 : FractionalIdeal (𝓞 F)⁰ F))
  rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended,
    FractionalIdeal.count_extended, conjPrime_under]
  congr 2
  have hover : (conjPrime hσ P).asIdeal.LiesOver (P.under (𝓞 F)).asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (conjPrime_under hσ P)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx ((P.under (𝓞 F)).asIdeal)
      (conjPrime hσ P).asIdeal (P.under (𝓞 F)).ne_bot,
    Ideal.ramificationIdx'_eq_ramificationIdx ((P.under (𝓞 F)).asIdeal) P.asIdeal
      (P.under (𝓞 F)).ne_bot,
    conjPrime_asIdeal_eq_smul, Ideal.ramificationIdx_smul]

/-- Relative index of extended principal `F`-ideals in extended fractional `F`-ideals equals
  `h_F`. -/
theorem relIndex_principal_extUnitsHom :
    ((toPrincipalIdeal (𝓞 F) F).range.map (extUnitsHom F E)).relIndex
      (extUnitsHom F E).range = classNumber F := by
  conv_lhs =>
    rw [MonoidHom.range_eq_map (extUnitsHom F E),
      Subgroup.relIndex_map_map_of_injective _ _ (extUnitsHom_injective (F := F) (E := E))]
  rw [Subgroup.relIndex_top_right, Subgroup.index,
    ← Nat.card_congr (ClassGroup.equiv F (R := 𝓞 F)).toEquiv, Nat.card_eq_fintype_card, classNumber]

omit [NumberField F] in
private theorem exists_coprime_mul_eq_toPrincipalIdeal
    (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    ∃ (x : Eˣ) (I : Ideal (𝓞 E)), I ≠ ⊥ ∧
      I ⊔ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = ⊤ ∧
      (𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E) =
        (toPrincipalIdeal (𝓞 E) E x : FractionalIdeal (𝓞 E)⁰ E) := by
  let J𝔭 : Ideal (𝓞 E) := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal
  have hJ𝔭_ne : J𝔭 ≠ 0 := Ideal.map_ne_bot_of_ne_bot 𝔭.ne_bot
  have : Fintype {P : Ideal (𝓞 E) // P ∣ J𝔭} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd J𝔭 hJ𝔭_ne
  have hfin : {P : Ideal (𝓞 E) | P.IsMaximal ∧ J𝔭 ≤ P}.Finite :=
    (Set.toFinite {P : Ideal (𝓞 E) | P ∣ J𝔭}).subset fun _ hP ↦ Ideal.dvd_iff_le.mpr hP.2
  obtain ⟨x₀, hx₀, I, hI_eq, hcop⟩ :=
    FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top 𝔞⁻¹ hfin
  have hI_ne : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hI_eq
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx₀) (𝔞⁻¹).ne_zero hI_eq.symm
  refine ⟨Units.mk0 x₀ hx₀, I, hI_ne, hcop, ?_⟩
  have hcancel : (𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (↑𝔞⁻¹ : FractionalIdeal (𝓞 E)⁰ E) = 1 := by
    exact_mod_cast 𝔞.mul_inv
  rw [hI_eq, mul_left_comm, hcancel, mul_one, coe_toPrincipalIdeal, Units.val_mk0]

end NumberFieldPair

section QuadFieldIndices

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

private theorem exists_ringOfIntegers_norm_elem {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (x : 𝓞 E) :
    ∃ r : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) r = x * RingOfIntegers.mapRingEquiv σ.toRingEquiv x := by
  let hinv := cmInvolutive_of_ne_one hσ
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcoe : algebraMap (𝓞 E) E (σO x) = σ (algebraMap (𝓞 E) E x) := rfl
  have hfix : σ (algebraMap (𝓞 E) E (x * σO x)) = algebraMap (𝓞 E) E (x * σO x) := by
    rw [map_mul, hcoe, map_mul, hinv]
    ring
  let f₀ : F := toBaseOfFixed hσ hfix
  have hf₀ : algebraMap F E f₀ = algebraMap (𝓞 E) E (x * σO x) := algebraMap_toBaseOfFixed hσ hfix
  obtain ⟨r, hr⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 F).mp
    (isIntegral_algebraMap_iff.mp (hf₀ ▸ (x * σO x).isIntegral_coe))
  refine ⟨r, FaithfulSMul.algebraMap_injective (𝓞 E) E ?_⟩
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
    IsScalarTower.algebraMap_apply (𝓞 F) F E, hr, hf₀]

private theorem eq_or_eq_conjPrime_of_under_eq {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {P₁ P₂ : HeightOneSpectrum (𝓞 E)} (hunder : P₁.under (𝓞 F) = P₂.under (𝓞 F)) :
    P₂ = P₁ ∨ P₂ = conjPrime (cmInvolutive_of_ne_one hσ) P₁ := by
  let hinv := cmInvolutive_of_ne_one hσ
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσO_inv : Function.Involutive σO := fun r ↦ RingOfIntegers.ext (hinv r)
  have hmul_mem : ∀ x ∈ P₁.asIdeal, x * σO x ∈ P₂.asIdeal := fun x hx ↦ by
    obtain ⟨r, hr_eq⟩ := exists_ringOfIntegers_norm_elem hσ x
    have hr_P₁ : r ∈ (P₁.under (𝓞 F)).asIdeal := by
      change algebraMap (𝓞 F) (𝓞 E) r ∈ P₁.asIdeal
      rw [hr_eq]
      exact P₁.asIdeal.mul_mem_right (σO x) hx
    rw [hunder] at hr_P₁
    exact hr_eq ▸ hr_P₁
  by_contra hnot
  obtain ⟨hne₁, hne₂⟩ := not_or.mp hnot
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp fun hle : (P₁.asIdeal : Set (𝓞 E)) ⊆ P₂.asIdeal ↦
    hne₁ (HeightOneSpectrum.ext (P₁.isMaximal.eq_of_le P₂.isPrime.ne_top hle).symm)
  let P₁' := conjPrime hinv P₁
  obtain ⟨y₀, hy₀₁, hy₀₂⟩ := Set.not_subset.mp fun hle : (P₁'.asIdeal : Set (𝓞 E)) ⊆ P₂.asIdeal ↦
    hne₂ (HeightOneSpectrum.ext (P₁'.isMaximal.eq_of_le P₂.isPrime.ne_top hle).symm)
  let y : 𝓞 E := σO y₀
  have hy₁ : y ∈ P₁.asIdeal := hy₀₁
  have hσy₂ : σO y ∉ P₂.asIdeal := by
    dsimp only [y]
    rwa [hσO_inv]
  have hσx₂ : σO x ∈ P₂.asIdeal := (P₂.isPrime.mem_or_mem (hmul_mem x hx₁)).resolve_left hx₂
  have hy₂ : y ∈ P₂.asIdeal := (P₂.isPrime.mem_or_mem (hmul_mem y hy₁)).resolve_right hσy₂
  rcases P₂.isPrime.mem_or_mem (hmul_mem (x + y) (P₁.asIdeal.add_mem hx₁ hy₁)) with hsum | hσsum
  · exact hx₂ (by simpa using P₂.asIdeal.sub_mem hsum hy₂)
  · rw [map_add] at hσsum
    exact hσy₂ (by simpa using P₂.asIdeal.sub_mem hσsum hσx₂)

private theorem ramifiedSupport_prime_props (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E →
      ∃ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = 𝔭 ∧ P.asIdeal.ramificationIdx (𝓞 F) = 2 ∧
        ∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) = 𝔭 → Q = P) ∧
    (𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E →
      ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = 𝔭 →
        P.asIdeal.ramificationIdx (𝓞 F) = 1) := by
  have : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 E)) :=
    (Algebra.QuasiFinite.finite_primesOver 𝔭.asIdeal).fintype
  have hsum : ∑ q : 𝔭.asIdeal.primesOver (𝓞 E),
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal (𝓞 E),
      (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E).symm,
      Algebra.IsQuadraticExtension.finrank_eq_two F E]
  refine ⟨fun hram ↦ ?_, fun hunram P hP ↦ ?_⟩
  · obtain ⟨q₀, hq₀_gt⟩ := TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp hram
    have hq₀_bot : q₀.1 ≠ ⊥ := fun hbot ↦ 𝔭.ne_bot <| by
      have hdef := Ideal.over_def q₀.1 𝔭.asIdeal
      rwa [hbot, Ideal.under_bot] at hdef
    let P : HeightOneSpectrum (𝓞 E) := ⟨q₀.1, q₀.2.1, hq₀_bot⟩
    have hterm_pos : ∀ q : 𝔭.asIdeal.primesOver (𝓞 E),
        0 < q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) := fun q ↦ by
      have : q.1.IsPrime := q.2.1
      exact Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 F) q.1) (Ideal.inertiaDeg_pos q.1 (𝓞 F))
    have hf₀_pos : 0 < q₀.1.inertiaDeg (𝓞 F) := by
      have : q₀.1.IsPrime := q₀.2.1
      exact Ideal.inertiaDeg_pos q₀.1 (𝓞 F)
    let g : 𝔭.asIdeal.primesOver (𝓞 E) → ℕ :=
      fun q ↦ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F)
    have hle_sum : g q₀ ≤ 2 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ q₀)
    dsimp only [g] at hle_sum
    refine ⟨P, HeightOneSpectrum.under_eq_iff_liesOver.mpr q₀.2.2, by nlinarith, fun Q hQ ↦ ?_⟩
    by_contra hQP
    let q₁ : 𝔭.asIdeal.primesOver (𝓞 E) :=
      ⟨Q.asIdeal, Q.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hQ⟩
    have hq₁_ne : q₁ ≠ q₀ := fun heq ↦ hQP (HeightOneSpectrum.ext (congrArg Subtype.val heq))
    have hpair_le : g q₁ + g q₀ ≤ ∑ q : 𝔭.asIdeal.primesOver (𝓞 E), g q := by
      rw [← Finset.sum_pair hq₁_ne]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hpos₁ := hterm_pos q₁
    dsimp only [g] at hpair_le
    nlinarith
  · have hnot_gt : ¬ (1 < P.asIdeal.ramificationIdx (𝓞 F)) := fun hgt ↦
      hunram (TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mpr
        ⟨⟨P.asIdeal, P.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hP⟩, hgt⟩)
    have hpos := Ideal.ramificationIdx_pos (𝓞 F) P.asIdeal
    omega

/-- Relative index of extended fractional `F`-ideals inside `ambFracSubgroup` equals
  `2^|Ram(E/F)|`. -/
theorem relIndex_extUnitsHom_ambFracSubgroup {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    (extUnitsHom F E).range.relIndex (ambFracSubgroup (cmInvolutive_of_ne_one hσ)) =
      2 ^ (TauCeti.NumberField.ramifiedSupport F E).card := by
  classical
  let hinv := cmInvolutive_of_ne_one hσ
  let S := TauCeti.NumberField.ramifiedSupport F E
  choose ramP hramP_under hramP_idx hramP_uniq using fun 𝔭 : S ↦
    (ramifiedSupport_prime_props (F := F) (E := E) 𝔭.1).1 𝔭.2
  have hramP_inj : ∀ 𝔭₁ 𝔭₂ : S, ramP 𝔭₁ = ramP 𝔭₂ ↔ 𝔭₁ = 𝔭₂ := fun 𝔭₁ 𝔭₂ ↦
    ⟨fun h ↦ Subtype.ext <| by rw [← hramP_under 𝔭₁, ← hramP_under 𝔭₂, h], congrArg ramP⟩
  let Ψ : ambFracSubgroup hinv →* (S → Multiplicative (ZMod 2)) :=
    { toFun := fun 𝔞 𝔭 ↦ Multiplicative.ofAdd
        ((FractionalIdeal.count E (ramP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) : ZMod 2))
      map_one' := funext fun _ ↦ by simp [FractionalIdeal.count_one]
      map_mul' := fun 𝔞₁ 𝔞₂ ↦ funext fun 𝔭 ↦ by
        simp only [Subgroup.coe_mul, Units.val_mul,
          FractionalIdeal.count_mul E (ramP 𝔭) 𝔞₁.1.ne_zero 𝔞₂.1.ne_zero, Int.cast_add,
          ofAdd_add, Pi.mul_apply] }
  have hΨ_surj : Function.Surjective Ψ := fun f ↦ by
    let 𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
      ∏ 𝔭 : S, (ramP 𝔭).unitOfPrime E ^ ((Multiplicative.toAdd (f 𝔭)).val : ℤ)
    have h𝔞_amb : 𝔞 ∈ ambFracSubgroup hinv := by
      change conjFracUnits hinv 𝔞 = 𝔞
      dsimp only [𝔞]
      rw [map_prod]
      refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
      rw [map_zpow, conjFracUnits_unitOfPrime,
        hramP_uniq 𝔭 _ ((conjPrime_under hinv (ramP 𝔭)).trans (hramP_under 𝔭))]
    refine ⟨⟨𝔞, h𝔞_amb⟩, funext fun 𝔭₀ ↦ ?_⟩
    have hcoe : (𝔞 : FractionalIdeal (𝓞 E)⁰ E) =
        ∏ 𝔭 : S, ((ramP 𝔭).asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^
          ((Multiplicative.toAdd (f 𝔭)).val : ℤ) :=
      (map_prod (Units.coeHom (FractionalIdeal (𝓞 E)⁰ E)) _ Finset.univ).trans
        (Finset.prod_congr rfl fun 𝔭 _ ↦ by simp [HeightOneSpectrum.coe_unitOfPrime])
    have hcnt : FractionalIdeal.count E (ramP 𝔭₀) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) =
        ((Multiplicative.toAdd (f 𝔭₀)).val : ℤ) := by
      rw [hcoe, FractionalIdeal.count_prod E (ramP 𝔭₀) Finset.univ _
        (fun 𝔭 _ ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr (ramP 𝔭).ne_bot))]
      have hterm : ∀ 𝔭 : S, FractionalIdeal.count E (ramP 𝔭₀)
          (((ramP 𝔭).asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^
            ((Multiplicative.toAdd (f 𝔭)).val : ℤ)) =
          if 𝔭 = 𝔭₀ then ((Multiplicative.toAdd (f 𝔭₀)).val : ℤ) else 0 := fun 𝔭 ↦ by
        rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal, hramP_inj]
        split_ifs with h
        · subst h
          ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ 𝔭₀)]
    change Multiplicative.ofAdd
      ((FractionalIdeal.count E (ramP 𝔭₀) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) : ZMod 2)) = f 𝔭₀
    rw [hcnt, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hΨ_ker : Ψ.ker = (extUnitsHom F E).range.subgroupOf (ambFracSubgroup hinv) := by
    ext 𝔞
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
    constructor
    · intro hker
      choose liftP hliftP using HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E)
      let expsF : HeightOneSpectrum (𝓞 F) → ℤ := fun 𝔭 ↦
        if 𝔭 ∈ S then FractionalIdeal.count E (liftP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) / 2
        else FractionalIdeal.count E (liftP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E)
      have hinj : Function.Injective liftP := fun 𝔭₁ 𝔭₂ h12 ↦ by
        rw [← hliftP 𝔭₁, ← hliftP 𝔭₂, h12]
      have hexpsF_cofin : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in Filter.cofinite, expsF 𝔭 = 0 :=
        Filter.Eventually.mono
          (hinj.tendsto_cofinite (FractionalIdeal.finite_factors (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E)))
          fun 𝔭 h0 ↦ by
            have h0' : FractionalIdeal.count E (liftP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) = 0 := h0
            simp [expsF, h0']
      let 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
        ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.unitOfPrime F ^ expsF 𝔭
      refine ⟨𝔟, FractionalIdeal.units_ext_count fun P ↦ ?_⟩
      let 𝔭 : HeightOneSpectrum (𝓞 F) := P.under (𝓞 F)
      change FractionalIdeal.count E P
          (FractionalIdeal.extendedHom E (𝓞 E) (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) =
        FractionalIdeal.count E P (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E)
      rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended,
        count_finprod_unitOfPrime expsF hexpsF_cofin 𝔭,
        Ideal.ramificationIdx'_eq_ramificationIdx 𝔭.asIdeal P.asIdeal 𝔭.ne_bot]
      have hcnt_eq : FractionalIdeal.count E (liftP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) =
          FractionalIdeal.count E P (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) := by
        rcases eq_or_eq_conjPrime_of_under_eq hσ (hliftP 𝔭).symm with hsame | hconj
        · rw [hsame]
        · rw [hconj, ← count_conjFracUnits, show conjFracUnits hinv 𝔞.1 = 𝔞.1 from 𝔞.2]
      by_cases hmem : 𝔭 ∈ S
      · have hP_ram : P = ramP ⟨𝔭, hmem⟩ := hramP_uniq ⟨𝔭, hmem⟩ P rfl
        have hdvd : (2 : ℤ) ∣ FractionalIdeal.count E P (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) := by
          rw [hP_ram]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
            (Multiplicative.toAdd.injective (congrFun hker ⟨𝔭, hmem⟩))
        dsimp only [expsF]
        rw [ite_eq_left hmem, hcnt_eq, hP_ram, hramP_idx ⟨𝔭, hmem⟩, ← hP_ram, Nat.cast_ofNat,
          Int.mul_ediv_cancel' hdvd]
      · dsimp only [expsF]
        rw [ite_eq_right hmem, hcnt_eq,
          (ramifiedSupport_prime_props (F := F) (E := E) 𝔭).2 hmem P rfl, Nat.cast_one, one_mul]
    · rintro ⟨𝔟, h𝔟⟩
      ext 𝔭
      change Multiplicative.ofAdd
        ((FractionalIdeal.count E (ramP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) : ZMod 2)) = 1
      have hover : (ramP 𝔭).asIdeal.LiesOver 𝔭.1.asIdeal :=
        HeightOneSpectrum.under_eq_iff_liesOver.mp (hramP_under 𝔭)
      have hcnt : FractionalIdeal.count E (ramP 𝔭) (𝔞.1 : FractionalIdeal (𝓞 E)⁰ E) =
          2 * FractionalIdeal.count F 𝔭.1 (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← h𝔟]
        change FractionalIdeal.count E (ramP 𝔭)
          (FractionalIdeal.extendedHom E (𝓞 E) (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) = _
        rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended, hramP_under 𝔭,
          Ideal.ramificationIdx'_eq_ramificationIdx 𝔭.1.asIdeal (ramP 𝔭).asIdeal 𝔭.1.ne_bot,
          hramP_idx 𝔭, Nat.cast_ofNat]
      rw [hcnt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_mul_right 2 _), ofAdd_zero]
  rw [Subgroup.relIndex, ← hΨ_ker, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Ψ hΨ_surj).toEquiv,
    Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  simp [Nat.card_eq_fintype_card, S]

end QuadFieldIndices

end FactorizationAndExtension

/-! ### 2. Rank-`1` Fractional Ideal Dictionary, Automorphisms, and Local-Global Genus -/

private def smulLinearEquiv (E V : Type*) [Field E] [AddCommGroup V] [Module E V]
    (c : Eˣ) : V ≃ₗ[E] V where
  toFun := ((c : E) • ·)
  invFun := (((c⁻¹ : Eˣ) : E) • ·)
  map_add' := smul_add (c : E)
  map_smul' a v := smul_comm (c : E) a v
  left_inv v := by
    dsimp only
    rw [← mul_smul, Units.inv_mul, one_smul]
  right_inv v := by
    dsimp only
    rw [← mul_smul, Units.mul_inv, one_smul]

section RankOneCoord

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- Full `𝓞 E`-lattice in a rank-one `E`-space cut out by a fractional `𝓞 E`-ideal. -/
@[expose]
def fracIdealLattice [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {ι : Type*} [Unique ι] (bV : Module.Basis ι E V) (I : FractionalIdeal (𝓞 E)⁰ E) :
    Submodule (𝓞 E) V where
  carrier := {v : V | bV.repr v default ∈ I}
  zero_mem' := by simp [I.zero_mem]
  add_mem' {x y} hx hy := by
    change bV.repr (x + y) default ∈ I
    rw [map_add, Finsupp.add_apply]
    exact I.coeToSubmodule.add_mem hx hy
  smul_mem' r {x} hx := by
    change bV.repr (r • x) default ∈ I
    rw [← algebraMap_smul E r x, map_smul, Finsupp.smul_apply, algebraMap_smul E r]
    exact I.coeToSubmodule.smul_mem r hx

private theorem repr_smul_basis0 {ι : Type*} [Unique ι] (bV : Module.Basis ι E V) (c : E) :
    bV.repr (c • bV default) default = c := by
  rw [map_smul, Finsupp.smul_apply, bV.repr_self, smul_eq_mul, Finsupp.single_eq_same, mul_one]

private theorem basis0_smul_repr {ι : Type*} [Unique ι] (bV : Module.Basis ι E V)
    (v : V) :
    (bV.repr v default) • bV default = v := by
  let _ : Fintype ι := Fintype.ofSubsingleton default
  conv_rhs => rw [← bV.sum_repr v]
  rw [Fintype.sum_unique]

/-- Every full `𝓞 E`-lattice on a rank-one space equals `fracIdealLattice bV 𝔞` for an invertible
  ideal `𝔞`. -/
theorem exists_fracUnits_latOfFracIdeal_eq [NumberField E] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] {ι : Type*} [Unique ι]
    (bV : Module.Basis ι E V) {M : Submodule (𝓞 E) V}
    (hM : IsFullOELattice (E := E) M) :
    ∃ 𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ,
      fracIdealLattice bV (𝔞 : FractionalIdeal (𝓞 E)⁰ E) = M := by
  let coordLin : V →ₗ[𝓞 E] E :=
    (Finsupp.lapply (default : ι) ∘ₗ bV.repr.toLinearMap).restrictScalars (𝓞 E)
  let IM : Submodule (𝓞 E) E := M.map coordLin
  have : Module.Finite (𝓞 E) M := hM.2
  have hIM_eq : IM = (⊤ : Submodule (𝓞 E) M).map (coordLin.comp M.subtype) := by
    ext c
    simp [IM]
  let I₀ : FractionalIdeal (𝓞 E)⁰ E :=
    ⟨IM, FractionalIdeal.isFractional_of_fg (hIM_eq ▸ Module.Finite.fg_top.map _)⟩
  have hlat_eq : fracIdealLattice bV I₀ = M := by
    ext v
    change bV.repr v default ∈ IM ↔ v ∈ M
    refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
    change bV.repr w default = bV.repr v default at hw_eq
    rwa [← basis0_smul_repr bV v, ← hw_eq, basis0_smul_repr bV w]
  have hI₀_ne : I₀ ≠ 0 := fun h0 ↦ by
    have hM_bot : M ≤ ⊥ := fun v hv ↦ by
      have hvL : v ∈ fracIdealLattice bV I₀ := hlat_eq.symm ▸ hv
      have hv0 : bV.repr v default ∈ (0 : FractionalIdeal (𝓞 E)⁰ E) := h0 ▸ hvL
      rw [FractionalIdeal.mem_zero_iff] at hv0
      rw [Submodule.mem_bot, ← basis0_smul_repr bV v, hv0, zero_smul]
    have hspan_bot : Submodule.span E (M : Set V) ≤ ⊥ := Submodule.span_le.mpr fun v hv ↦
      (Submodule.mem_bot E).mpr ((Submodule.mem_bot (𝓞 E)).mp (hM_bot hv))
    rw [hM.1] at hspan_bot
    exact (bV.ne_zero default) ((Submodule.mem_bot E).mp (hspan_bot Submodule.mem_top))
  exact ⟨Units.mk0 I₀ hI₀_ne, by rwa [Units.val_mk0]⟩

private theorem smul_mem_latOfFracIdeal_iff [NumberField E] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] {ι : Type*} [Unique ι]
    (bV : Module.Basis ι E V) (c : Eˣ)
    (𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    (∀ v : V, (c : E) • v ∈ fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) ↔
        v ∈ fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E)) ↔
      𝔞₂ = toPrincipalIdeal (𝓞 E) E c * 𝔞₁ := by
  refine ⟨fun h ↦ Units.ext <| le_antisymm (fun x hx ↦ ?_) ?_, fun h v ↦ ?_⟩
  · let y : E := ((c⁻¹ : Eˣ) : E) * x
    have hcy : (c : E) * y = x := by
      dsimp only [y]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have hy_mem : y ∈ (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E) := by
      have h1 := (h (y • bV default)).mp
      change bV.repr ((c : E) • (y • bV default)) default ∈ (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) →
        bV.repr (y • bV default) default ∈ (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E) at h1
      rw [← mul_smul, hcy, repr_smul_basis0, repr_smul_basis0] at h1
      exact h1 hx
    rw [Units.val_mul, coe_toPrincipalIdeal, ← hcy]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy_mem
  · rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mul_le]
    intro z hz y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (S := (𝓞 E)⁰)).mp hz
    have hcy : (c : E) * y ∈ (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) := by
      have h1 := (h (y • bV default)).mpr
      change bV.repr (y • bV default) default ∈ (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E) →
        bV.repr ((c : E) • (y • bV default)) default ∈ (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) at h1
      rw [← mul_smul, repr_smul_basis0, repr_smul_basis0] at h1
      exact h1 hy
    rw [smul_mul_assoc]
    exact 𝔞₂.1.coeToSubmodule.smul_mem r hcy
  · subst h
    change bV.repr ((c : E) • v) default ∈
        ((toPrincipalIdeal (𝓞 E) E c * 𝔞₁ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
          FractionalIdeal (𝓞 E)⁰ E) ↔
      bV.repr v default ∈ (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    let x : E := bV.repr v default
    refine ⟨fun hcx ↦ ?_, fun hx ↦ ?_⟩
    · have hinv_eq : ((c⁻¹ : Eˣ) : E) * ((c : E) * x) = x := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ ((c⁻¹ : Eˣ) : E)) hcx
      have hunit : (toPrincipalIdeal (𝓞 E) E c⁻¹ * (toPrincipalIdeal (𝓞 E) E c * 𝔞₁) :
          (FractionalIdeal (𝓞 E)⁰ E)ˣ) = 𝔞₁ := by rw [map_inv, inv_mul_cancel_left]
      have hval := congrArg Units.val hunit
      rw [Units.val_mul, coe_toPrincipalIdeal] at hval
      rwa [hval, hinv_eq] at hmul
    · rw [Units.val_mul, coe_toPrincipalIdeal]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx

end RankOneCoord

section RankOneGenus

variable {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

omit [NumberField F] [Algebra.IsQuadraticExtension F E] in
private theorem cmIsometry_latOfFracIdeal_iff (H : CMHermitianSpace F E σ V)
    {ι : Type*} [Unique ι] (bV : Module.Basis ι E V)
    (𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (f : V ≃ₗ[E] V) :
    ((∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
        ∀ v : V, f v ∈ fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) ↔
          v ∈ fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E)) ↔
      ∃ c : Eˣ, (∀ v : V, f v = (c : E) • v) ∧ (c : E) * σ (c : E) = 1 ∧
        𝔞₂ = toPrincipalIdeal (𝓞 E) E c * 𝔞₁ := by
  have he₀_ne : bV default ≠ 0 := bV.ne_zero default
  have hform_ne : H.form (bV default) (bV default) ≠ 0 :=
    fun h0 ↦ he₀_ne <| H.nondegenerate (bV default) fun y ↦ by
    rw [← basis0_smul_repr bV y, H.form_smul_right, h0, mul_zero]
  refine ⟨fun ⟨hf_form, hf_lat⟩ ↦ ?_, fun ⟨c, hf_eq, hc_norm, hlat_c⟩ ↦ ?_⟩
  · let a : E := bV.repr (f (bV default)) default
    have hf_eq : ∀ w : V, f w = a • w := fun w ↦ by
      conv_lhs => rw [← basis0_smul_repr bV w]
      rw [f.map_smul, ← basis0_smul_repr bV (f (bV default)), smul_smul, mul_comm, ← smul_smul,
        basis0_smul_repr bV w]
    have ha_ne : a ≠ 0 := fun h0 ↦ he₀_ne <| f.injective <| by
      rw [hf_eq (bV default), h0, zero_smul, map_zero]
    let c : Eˣ := Units.mk0 a ha_ne
    have hc_norm : (c : E) * σ (c : E) = 1 := by
      have hpres := hf_form (bV default) (bV default)
      rw [hf_eq (bV default), H.form_smul_left, H.form_smul_right, ← mul_assoc] at hpres
      exact mul_right_cancel₀ hform_ne (hpres.trans (one_mul _).symm)
    refine ⟨c, hf_eq, hc_norm, (smul_mem_latOfFracIdeal_iff bV c 𝔞₁ 𝔞₂).mp fun v ↦ ?_⟩
    change a • v ∈ _ ↔ v ∈ _
    rw [← hf_eq v]
    exact hf_lat v
  · refine ⟨fun x y ↦ ?_, fun v ↦ ?_⟩
    · rw [hf_eq x, hf_eq y, H.form_smul_left, H.form_smul_right, ← mul_assoc, hc_norm, one_mul]
    · rw [hf_eq v]
      exact (smul_mem_latOfFracIdeal_iff bV c 𝔞₁ 𝔞₂).mpr hlat_c v

/-- **Universal Rank-`1` Unitary Lattice Automorphism Cardinality**: over any CM quadratic
extension `E / F` (`σ ≠ 1`), for *every* `CMHermitianSpace` of dimension `1` and *every* full
`𝓞 E`-lattice `M ⊆ V`, `Nat.card (CMLatticeAut H M) = Units.torsionOrder E`. -/
theorem natCard_cmLatticeAut_eq_torsionOrder_of_rank_one [IsTotallyReal F]
    [IsTotallyComplex E] [FiniteDimensional E V] (hσ : σ ≠ 1) (H : CMHermitianSpace F E σ V)
    (hrk : Module.finrank E V = 1) (M : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) M) :
    Nat.card (CMLatticeAut H M) = Units.torsionOrder E := by
  have : Unique (Fin (Module.finrank E V)) := hrk ▸ inferInstance
  let bV := Module.finBasis E V
  obtain ⟨𝔞, rfl⟩ := exists_fracUnits_latOfFracIdeal_eq bV hfull
  have toUnit : ∀ g : CMLatticeAut H (fracIdealLattice bV (𝔞 : FractionalIdeal (𝓞 E)⁰ E)),
      ∃ u : cmNormOneUnits F E σ, ∀ v : V, g.1 v = algebraMap (𝓞 E) E u.1 • v := fun g ↦ by
    obtain ⟨c, hg_eq, hc_norm, hlat_c⟩ :=
      (cmIsometry_latOfFracIdeal_iff H bV 𝔞 𝔞 g.1).mp g.2
    have hprin1 : toPrincipalIdeal (𝓞 E) E c = 1 := by
      simpa using (congrArg (· * 𝔞⁻¹) hlat_c).symm
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff c).mp hprin1
    have hu_val : algebraMap (𝓞 E) E u = (c : E) := congrArg Units.val hu
    have hu_norm : u ∈ cmNormOneUnits F E σ := by
      rw [mem_cmNormOneUnits_iff, hu_val]
      exact hc_norm
    exact ⟨⟨u, hu_norm⟩, fun v ↦ by rw [hg_eq v, ← hu_val]⟩
  let fromUnit : cmNormOneUnits F E σ →
      CMLatticeAut H (fracIdealLattice bV (𝔞 : FractionalIdeal (𝓞 E)⁰ E)) := fun u ↦
    let c : Eˣ := Units.map (algebraMap (𝓞 E) E).toMonoidHom u.1
    ⟨smulLinearEquiv E V c, (cmIsometry_latOfFracIdeal_iff H bV 𝔞 𝔞 _).mpr ⟨c, fun _ ↦ rfl,
      mem_cmNormOneUnits_iff.mp u.2,
      by rw [(FractionalIdeal.toPrincipalIdeal_eq_one_iff c).mpr ⟨u.1, rfl⟩, one_mul]⟩⟩
  let eqv : CMLatticeAut H (fracIdealLattice bV (𝔞 : FractionalIdeal (𝓞 E)⁰ E)) ≃
      cmNormOneUnits F E σ :=
    { toFun := fun g ↦ (toUnit g).choose, invFun := fromUnit
      left_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ ((toUnit g).choose_spec v).symm
      right_inv := fun u ↦ Subtype.ext <| Units.ext <|
        FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
          have hv := congrArg (fun w ↦ bV.repr w default) ((toUnit (fromUnit u)).choose_spec (bV
            default))
          change bV.repr (algebraMap (𝓞 E) E u.1 • bV default) default =
            bV.repr (algebraMap (𝓞 E) E ((toUnit (fromUnit u)).choose).1 • bV default) default at hv
          rw [repr_smul_basis0, repr_smul_basis0] at hv
          exact hv.symm }
  rw [Nat.card_congr eqv, (cmNormOneUnits_eq_torsion hσ).2]

/-- Global Hermitian isometry criterion between rank-one fractional-ideal lattices. -/
theorem isCMLatticeIsometric_latOfFracIdeal_iff (hσ : σ ≠ 1) (H : CMHermitianSpace F E σ V)
    {ι : Type*} [Unique ι] (bV : Module.Basis ι E V)
    (𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    IsCMLatticeIsometric H (fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E))
        (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E)) ↔
      ∃ y : Eˣ, 𝔞₂ = toPrincipalIdeal (𝓞 E) E y *
        (conjFracUnits (cmInvolutive_of_ne_one hσ) (toPrincipalIdeal (𝓞 E) E y))⁻¹ * 𝔞₁ := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨y, hy_eq⟩ ↦ ?_⟩
  · obtain ⟨c, -, hc_norm, hlat_c⟩ := (cmIsometry_latOfFracIdeal_iff H bV 𝔞₁ 𝔞₂ f).mp hf
    obtain ⟨y, hy⟩ := (norm_one_iff_exists_div_conj hσ c).mp hc_norm
    refine ⟨y, ?_⟩
    rw [hlat_c, conjFracUnits_toPrincipalIdeal, ← map_inv, ← map_mul]
    congr 2
    apply Units.ext
    rw [hy, div_eq_mul_inv]
    rfl
  · let σy : Eˣ := Units.mk0 (σ (y : E)) ((map_ne_zero σ).mpr y.ne_zero)
    let c : Eˣ := y * σy⁻¹
    have hc_val : (c : E) = (y : E) / σ (y : E) := by
      dsimp only [c, σy]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]
    have hc_norm : (c : E) * σ (c : E) = 1 := (norm_one_iff_exists_div_conj hσ c).mpr ⟨y, hc_val⟩
    have hlat_c : 𝔞₂ = toPrincipalIdeal (𝓞 E) E c * 𝔞₁ := by
      rw [hy_eq, conjFracUnits_toPrincipalIdeal, ← map_inv, ← map_mul]
    exact ⟨smulLinearEquiv E V c,
      (cmIsometry_latOfFracIdeal_iff H bV 𝔞₁ 𝔞₂ _).mpr ⟨c, fun _ ↦ rfl, hc_norm, hlat_c⟩⟩

section WithBaseModule

variable [Module F V] [IsScalarTower F E V]


private theorem adicBaseLattice_latOfFracIdeal_mul_coeIdeal_eq (hσ : σ ≠ 1)
    {ι : Type*} [Unique ι] (bV : Module.Basis ι E V) (𝔭 : HeightOneSpectrum (𝓞 F))
    (𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {I : Ideal (𝓞 E)}
    (hcop : I ⊔ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = ⊤) :
    adicBaseLattice F 𝔭
        (fracIdealLattice bV ((𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E))) =
      adicBaseLattice F 𝔭 (fracIdealLattice bV (𝔞 : FractionalIdeal (𝓞 E)⁰ E)) := by
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let J𝔭 : Ideal (𝓞 E) := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal
  refine le_antisymm ?_ ?_
  · have hle_frac : (𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E) ≤
        (𝔞 : FractionalIdeal (𝓞 E)⁰ E) :=
      (mul_le_mul_right FractionalIdeal.coeIdeal_le_one _).trans_eq (mul_one _)
    exact Submodule.span_mono (Set.image_mono fun _ hv ↦ hle_frac hv)
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ _)
    obtain ⟨r, hr_nA⟩ := exists_ringOfIntegers_norm_elem hσ a
    have hr_I : algebraMap (𝓞 F) (𝓞 E) r ∈ I := hr_nA ▸ I.mul_mem_right (σO a) ha
    have hr_notMem : r ∉ 𝔭.asIdeal := fun hr_mem ↦ by
      obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
      have hJ_le_P : J𝔭 ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr (by rw [← hP]
                                                                         exact le_rfl)
      have hnA_J : a * σO a ∈ J𝔭 := hr_nA ▸ Ideal.mem_map_of_mem _ hr_mem
      have hprod : (a + b) * σO (a + b) = 1 := by rw [hab, map_one, mul_one]
      have hsum : a * σO a + (a * σO b + b * (σO a + σO b)) = 1 := by
        rw [map_add] at hprod
        linear_combination hprod
      have h1_J : (1 : 𝓞 E) ∈ J𝔭 := hsum ▸ J𝔭.add_mem hnA_J
        (J𝔭.add_mem (J𝔭.mul_mem_left a (mapRingEquiv_mem_map_asIdeal σ 𝔭 hb))
          (J𝔭.mul_mem_right _ hb))
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hJ_le_P h1_J))
    obtain ⟨u, hu⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) r).mpr hr_notMem
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : bV.repr v default ∈ (𝔞 : FractionalIdeal (𝓞 E)⁰ E) := hv
    let nA : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) r
    let w : V := (algebraMap (𝓞 F) F r) • v
    have hw_eq : w = nA • v := by
      dsimp only [w, nA]
      rw [← IsScalarTower.algebraMap_smul E (algebraMap (𝓞 F) F r) v,
        ← IsScalarTower.algebraMap_apply (𝓞 F) F E,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, algebraMap_smul E]
    have hw_mem : w ∈ fracIdealLattice bV
        ((𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E)) := by
      change bV.repr w default ∈ (𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E)
      rw [hw_eq, ← algebraMap_smul E nA v, map_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_comm (algebraMap (𝓞 E) E nA)]
      exact FractionalIdeal.mul_mem_mul hv' (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hr_I)
    have htmul_w : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] w =
        (u : 𝔭.adicCompletionIntegers F) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) := by
      dsimp only [w]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers r, ← hu,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have hmem_span : (u : 𝔭.adicCompletionIntegers F) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) ∈
        adicBaseLattice F 𝔭
          (fracIdealLattice bV ((𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E))) :=
      htmul_w ▸ Submodule.subset_span ⟨w, hw_mem, rfl⟩
    have hinv_mem := (adicBaseLattice F 𝔭 (fracIdealLattice bV
      ((𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E)))).smul_mem
      (↑u⁻¹ : 𝔭.adicCompletionIntegers F) hmem_span
    rwa [← mul_smul, Units.inv_mul, one_smul] at hinv_mem

/-- Equal conjugation norms imply adic genus equivalence of rank-one fractional-ideal lattices. -/
theorem inSameCMHermitianGenus_of_mul_conjFracUnits_eq (hσ : σ ≠ 1)
    (H : CMHermitianSpace F E σ V) {ι : Type*} [Unique ι]
    (bV : Module.Basis ι E V)
    {𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hnorm : 𝔞₁ * conjFracUnits (cmInvolutive_of_ne_one hσ) 𝔞₁ =
      𝔞₂ * conjFracUnits (cmInvolutive_of_ne_one hσ) 𝔞₂) :
    InSameCMHermitianGenus H (fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E))
      (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E)) := fun 𝔭 ↦ by
  let hinv := cmInvolutive_of_ne_one hσ
  let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσO_inv : Function.Involutive σO := fun r ↦ RingOfIntegers.ext (hinv r)
  obtain ⟨𝔠, h𝔠⟩ := exists_coboundary_of_mul_conjFracUnits_eq_one hinv
    (quot_mul_conj_eq_one hinv hnorm)
  have h𝔞₂_eq : 𝔞₂ = 𝔠 * (conjFracUnits hinv 𝔠)⁻¹ * 𝔞₁ := by rw [← h𝔠, inv_mul_cancel_right]
  obtain ⟨y, I, hI_ne, hcop, hIy⟩ := exists_coprime_mul_eq_toPrincipalIdeal 𝔭 𝔠
  let I_unit : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    Units.mk0 (I : FractionalIdeal (𝓞 E)⁰ E) (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne)
  have h𝔠I : 𝔠 * I_unit = toPrincipalIdeal (𝓞 E) E y := Units.ext hIy
  let I' : Ideal (𝓞 E) := I.comap σO.toRingHom
  have hcop' : I' ⊔ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = ⊤ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ _)
    have hσa : σO a ∈ I' := by
      change σO (σO a) ∈ I
      rwa [hσO_inv]
    refine (Ideal.eq_top_iff_one _).mpr ?_
    have hsum : σO a + σO b = 1 := by rw [← map_add, hab, map_one]
    exact hsum ▸ Submodule.add_mem_sup hσa (mapRingEquiv_mem_map_asIdeal σ 𝔭 hb)
  let 𝔪 : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    toPrincipalIdeal (𝓞 E) E y * (conjFracUnits hinv (toPrincipalIdeal (𝓞 E) E y))⁻¹ * 𝔞₁
  have hprod_eq : (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E) =
      (𝔪 : FractionalIdeal (𝓞 E)⁰ E) * (I' : FractionalIdeal (𝓞 E)⁰ E) := by
    have hu : 𝔞₂ * I_unit = 𝔪 * conjFracUnits hinv I_unit := by
      have h𝔠_eq : 𝔠 = toPrincipalIdeal (𝓞 E) E y * I_unit⁻¹ := by rw [← h𝔠I, mul_inv_cancel_right]
      rw [h𝔞₂_eq, h𝔠_eq, map_mul, map_inv]
      dsimp only [𝔪]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]
                                         abel)
    have hval := congrArg Units.val hu
    rw [Units.val_mul, Units.val_mul, show (I_unit : FractionalIdeal (𝓞 E)⁰ E) = I from rfl,
      show (conjFracUnits hinv I_unit : FractionalIdeal (𝓞 E)⁰ E) =
        conjFracIdeal hinv (I : FractionalIdeal (𝓞 E)⁰ E) from rfl,
      conjFracIdeal_coeIdeal hinv I] at hval
    exact hval
  have hadic : adicBaseLattice F 𝔭 (fracIdealLattice bV (𝔪 : FractionalIdeal (𝓞 E)⁰ E)) =
      adicBaseLattice F 𝔭 (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E)) := by
    rw [← adicBaseLattice_latOfFracIdeal_mul_coeIdeal_eq hσ bV 𝔭 𝔪 hcop', ← hprod_eq,
      adicBaseLattice_latOfFracIdeal_mul_coeIdeal_eq hσ bV 𝔭 𝔞₂ hcop]
  obtain ⟨f𝔭, hcomm, hquad, hlat⟩ := ((isCMLatticeIsometric_latOfFracIdeal_iff hσ H bV 𝔞₁ 𝔪).mpr
    ⟨y, rfl⟩).inSameCMHermitianGenus 𝔭
  rw [hadic] at hlat
  exact ⟨f𝔭, hcomm, hquad, hlat⟩

private theorem valuation_norm_le_of_inSameCMHermitianGenus (hσ : σ ≠ 1)
    (H : CMHermitianSpace F E σ V) {ι : Type*} [Unique ι]
    (bV : Module.Basis ι E V)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ} {x₁ x₂ : Eˣ}
    {I₁ I₂ : Ideal (𝓞 E)}
    (hcop₁ : I₁ ⊔ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = ⊤)
    (hI₁ : (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E) * (I₁ : FractionalIdeal (𝓞 E)⁰ E) =
      (toPrincipalIdeal (𝓞 E) E x₁ : FractionalIdeal (𝓞 E)⁰ E))
    (hcop₂ : I₂ ⊔ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = ⊤)
    (hI₂ : (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E) * (I₂ : FractionalIdeal (𝓞 E)⁰ E) =
      (toPrincipalIdeal (𝓞 E) E x₂ : FractionalIdeal (𝓞 E)⁰ E))
    (hgen : InSameCMHermitianGenus H (fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E))
      (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E))) :
    𝔭.valuation F (Algebra.norm F (x₁ : E)) ≤ 𝔭.valuation F (Algebra.norm F (x₂ : E)) := by
  let R := 𝔭.adicCompletionIntegers F
  let K := 𝔭.adicCompletion F
  let L₀ := fracIdealLattice bV (1 : FractionalIdeal (𝓞 E)⁰ E)
  let Λ : Submodule R (K ⊗[F] V) := adicBaseLattice F 𝔭 L₀
  let e₀ : V := bV default
  have hform_ne : H.form e₀ e₀ ≠ 0 := fun h0 ↦ (bV.ne_zero default) <| H.nondegenerate e₀ fun y ↦ by
    rw [← basis0_smul_repr bV y, H.form_smul_right, h0, mul_zero]
  let q₀ : F := H.quadFForm e₀
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hform_ne <| by
    rw [← H.algebraMap_quadFForm hσ e₀, show H.quadFForm e₀ = q₀ from rfl, h0, map_zero]
  have hquad_repr : ∀ v : V, H.quadFForm v = Algebra.norm F (bV.repr v default) * q₀ := fun v ↦
    (algebraMap F E).injective <| by
      rw [H.algebraMap_quadFForm hσ v, map_mul,
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ, H.algebraMap_quadFForm hσ e₀]
      conv_lhs => rw [← basis0_smul_repr bV v]
      rw [H.form_smul_left, H.form_smul_right, mul_assoc]
  let Q₀ : QuadraticForm F V := q₀⁻¹ • H.quadFForm
  have hQ₀_apply : ∀ v : V, Q₀ v = Algebra.norm F (bV.repr v default) := fun v ↦ by
    change q₀⁻¹ * H.quadFForm v = _
    rw [hquad_repr v, mul_comm, mul_inv_cancel_right₀ hq₀_ne]
  have hQ₀_L₀ : ∀ w ∈ L₀, algebraMap F K (Q₀ w) ∈ R := fun w hw ↦ by
    obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp hw
    obtain ⟨r, hr⟩ := exists_ringOfIntegers_norm_elem hσ s
    have hnorm_s : Q₀ w = algebraMap (𝓞 F) F r := by
      rw [hQ₀_apply, ← hs]
      apply (algebraMap F E).injective
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ,
        ← IsScalarTower.algebraMap_apply (𝓞 F) F E,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, hr, map_mul]
      rfl
    rw [hnorm_s, 𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers r]
    exact (algebraMap (𝓞 F) R r).2
  have hpol_Λ : ∀ y₁ ∈ Λ, ∀ y₂ ∈ Λ, QuadraticMap.polar (Q₀.baseChange K) y₁ y₂ ∈ R := by
    intro y₁ hy₁
    induction hy₁ using Submodule.span_induction with
    | mem _ h₁ =>
      obtain ⟨w₁, hw₁, rfl⟩ := h₁
      intro y₂ hy₂
      induction hy₂ using Submodule.span_induction with
      | mem _ h₂ =>
        obtain ⟨w₂, hw₂, rfl⟩ := h₂
        have hpol_tmul : QuadraticMap.polar (Q₀.baseChange K) ((1 : K) ⊗ₜ[F] w₁)
            ((1 : K) ⊗ₜ[F] w₂) = algebraMap F K (Q₀ (w₁ + w₂) - Q₀ w₁ - Q₀ w₂) := by
          rw [QuadraticMap.polar, ← TensorProduct.tmul_add, QuadraticForm.baseChange_tmul,
            QuadraticForm.baseChange_tmul, QuadraticForm.baseChange_tmul]
          simp [Algebra.smul_def]
        rw [hpol_tmul, map_sub, map_sub]
        exact sub_mem (sub_mem (hQ₀_L₀ _ (L₀.add_mem hw₁ hw₂)) (hQ₀_L₀ _ hw₁)) (hQ₀_L₀ _ hw₂)
      | zero =>
        rw [QuadraticMap.polar_zero_right]
        exact zero_mem R
      | add _ _ _ _ ih₁ ih₂ =>
        rw [QuadraticMap.polar_add_right]
        exact add_mem ih₁ ih₂
      | smul r u _ ih =>
        rw [← algebraMap_smul K r u, QuadraticMap.polar_smul_right, smul_eq_mul]
        exact mul_mem r.2 ih
    | zero =>
      intro _ _
      rw [QuadraticMap.polar_zero_left]
      exact zero_mem R
    | add _ _ _ _ ih₁ ih₂ =>
      intro y₂ hy₂
      rw [QuadraticMap.polar_add_left]
      exact add_mem (ih₁ y₂ hy₂) (ih₂ y₂ hy₂)
    | smul r u _ ih =>
      intro y₂ hy₂
      rw [← algebraMap_smul K r u, QuadraticMap.polar_smul_left, smul_eq_mul]
      exact mul_mem r.2 (ih y₂ hy₂)
  have hQ₀_Λ : ∀ z ∈ Λ, Q₀.baseChange K z ∈ R := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      rw [QuadraticForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
      exact hQ₀_L₀ w hw
    | zero =>
      rw [QuadraticMap.map_zero]
      exact zero_mem R
    | add u v hu hv ihu ihv =>
      rw [show Q₀.baseChange K (u + v) = Q₀.baseChange K u + Q₀.baseChange K v +
        QuadraticMap.polar (Q₀.baseChange K) u v by rw [QuadraticMap.polar]
                                                    ring]
      exact add_mem (add_mem ihu ihv) (hpol_Λ u hu v hv)
    | smul r u _ ih =>
      rw [← algebraMap_smul K r u, QuadraticMap.map_smul, smul_eq_mul]
      exact mul_mem (mul_mem r.2 r.2) ih
  let μ : Eˣ → (K ⊗[F] V) ≃ₗ[K] (K ⊗[F] V) := fun x ↦
    ((smulLinearEquiv E V x).restrictScalars F).baseChange F K V V
  have hQ₀_μ : ∀ (x : Eˣ) (z : K ⊗[F] V),
      Q₀.baseChange K (μ x z) = algebraMap F K (Algebra.norm F (x : E)) * Q₀.baseChange K z :=
    fun x ↦ by
      have hext : (Q₀.baseChange K).comp (μ x).toLinearMap =
          (algebraMap F K (Algebra.norm F (x : E))) • Q₀.baseChange K :=
        _root_.baseChange_ext fun v ↦ by
          change Q₀.baseChange K ((1 : K) ⊗ₜ[F] ((x : E) • v)) =
            algebraMap F K (Algebra.norm F (x : E)) * Q₀.baseChange K ((1 : K) ⊗ₜ[F] v)
          rw [QuadraticForm.baseChange_tmul, QuadraticForm.baseChange_tmul, mul_one,
            Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, hQ₀_apply, hQ₀_apply,
            map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul]
      exact fun z ↦ QuadraticMap.congr_fun hext z
  have hmap_adic : ∀ (g : V ≃ₗ[E] V) (M₁ M₂ : Submodule (𝓞 E) V),
      (∀ v : V, v ∈ M₁ → g v ∈ M₂) → ∀ z ∈ adicBaseLattice F 𝔭 M₁,
        ((g.restrictScalars F).baseChange F K V V) z ∈ adicBaseLattice F 𝔭 M₂ :=
    fun g M₁ M₂ hg z hz ↦
      (Submodule.span_le.mpr
        (fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ Submodule.subset_span ⟨g v, hg v hv, rfl⟩) :
        adicBaseLattice F 𝔭 M₁ ≤ (adicBaseLattice F 𝔭 M₂).comap
          ((((g.restrictScalars F).baseChange F K V V).restrictScalars R).toLinearMap)) hz
  obtain ⟨f𝔭, -, hquad, hlat_f⟩ := hgen 𝔭
  have hQ₀_f : ∀ z : K ⊗[F] V, Q₀.baseChange K (f𝔭 z) = Q₀.baseChange K z := by
    have hsmul : Q₀.baseChange K = (algebraMap F K q₀⁻¹) • H.quadFForm.baseChange K :=
      _root_.baseChange_ext fun v ↦ by
        change Q₀.baseChange K ((1 : K) ⊗ₜ[F] v) =
          algebraMap F K q₀⁻¹ * H.quadFForm.baseChange K ((1 : K) ⊗ₜ[F] v)
        rw [QuadraticForm.baseChange_tmul, QuadraticForm.baseChange_tmul, mul_one,
          Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
        change algebraMap F K (q₀⁻¹ * H.quadFForm v) = _
        rw [map_mul]
    intro z
    rw [hsmul]
    exact congrArg (algebraMap F K q₀⁻¹ * ·) (hquad z)
  have he₀_Λ : (1 : K) ⊗ₜ[F] e₀ ∈ Λ := Submodule.subset_span ⟨e₀, by
    change bV.repr e₀ default ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)
    rw [bV.repr_self, Finsupp.single_eq_same]
    exact ⟨1, Submodule.mem_top, map_one (algebraMap (𝓞 E) E)⟩, rfl⟩
  have hlat_x₁ :=
    (smul_mem_latOfFracIdeal_iff bV x₁ 1 (toPrincipalIdeal (𝓞 E) E x₁)).mpr (mul_one _).symm
  have hlat_x₂ :=
    (smul_mem_latOfFracIdeal_iff bV x₂ 1 (toPrincipalIdeal (𝓞 E) E x₂)).mpr (mul_one _).symm
  have hadic₁ : adicBaseLattice F 𝔭 (fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E)) =
      adicBaseLattice F 𝔭
        (fracIdealLattice bV (toPrincipalIdeal (𝓞 E) E x₁ : FractionalIdeal (𝓞 E)⁰ E)) := by
    rw [← adicBaseLattice_latOfFracIdeal_mul_coeIdeal_eq hσ bV 𝔭 𝔞₁ hcop₁, hI₁]
  have hadic₂ : adicBaseLattice F 𝔭 (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E)) =
      adicBaseLattice F 𝔭
        (fracIdealLattice bV (toPrincipalIdeal (𝓞 E) E x₂ : FractionalIdeal (𝓞 E)⁰ E)) := by
    rw [← adicBaseLattice_latOfFracIdeal_mul_coeIdeal_eq hσ bV 𝔭 𝔞₂ hcop₂, hI₂]
  let z₁ : K ⊗[F] V := f𝔭 (μ x₁ ((1 : K) ⊗ₜ[F] e₀))
  have hz₁_mem : z₁ ∈ adicBaseLattice F 𝔭
      (fracIdealLattice bV (toPrincipalIdeal (𝓞 E) E x₂ : FractionalIdeal (𝓞 E)⁰ E)) := by
    rw [← hadic₂, hlat_f, hadic₁]
    exact hmap_adic (smulLinearEquiv E V x₁) L₀ _ (fun v hv ↦ (hlat_x₁ v).mpr hv) _ he₀_Λ
  let z₀ : K ⊗[F] V := (μ x₂).symm z₁
  have hz₀_Λ : z₀ ∈ Λ := hmap_adic (smulLinearEquiv E V x₂).symm _ L₀ (fun v hv ↦ by
    have h1 := (hlat_x₂ ((smulLinearEquiv E V x₂).symm v)).mp
    change (smulLinearEquiv E V x₂) ((smulLinearEquiv E V x₂).symm v) ∈ _ → _ at h1
    rw [(smulLinearEquiv E V x₂).apply_symm_apply] at h1
    exact h1 hv) z₁ hz₁_mem
  have hQ₀_e₀ : Q₀.baseChange K ((1 : K) ⊗ₜ[F] e₀) = 1 := by
    rw [QuadraticForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one, hQ₀_apply,
      bV.repr_self, Finsupp.single_eq_same, map_one, map_one]
  have heq_Q₀ : algebraMap F K (Algebra.norm F (x₁ : E)) =
      algebraMap F K (Algebra.norm F (x₂ : E)) * Q₀.baseChange K z₀ := by
    have h1 : Q₀.baseChange K z₁ = algebraMap F K (Algebra.norm F (x₁ : E)) := by
      dsimp only [z₁]
      rw [hQ₀_f, hQ₀_μ, hQ₀_e₀, mul_one]
    have h2 : Q₀.baseChange K z₁ =
        algebraMap F K (Algebra.norm F (x₂ : E)) * Q₀.baseChange K z₀ := by
      conv_lhs => rw [show z₁ = μ x₂ z₀ from ((μ x₂).apply_symm_apply z₁).symm]
      exact hQ₀_μ x₂ z₀
    exact h1.symm.trans h2
  have hv_val : ∀ a : F, Valued.v (algebraMap F K a) = 𝔭.valuation F a := fun a ↦
    𝔭.valuedAdicCompletion_eq_valuation' a
  rw [← hv_val, ← hv_val, heq_Q₀, map_mul]
  exact mul_le_of_le_one_right' (hQ₀_Λ z₀ hz₀_Λ)

/-- Adic genus equivalence of rank-one fractional-ideal lattices forces equal conjugation norms. -/
theorem mul_conjFracUnits_eq_of_inSameCMHermitianGenus (hσ : σ ≠ 1)
    (H : CMHermitianSpace F E σ V) {ι : Type*} [Unique ι]
    (bV : Module.Basis ι E V)
    {𝔞₁ 𝔞₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hgen : InSameCMHermitianGenus H (fracIdealLattice bV (𝔞₁ : FractionalIdeal (𝓞 E)⁰ E))
      (fracIdealLattice bV (𝔞₂ : FractionalIdeal (𝓞 E)⁰ E))) :
    𝔞₁ * conjFracUnits (cmInvolutive_of_ne_one hσ) 𝔞₁ =
      𝔞₂ * conjFracUnits (cmInvolutive_of_ne_one hσ) 𝔞₂ := by
  let hinv := cmInvolutive_of_ne_one hσ
  refine FractionalIdeal.units_ext_count fun P ↦ ?_
  let 𝔭 : HeightOneSpectrum (𝓞 F) := P.under (𝓞 F)
  let J𝔭 : Ideal (𝓞 E) := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal
  obtain ⟨x₁, I₁, hI₁_ne, hcop₁, hI₁_eq⟩ := exists_coprime_mul_eq_toPrincipalIdeal 𝔭 𝔞₁
  obtain ⟨x₂, I₂, hI₂_ne, hcop₂, hI₂_eq⟩ := exists_coprime_mul_eq_toPrincipalIdeal 𝔭 𝔞₂
  have hcnt_zero : ∀ (I : Ideal (𝓞 E)), I ≠ ⊥ → I ⊔ J𝔭 = ⊤ →
      ∀ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) = 𝔭 →
        FractionalIdeal.count E Q (I : FractionalIdeal (𝓞 E)⁰ E) = 0 :=
    fun I hI_ne hcop Q hQ_under ↦ by
      have hnot_le : ¬ (I ≤ Q.asIdeal) := fun hIQ ↦ Q.isPrime.ne_top <| top_le_iff.mp <|
        hcop ▸ sup_le hIQ (Ideal.map_le_iff_le_comap.mpr (by rw [← hQ_under]
                                                             exact le_rfl))
      have hnot_1 : ¬ (1 ≤ (Associates.mk Q.asIdeal).count (Associates.mk I).factors) := by
        rw [Q.le_count_associates_iff_le_pow hI_ne 1, pow_one]
        exact hnot_le
      have hc0 : (Associates.mk Q.asIdeal).count (Associates.mk I).factors = 0 := by omega
      rw [FractionalIdeal.count_coeIdeal E Q hI_ne, hc0, Nat.cast_zero]
  have hcnt_norm : ∀ (𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (x : Eˣ) (I : Ideal (𝓞 E)),
      I ≠ ⊥ → I ⊔ J𝔭 = ⊤ →
      (𝔞 : FractionalIdeal (𝓞 E)⁰ E) * (I : FractionalIdeal (𝓞 E)⁰ E) =
        (toPrincipalIdeal (𝓞 E) E x : FractionalIdeal (𝓞 E)⁰ E) →
      FractionalIdeal.count E P ((𝔞 * conjFracUnits hinv 𝔞 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
          FractionalIdeal (𝓞 E)⁰ E) =
        (𝔭.asIdeal.ramificationIdx' P.asIdeal : ℤ) *
          (-WithZero.log (𝔭.valuation F (Algebra.norm F (x : E)))) :=
    fun 𝔞 x I hI_ne hcop hIx ↦ by
      have hcP : FractionalIdeal.count E P (𝔞 : FractionalIdeal (𝓞 E)⁰ E) =
          FractionalIdeal.count E P (toPrincipalIdeal (𝓞 E) E x : FractionalIdeal (𝓞 E)⁰ E) := by
        rw [← hIx, FractionalIdeal.count_mul E P 𝔞.ne_zero
          (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne), hcnt_zero I hI_ne hcop P rfl, add_zero]
      have hcConjP : FractionalIdeal.count E (conjPrime hinv P) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) =
          FractionalIdeal.count E (conjPrime hinv P)
            (toPrincipalIdeal (𝓞 E) E x : FractionalIdeal (𝓞 E)⁰ E) := by
        rw [← hIx, FractionalIdeal.count_mul E (conjPrime hinv P) 𝔞.ne_zero
          (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne),
          hcnt_zero I hI_ne hcop (conjPrime hinv P) (conjPrime_under hinv P), add_zero]
      let nx : Fˣ := Units.mk0 (Algebra.norm F (x : E)) (norm_ne_zero_of_ne_zero_cm hσ x.ne_zero)
      have hprin_norm : toPrincipalIdeal (𝓞 E) E x *
          conjFracUnits hinv (toPrincipalIdeal (𝓞 E) E x) =
          extUnitsHom F E (toPrincipalIdeal (𝓞 F) F nx) := by
        rw [conjFracUnits_toPrincipalIdeal, ← map_mul, extUnitsHom_toPrincipalIdeal]
        congr 1
        apply Units.ext
        exact (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ (x : E)).symm
      rw [Units.val_mul, FractionalIdeal.count_mul E P 𝔞.ne_zero (conjFracUnits hinv 𝔞).ne_zero,
        count_conjFracUnits, hcP, hcConjP, ← count_conjFracUnits,
        ← FractionalIdeal.count_mul E P (toPrincipalIdeal (𝓞 E) E x).ne_zero
          (conjFracUnits hinv (toPrincipalIdeal (𝓞 E) E x)).ne_zero,
        ← Units.val_mul, hprin_norm]
      change FractionalIdeal.count E P (FractionalIdeal.extendedHom E (𝓞 E)
        (toPrincipalIdeal (𝓞 F) F nx : FractionalIdeal (𝓞 F)⁰ F)) = _
      rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended,
        FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, Units.val_mk0]
  have hv_le₁ :=
    valuation_norm_le_of_inSameCMHermitianGenus hσ H bV 𝔭 hcop₁ hI₁_eq hcop₂ hI₂_eq hgen
  have hv_le₂ :=
    valuation_norm_le_of_inSameCMHermitianGenus hσ H bV 𝔭 hcop₂ hI₂_eq hcop₁ hI₁_eq hgen.symm
  rw [hcnt_norm 𝔞₁ x₁ I₁ hI₁_ne hcop₁ hI₁_eq, hcnt_norm 𝔞₂ x₂ I₂ hI₂_ne hcop₂ hI₂_eq,
    le_antisymm hv_le₁ hv_le₂]

end WithBaseModule

end RankOneGenus

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneGenus
