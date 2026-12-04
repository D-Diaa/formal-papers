/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.FRationalNormal
public import TauCeti.RingTheory.CohenMacaulay.Basic

import PaperLib.RepresentationTheory.ModPGeometricSatake.ColonCaptureHomology
import PaperLib.RingTheory.AdicCompletion.Dimension
import PaperLib.RingTheory.Depth.ExtLocalization
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# F-Rational Quotients of Cohen–Macaulay Rings Are Cohen–Macaulay

This module proves Part 2 of the Hochster–Huneke–Vélez theorem: every F-rational local ring `R`
of characteristic `p` that is a homomorphic image of a Cohen–Macaulay ring `A` is Cohen–Macaulay
(`RingTheory.IsFRationalLocal.isCohenMacaulay_of_surjective_isCohenMacaulay`).

## Proof outline
1. **Dimension `≤ 2`**: Every F-rational local ring is a normal Noetherian local domain
   (`FRationalNormal`), hence Cohen–Macaulay in dimension `≤ 2`
   (`Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two`).
2. **Completion of a Cohen–Macaulay presentation**: Localizing `A` at `M = π⁻¹(𝔪_R)` and completing
   yields a surjection `π̂ : Â →+* R̂` from a complete Cohen–Macaulay local ring `Â` with
   `ker π̂ = (ker π_M) Â`. For every generic prime `Q ∈ Spec R̂` with `Q ∩ R = (0)`, the local ring
   `R̂_Q` is Cohen–Macaulay and `ht Q + dim (R̂ / Q) = dim R`.
3. **Cohen structure & Ext annihilator**: Presenting `R̂` as a quotient of a regular local power
   series ring `T = k⟦X₁, …, X_m⟧`, Auslander–Buchsbaum and `Ext` localization produce a nonzero
   `c ∈ R` lifting to `s ∈ T` that annihilates `Ext^j_T(R̂, T)` for all `j > m - d`.
4. **Uniform colon capturing & regularity**: Combining `ColonCaptureHomology` with faithful
   flatness of `R → R̂` gives `a₀ := c ^ (2 ^ d) ≠ 0` such that `y_d * z ∈ (y₁, …, y_{d-1})` implies
   `a₀ * z ∈ (y₁, …, y_{d-1})` for every system of parameters `y_d :: ys` of `R`. Applying this to
   perturbed Frobenius powers and Krull's intersection theorem shows every subsystem of parameters
   captures colons in tight closure, hence every system of parameters is `R`-regular.
-/

universe u

namespace RingTheory

open CategoryTheory Abelian IsLocalRing

/-! ### 1. Completion of a Cohen–Macaulay local presentation -/

section CompletionPresentation

private lemma adicCompletion_surjective_and_ker {A R : Type u} [CommRing A] [CommRing R]
    [IsLocalRing A] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing R]
    [Algebra A R] (hsurj : Function.Surjective (algebraMap A R)) :
    ∃ πA : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal R) R,
      Function.Surjective πA ∧
        RingHom.ker πA =
          (RingHom.ker (algebraMap A R)).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ∧
        ∀ a : A, πA (algebraMap A (AdicCompletion (maximalIdeal A) A) a) =
          algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap A R a) := by
  have hle : maximalIdeal A ≤ (maximalIdeal R).comap (Algebra.ofId A R) := by
    intro a ha
    have hmap := IsLocalRing.map_maximalIdeal_of_surjective (algebraMap A R) hsurj
    rw [← hmap]
    exact Ideal.mem_map_of_mem (algebraMap A R) ha
  let πAlg := AdicCompletion.mapₐ (Algebra.ofId A R) hle
  let πA : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal R) R :=
    πAlg.toRingHom
  have hcomm : ∀ a : A, πA (algebraMap A (AdicCompletion (maximalIdeal A) A) a) =
      algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap A R a) := fun a ↦ by
    change πAlg (AdicCompletion.of (maximalIdeal A) A a) =
      AdicCompletion.of (maximalIdeal R) R (algebraMap A R a)
    exact AdicCompletion.mapₐ_of (Algebra.ofId A R) hle a
  have hmap_max : (maximalIdeal (AdicCompletion (maximalIdeal A) A)).map πA =
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map,
      AdicCompletion.maximalIdeal_eq_map]
    have hcomp : πA.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
        (algebraMap R (AdicCompletion (maximalIdeal R) R)).comp (algebraMap A R) :=
      RingHom.ext hcomm
    rw [hcomp, ← Ideal.map_map,
      IsLocalRing.map_maximalIdeal_of_surjective (algebraMap A R) hsurj]
  have hπA_surj : Function.Surjective πA := by
    have : IsHausdorff ((maximalIdeal (AdicCompletion (maximalIdeal A) A)).map πA)
        (AdicCompletion (maximalIdeal R) R) := by
      rw [hmap_max]
      exact inferInstance
    refine surjective_of_mk_map_comp_surjective
      (I := maximalIdeal (AdicCompletion (maximalIdeal A) A)) πA ?_
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (maximalIdeal R).fg_of_isNoetherianRing 1 z
    obtain ⟨a, rfl⟩ := hsurj r
    refine ⟨algebraMap A (AdicCompletion (maximalIdeal A) A) a, ?_⟩
    change Ideal.Quotient.mk _ (πA (algebraMap A _ a)) = Ideal.Quotient.mk _ z
    rw [hcomm a, Ideal.Quotient.eq, hmap_max, AdicCompletion.maximalIdeal_eq_map]
    rw [pow_one] at hr
    simpa [neg_sub] using neg_mem hr
  have hπA_ker : RingHom.ker πA =
      (RingHom.ker (algebraMap A R)).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by
    set I := (RingHom.ker (algebraMap A R)).map
      (algebraMap A (AdicCompletion (maximalIdeal A) A))
    refine le_antisymm ?_ ?_
    · intro z hz
      have hmem_sup : ∀ n : ℕ,
          z ∈ I ⊔ (maximalIdeal (AdicCompletion (maximalIdeal A) A)) ^ n := by
        intro n
        obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
          (maximalIdeal A).fg_of_isNoetherianRing n z
        have heval : AdicCompletion.evalₐ (maximalIdeal R) n (πA z) = 0 := by
          rw [RingHom.mem_ker.mp hz, map_zero]
        have ha_eval : AdicCompletion.evalₐ (maximalIdeal A) n z =
            Ideal.Quotient.mk (maximalIdeal A ^ n) a := by
          have hsub : AdicCompletion.evalₐ (maximalIdeal A) n
              (z - algebraMap A _ a) = 0 := by
            rw [← RingHom.mem_ker,
              AdicCompletion.ker_evalₐ_eq_map_pow (maximalIdeal A).fg_of_isNoetherianRing n]
            exact ha
          rw [map_sub, sub_eq_zero] at hsub
          simpa using hsub
        have hπa_mem : algebraMap A R a ∈ maximalIdeal R ^ n := by
          have h0 : Ideal.Quotient.mk (maximalIdeal R ^ n) (algebraMap A R a) = 0 := by
            have := AdicCompletion.evalₐ_mapₐ (Algebra.ofId A R) hle n z
            change AdicCompletion.evalₐ (maximalIdeal R) n (πA z) = _ at this
            rw [heval, ha_eval] at this
            simpa using this.symm
          exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
        have hpow_map : (maximalIdeal A ^ n).map (algebraMap A R) = maximalIdeal R ^ n := by
          rw [Ideal.map_pow,
            IsLocalRing.map_maximalIdeal_of_surjective (algebraMap A R) hsurj]
        rw [← hpow_map] at hπa_mem
        obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hπa_mem
        have hab_ker : a - b ∈ RingHom.ker (algebraMap A R) := by
          rw [RingHom.mem_ker, map_sub, hba, sub_self]
        have hpowA : (maximalIdeal A ^ n).map
            (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
            maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ n := by
          rw [Ideal.map_pow, AdicCompletion.maximalIdeal_eq_map]
        have hz_eq : z = algebraMap A _ (a - b) +
            ((z - algebraMap A _ a) + algebraMap A _ b) := by
          rw [map_sub]; ring
        rw [hz_eq]
        refine Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hab_ker) ?_
        rw [← hpowA]
        exact add_mem ha (Ideal.mem_map_of_mem _ hb)
      have hI_lt : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : AdicCompletion (maximalIdeal A) A) ∈ RingHom.ker πA := by
          have hI_le : I ≤ RingHom.ker πA := by
            rw [Ideal.map_le_iff_le_comap]
            intro a ha
            rw [Ideal.mem_comap, RingHom.mem_ker, hcomm a, RingHom.mem_ker.mp ha, map_zero]
          exact hI_le (htop ▸ Submodule.mem_top)
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      have : Nontrivial (AdicCompletion (maximalIdeal A) A ⧸ I) :=
        Ideal.Quotient.nontrivial_iff.mpr hI_lt
      have : IsLocalRing (AdicCompletion (maximalIdeal A) A ⧸ I) :=
        .of_surjective' _ Ideal.Quotient.mk_surjective
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
        ← Ideal.iInf_pow_eq_bot_of_isLocalRing
          (maximalIdeal (AdicCompletion (maximalIdeal A) A ⧸ I))
          (maximalIdeal.isMaximal _).ne_top, Ideal.mem_iInf]
      intro n
      obtain ⟨i, hi, m, hm, rfl⟩ := Submodule.mem_sup.mp (hmem_sup n)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add]
      have hmap_q : (maximalIdeal (AdicCompletion (maximalIdeal A) A)).map
          (Ideal.Quotient.mk I) = maximalIdeal (AdicCompletion (maximalIdeal A) A ⧸ I) :=
        IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      rw [← hmap_q, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hcomm a, RingHom.mem_ker.mp ha, map_zero]
  exact ⟨πA, hπA_surj, hπA_ker, hcomm⟩

private lemma exists_generic_isCohenMacaulay_and_height_add_dim
    {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [TauCeti.Ring.IsCohenMacaulay A] (π : A →+* R) (hπ : Function.Surjective π)
    (Q : Ideal (AdicCompletion (maximalIdeal R) R)) [Q.IsPrime]
    (hQ0 : Q.comap (algebraMap R (AdicCompletion (maximalIdeal R) R)) = ⊥) :
    Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) ∧
      (Q.height : WithBot ℕ∞) +
        ringKrullDim (AdicCompletion (maximalIdeal R) R ⧸ Q) = ringKrullDim R := by
  -- Localize `A` at `M := (maximalIdeal R).comap π`.
  let M : Ideal A := (maximalIdeal R).comap π
  have hM_max : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let e : A ⧸ M ≃+* R ⧸ maximalIdeal R :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift M ((Ideal.Quotient.mk (maximalIdeal R)).comp π)
          fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          have ha : π a ∈ maximalIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha,
         fun y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨a, rfl⟩ := hπ r
          exact ⟨Ideal.Quotient.mk M a, rfl⟩⟩
    exact e.toMulEquiv.isField (Ideal.Quotient.field (maximalIdeal R)).toIsField
  have hM_prime : M.IsPrime := hM_max.isPrime
  let AM := Localization.AtPrime M
  have hCM_AM : Module.IsCohenMacaulay AM AM :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization M
  -- Factor `π` through `πM : AM →+* R`.
  have hunit : ∀ s : M.primeCompl, IsUnit (π s) := fun ⟨a, ha⟩ ↦
    IsLocalRing.notMem_maximalIdeal.mp ha
  let πM : AM →+* R := IsLocalization.lift hunit
  have hπM_surj : Function.Surjective πM := fun r ↦ by
    obtain ⟨a, rfl⟩ := hπ r
    exact ⟨algebraMap A AM a, IsLocalization.lift_eq hunit a⟩
  let P : Ideal AM := RingHom.ker πM
  have hP_prime : P.IsPrime := RingHom.ker_isPrime πM
  let eAMR : AM ⧸ P ≃+* R := RingHom.quotientKerEquivOfSurjective hπM_surj
  -- Complete `πM : AM →+* R` to `πA : Â →+* R̂`.
  let Ahat := AdicCompletion (maximalIdeal AM) AM
  let Rhat := AdicCompletion (maximalIdeal R) R
  obtain ⟨πA, hπA_surj, hπA_ker, hπA_comm⟩ :=
    @adicCompletion_surjective_and_ker AM R _ _ _ _ _ _ πM.toAlgebra hπM_surj
  change RingHom.ker πA = P.map (algebraMap AM Ahat) at hπA_ker
  change ∀ a : AM, πA (algebraMap AM Ahat a) = algebraMap R Rhat (πM a) at hπA_comm
  -- Pull back `Q` along `πA` to a prime `Qt` of `Â`.
  let Qt : Ideal Ahat := Q.comap πA
  have hQt_prime : Qt.IsPrime := Ideal.IsPrime.comap πA
  have hQt_lo : Qt.LiesOver P := by
    refine ⟨le_antisymm ?_ ?_⟩
    · intro a ha
      change πA (algebraMap AM Ahat a) ∈ Q
      rw [hπA_comm a, RingHom.mem_ker.mp ha, map_zero]
      exact Q.zero_mem
    · intro a ha
      have h1 : algebraMap R Rhat (πM a) ∈ Q := by
        rw [← hπA_comm a]; exact ha
      have h2 : πM a ∈ Q.comap (algebraMap R Rhat) := h1
      rw [hQ0, Ideal.mem_bot] at h2
      exact h2
  have hCM_Ahat : Module.IsCohenMacaulay Ahat Ahat :=
    (AdicCompletion.isCohenMacaulay_self_maximalIdeal_iff (R := AM)).mpr hCM_AM
  -- Part A: `R̂_Q` is Cohen–Macaulay as the closed fiber of the flat local hom `AM_P → Â_{Qt}`.
  have hCM_RQ : Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) := by
    have hCM_Ahat_Qt :
        Module.IsCohenMacaulay (Localization.AtPrime Qt) (Localization.AtPrime Qt) :=
      hCM_Ahat.localization_atPrime Qt
    let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Qt) :=
      Localization.AtPrime.algebraOfLiesOver P Qt
    have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt)) :=
      Localization.isLocalHom_localRingHom P Qt (algebraMap AM Ahat) hQt_lo.over
    have hflat_loc : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Qt) := inferInstance
    have hCM_fiber : Module.IsCohenMacaulay (Localization.AtPrime Qt)
        (Localization.AtPrime Qt ⧸
          (maximalIdeal (Localization.AtPrime P)).map
            (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt))) :=
      ((Module.isCohenMacaulay_self_iff_of_flat (R := Localization.AtPrime P)
        (S := Localization.AtPrime Qt)).mp hCM_Ahat_Qt).2
    -- Identify the closed fiber of `AM_P → Â_{Qt}` with `R̂_Q`.
    have hfiber_ideal :
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt)) =
        (RingHom.ker πA).map (algebraMap Ahat (Localization.AtPrime Qt)) := by
      have hPmax : maximalIdeal (Localization.AtPrime P) =
          P.map (algebraMap AM (Localization.AtPrime P)) :=
        (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm
      rw [hPmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq AM (Localization.AtPrime P) (Localization.AtPrime Qt),
        IsScalarTower.algebraMap_eq AM Ahat (Localization.AtPrime Qt), ← Ideal.map_map,
        ← hπA_ker]
    have hloc_map : ∀ s : Qt.primeCompl,
        IsUnit (((algebraMap Rhat (Localization.AtPrime Q)).comp πA) s) :=
      fun ⟨a, ha⟩ ↦ IsLocalization.map_units (Localization.AtPrime Q) (⟨πA a, ha⟩ : Q.primeCompl)
    let φloc : Localization.AtPrime Qt →+* Localization.AtPrime Q :=
      IsLocalization.lift hloc_map
    have hφloc_surj : Function.Surjective φloc := fun y ↦ by
      obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
      obtain ⟨a, rfl⟩ := hπA_surj r
      obtain ⟨b, rfl⟩ := hπA_surj s
      refine ⟨IsLocalization.mk' (Localization.AtPrime Qt) a (⟨b, hs⟩ : Qt.primeCompl), ?_⟩
      exact (IsLocalization.lift_mk'_spec hloc_map a
        (IsLocalization.mk' (Localization.AtPrime Q) (πA a) (⟨πA b, hs⟩ : Q.primeCompl))
        (⟨b, hs⟩ : Qt.primeCompl)).mpr
        (IsLocalization.mk'_spec' (Localization.AtPrime Q) (πA a) (⟨πA b, hs⟩ : Q.primeCompl)).symm
    have hφloc_ker : RingHom.ker φloc =
        (RingHom.ker πA).map (algebraMap Ahat (Localization.AtPrime Qt)) := by
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Qt.primeCompl x
        have hmk : IsLocalization.mk' (Localization.AtPrime Q) (πA a)
            (⟨πA s, hs⟩ : Q.primeCompl) = 0 := by
          have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime Qt) hloc_map a
            (IsLocalization.mk' (Localization.AtPrime Q) (πA a) (⟨πA s, hs⟩ : Q.primeCompl))
            (⟨s, hs⟩ : Qt.primeCompl)).mpr
            (IsLocalization.mk'_spec' (Localization.AtPrime Q) (πA a)
              (⟨πA s, hs⟩ : Q.primeCompl)).symm
          exact this.symm.trans (RingHom.mem_ker.mp hx)
        obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalization.mk'_eq_zero_iff (πA a)
          (⟨πA s, hs⟩ : Q.primeCompl)).mp hmk
        obtain ⟨u, rfl⟩ := hπA_surj t
        have hua_ker : u * a ∈ RingHom.ker πA := by
          rw [RingHom.mem_ker, map_mul]; exact ht0
        have hu_unit : IsUnit (algebraMap Ahat (Localization.AtPrime Qt) u) :=
          IsLocalization.map_units (Localization.AtPrime Qt) (⟨u, ht⟩ : Qt.primeCompl)
        have hs_unit : IsUnit (algebraMap Ahat (Localization.AtPrime Qt) s) :=
          IsLocalization.map_units (Localization.AtPrime Qt) ⟨s, hs⟩
        have hmul : algebraMap Ahat (Localization.AtPrime Qt) (u * s) *
            IsLocalization.mk' (Localization.AtPrime Qt) a ⟨s, hs⟩ =
            algebraMap Ahat (Localization.AtPrime Qt) (u * a) := by
          rw [map_mul, mul_assoc,
            IsLocalization.mk'_spec' (Localization.AtPrime Qt) a (⟨s, hs⟩ : Qt.primeCompl),
            map_mul]
        have hus_unit : IsUnit (algebraMap Ahat (Localization.AtPrime Qt) (u * s)) := by
          rw [map_mul]; exact hu_unit.mul hs_unit
        obtain ⟨v, hv⟩ := hus_unit.exists_left_inv
        have hx_eq : IsLocalization.mk' (Localization.AtPrime Qt) a ⟨s, hs⟩ =
            v * algebraMap Ahat (Localization.AtPrime Qt) (u * a) := by
          rw [← hmul, ← mul_assoc, hv, one_mul]
        rw [hx_eq]
        exact Ideal.mul_mem_left _ v (Ideal.mem_map_of_mem _ hua_ker)
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq, RingHom.comp_apply,
          RingHom.mem_ker.mp ha, map_zero]
    let eFib : (Localization.AtPrime Qt ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt))) ≃+*
        Localization.AtPrime Q :=
      (Ideal.quotientEquivAlgOfEq (Localization.AtPrime Qt)
        (hfiber_ideal.trans hφloc_ker.symm)).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hφloc_surj)
    have hnt : Nontrivial (Localization.AtPrime Qt ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt))) :=
      eFib.symm.injective.nontrivial
    have : IsLocalRing (Localization.AtPrime Qt ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt))) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    have hCM_quot : Module.IsCohenMacaulay
        (Localization.AtPrime Qt ⧸
          (maximalIdeal (Localization.AtPrime P)).map
            (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt)))
        (Localization.AtPrime Qt ⧸
          (maximalIdeal (Localization.AtPrime P)).map
            (algebraMap (Localization.AtPrime P) (Localization.AtPrime Qt))) :=
      (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        Ideal.Quotient.mk_surjective).mp hCM_fiber
    exact eFib.isCohenMacaulay_self_iff.mp hCM_quot
  -- Part B: `Q.height + dim (R̂ / Q) = dim R`.
  have hdim_eq : (Q.height : WithBot ℕ∞) + ringKrullDim (Rhat ⧸ Q) = ringKrullDim R := by
    have hAM_eq := hCM_AM.height_add_ringKrullDim_quotient P
    have hAhat_eq := hCM_Ahat.height_add_ringKrullDim_quotient Qt
    have hdim_hat : ringKrullDim Ahat = ringKrullDim AM :=
      TauCeti.AdicCompletion.ringKrullDim_eq (R := AM)
    have hdim_quotP : ringKrullDim (AM ⧸ P) = ringKrullDim R :=
      ringKrullDim_eq_of_ringEquiv eAMR
    let eQtQ : Ahat ⧸ Qt ≃+* Rhat ⧸ Q :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift Qt ((Ideal.Quotient.mk Q).comp πA)
          fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          have ha : πA a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha,
         fun y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨a, rfl⟩ := hπA_surj r
          exact ⟨Ideal.Quotient.mk Qt a, rfl⟩⟩
    have hdim_quotQ : ringKrullDim (Ahat ⧸ Qt) = ringKrullDim (Rhat ⧸ Q) :=
      ringKrullDim_eq_of_ringEquiv eQtQ
    -- Flatness of `AM → Â` gives going down, hence `ht Qt = ht P + ht Q`.
    have hht_Qt : Qt.height = P.height + Q.height := by
      have hgd := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P Qt
      -- Identify `Â ⧸ P Â ≃+* R̂` carrying `Qt / P Â` to `Q`.
      let ePA : Ahat ⧸ P.map (algebraMap AM Ahat) ≃+* Rhat :=
        (Ideal.quotientEquivAlgOfEq Ahat hπA_ker.symm).toRingEquiv.trans
          (RingHom.quotientKerEquivOfSurjective hπA_surj)
      have hePA_map : (Qt.map (Ideal.Quotient.mk (P.map (algebraMap AM Ahat)))).map
          ePA.toRingHom = Q := by
        rw [Ideal.map_map]
        have hcomp : ePA.toRingHom.comp (Ideal.Quotient.mk (P.map (algebraMap AM Ahat))) = πA := by
          ext a; rfl
        rw [hcomp]
        exact Ideal.map_comap_of_surjective πA hπA_surj Q
      have hht_map : (Qt.map (Ideal.Quotient.mk (P.map (algebraMap AM Ahat)))).height =
          Q.height := by
        rw [← hePA_map]
        exact (ePA.height_map _).symm
      rw [hgd, hht_map]
    -- All heights and Krull dimensions of Noetherian local rings are finite natural numbers.
    obtain ⟨hP_n, hP_eq⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hP_prime.ne_top)
    obtain ⟨hQ_n, hQ_eq⟩ :=
      ENat.ne_top_iff_exists.mp (Ideal.height_ne_top (I := Q) Ideal.IsPrime.ne_top')
    have : Nontrivial (Rhat ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
    have : IsLocalRing (Rhat ⧸ Q) := .of_surjective' _ Ideal.Quotient.mk_surjective
    obtain ⟨dR_n, hdR_eq⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := R)
    obtain ⟨dQ_n, hdQ_eq⟩ := Module.exists_supportDim_eq_natCast (R := Rhat ⧸ Q) (M := Rhat ⧸ Q)
    rw [Module.supportDim_self_eq_ringKrullDim] at hdR_eq hdQ_eq
    rw [hht_Qt, hdim_quotQ, hdim_hat, WithBot.coe_add] at hAhat_eq
    rw [hdim_quotP] at hAM_eq
    have heq_all : (P.height : WithBot ℕ∞) + ((Q.height : WithBot ℕ∞) + ringKrullDim (Rhat ⧸ Q)) =
        (P.height : WithBot ℕ∞) + ringKrullDim R := by
      rw [← add_assoc, hAhat_eq, hAM_eq]
    rw [← hP_eq] at heq_all
    rw [← hQ_eq, hdR_eq, hdQ_eq] at heq_all ⊢
    norm_cast at heq_all ⊢
    omega
  exact ⟨hCM_RQ, hdim_eq⟩

end CompletionPresentation

/-! ### 2. Cohen presentation and uniform `Ext` annihilator -/

section ExtAnnihilator

private lemma exists_annihilator_ext_of_generic_cm
    {R T : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [CommRing T] [IsRegularLocalRing T]
    {m d : ℕ} (hm : ringKrullDim T = m) (hd : ringKrullDim R = d)
    [Algebra T (AdicCompletion (maximalIdeal R) R)]
    (hφ : Function.Surjective (algebraMap T (AdicCompletion (maximalIdeal R) R)))
    (hgen : ∀ Q : Ideal (AdicCompletion (maximalIdeal R) R), [Q.IsPrime] →
      Q.comap (algebraMap R (AdicCompletion (maximalIdeal R) R)) = ⊥ →
      Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) ∧
        (Q.height : WithBot ℕ∞) +
          ringKrullDim (AdicCompletion (maximalIdeal R) R ⧸ Q) = ringKrullDim R) :
    ∃ c : R, c ≠ 0 ∧ ∃ s : T,
      algebraMap T (AdicCompletion (maximalIdeal R) R) s =
        algebraMap R (AdicCompletion (maximalIdeal R) R) c ∧
      ∀ j > m - d, ∀ e : Ext (ModuleCat.of T (AdicCompletion (maximalIdeal R) R))
        (ModuleCat.of T T) j, s • e = 0 := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  have hfin_Rhat : Module.Finite T Rhat :=
    Module.Finite.of_surjective (Algebra.linearMap T Rhat) hφ
  have hfin_Ext : ∀ j : ℕ, 1 ≤ j →
      Module.Finite T (Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j) := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨F, ε, hFfin, hFfree, _, hεsurj, hεker, hFex⟩ :=
      exists_finiteFreeResolution hm Rhat
    have hFproj : ∀ n, Module.Projective T (F.X n) := fun n ↦ by
      have := hFfree n; infer_instance
    have hfin_hom : Module.Finite T (F.X (k + 1) →ₗ[T] T) := by
      have := hFfin (k + 1); infer_instance
    have hfin_cohom : Module.Finite T (F.cohomSucc k) :=
      Module.Finite.quotient (R := T) _
    exact Module.Finite.equiv (cohomSuccEquivExt ε hFproj hεsurj hεker hFex k)
  -- For each `j > m - d`, show the pullback of `ann_T(Ext^j(R̂, T))` to `R` is nonzero.
  have hJ_ne_bot : ∀ j > m - d,
      ((Module.annihilator T (Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j)).map
        (algebraMap T Rhat)).comap (algebraMap R Rhat) ≠ ⊥ := by
    intro j hj hbot
    set E := Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j
    set Ij := (Module.annihilator T E).map (algebraMap T Rhat)
    -- `Ij` is disjoint from the image of `R \ {0}` in `R̂`, so extend `Ij` to a prime `Q`
    -- with `Q ∩ R = ⊥`.
    let S0 : Submonoid R := (⊥ : Ideal R).primeCompl
    let S : Submonoid Rhat := S0.map (algebraMap R Rhat)
    have hdisj : Disjoint (S : Set Rhat) (Ij : Set Rhat) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hmem
      have hr0 : r ∈ (⊥ : Ideal R) := hbot ▸ hmem
      exact hr hr0
    obtain ⟨Q, hQ_prime, hIj_le, hQ_disj⟩ := Ideal.exists_le_prime_disjoint Ij S hdisj.symm
    have hQ0 : Q.comap (algebraMap R Rhat) = ⊥ := by
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro hr
        by_contra hr0
        exact Set.disjoint_left.mp hQ_disj hr ⟨r, hr0, rfl⟩
      · rintro rfl; simp
    -- Pull `Q` back to `q : Ideal T` and localize `Ext^j_T(R̂, T)` at `q`.
    let q : Ideal T := Q.comap (algebraMap T Rhat)
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    have hann_le : Module.annihilator T E ≤ q := fun t ht ↦
      hIj_le (Ideal.mem_map_of_mem _ ht)
    have hfinE : Module.Finite T E := hfin_Ext j (by omega)
    -- Nontriviality of `LocalizedModule q.primeCompl E`.
    have hnt_loc : Nontrivial (LocalizedModule q.primeCompl E) := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      obtain ⟨s, hs⟩ := hfinE.fg_top
      have hex : ∀ x : E, ∃ t ∈ q.primeCompl, t • x = 0 := fun x ↦ by
        have h0 : LocalizedModule.mk x (1 : q.primeCompl) = 0 := Subsingleton.elim _ _
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
        obtain ⟨⟨t, ht⟩, ht0⟩ := h0
        exact ⟨t, ht, by simpa using ht0⟩
      choose f hf_mem hf_kill using hex
      let tprod : T := ∏ x ∈ s, f x
      have htprod_not : tprod ∉ q := q.primeCompl.prod_mem fun x _ ↦ hf_mem x
      have htprod_ann : tprod ∈ Module.annihilator T E := by
        rw [Module.mem_annihilator]
        intro x
        have hx : x ∈ Submodule.span T (s : Set E) := hs ▸ Submodule.mem_top
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [smul_comm, ha, smul_zero]) hx
        obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem f hy
        change (∏ x ∈ s, f x) • y = 0
        rw [hu, mul_comm, mul_smul, hf_kill y, smul_zero]
      exact htprod_not (hann_le htprod_ann)
    -- Localize `Ext` at `q`: `Ext^j_{T_q}(R̂_q, T_q)` is nontrivial.
    have hnt_ext : Nontrivial
        (Ext ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T Rhat))
          ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T T)) j) :=
      (ModuleCat.localizedModuleExtLinearEquiv q.primeCompl
        (ModuleCat.of T Rhat) (ModuleCat.of T T) j).toEquiv.nontrivial_congr.mp hnt_loc
    -- Identify `T_q`-modules `R̂_q ≃ R̂_Q` and `T_q`-self, and compute `pd_{T_q}(R̂_Q)`.
    let Tq := Localization.AtPrime q
    let RQ := Localization.AtPrime Q
    have hTq_reg : IsRegularLocalRing Tq := IsRegularRing.isRegularLocalRing_localization q
    have hCM_RQ_and_dim := hgen Q hQ0
    have hCM_RQ : Module.IsCohenMacaulay RQ RQ := hCM_RQ_and_dim.1
    have hdim_RQ_sum : (Q.height : WithBot ℕ∞) + ringKrullDim (Rhat ⧸ Q) = d := by
      rw [← hd]; exact hCM_RQ_and_dim.2
    -- Height arithmetic: `q.height = Q.height + (m - d)`.
    have hCM_T : Module.IsCohenMacaulay T T := TauCeti.IsRegularLocalRing.isCohenMacaulay
    have hdim_T_sum := hCM_T.height_add_ringKrullDim_quotient q
    let eTqQ : T ⧸ q ≃+* Rhat ⧸ Q :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift q ((Ideal.Quotient.mk Q).comp (algebraMap T Rhat))
          fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          have ha : algebraMap T Rhat a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha,
         fun y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨a, rfl⟩ := hφ r
          exact ⟨Ideal.Quotient.mk q a, rfl⟩⟩
    have hdim_TqQ : ringKrullDim (T ⧸ q) = ringKrullDim (Rhat ⧸ Q) :=
      ringKrullDim_eq_of_ringEquiv eTqQ
    have : Nontrivial (Rhat ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ_prime.ne_top
    have : IsLocalRing (Rhat ⧸ Q) := .of_surjective' _ Ideal.Quotient.mk_surjective
    obtain ⟨hq_n, hq_eq⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hq_prime.ne_top)
    obtain ⟨hQ_n, hQ_eq⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hQ_prime.ne_top)
    obtain ⟨dQ_n, hdQ_eq⟩ := Module.exists_supportDim_eq_natCast (R := Rhat ⧸ Q) (M := Rhat ⧸ Q)
    rw [Module.supportDim_self_eq_ringKrullDim] at hdQ_eq
    have hmd : d ≤ m := by
      have hdim_le : ringKrullDim Rhat ≤ ringKrullDim T :=
        ringKrullDim_le_of_surjective (algebraMap T Rhat) hφ
      rw [TauCeti.AdicCompletion.ringKrullDim_eq, hd, hm] at hdim_le
      exact_mod_cast hdim_le
    have hheight_arith : hq_n = hQ_n + (m - d) := by
      rw [hm, hdim_TqQ, ← hq_eq, hdQ_eq] at hdim_T_sum
      rw [← hQ_eq, hdQ_eq] at hdim_RQ_sum
      norm_cast at hdim_T_sum hdim_RQ_sum
      omega
    -- Construct surjective local hom `φq : T_q →+* R̂_Q` and `T_q`-equiv `R̂_q ≃ₗ R̂_Q`.
    have hq_unit : ∀ s : q.primeCompl,
        IsUnit (((algebraMap Rhat RQ).comp (algebraMap T Rhat)) s) :=
      fun ⟨t, ht⟩ ↦ IsLocalization.map_units RQ (⟨algebraMap T Rhat t, ht⟩ : Q.primeCompl)
    let φq : Tq →+* RQ := IsLocalization.lift hq_unit
    have hφq_surj : Function.Surjective φq := fun y ↦ by
      obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
      obtain ⟨a, rfl⟩ := hφ r
      obtain ⟨b, rfl⟩ := hφ s
      refine ⟨IsLocalization.mk' Tq a (⟨b, hs⟩ : q.primeCompl), ?_⟩
      exact (IsLocalization.lift_mk'_spec hq_unit a
        (IsLocalization.mk' RQ (algebraMap T Rhat a) (⟨algebraMap T Rhat b, hs⟩ : Q.primeCompl))
        (⟨b, hs⟩ : q.primeCompl)).mpr
        (IsLocalization.mk'_spec' RQ (algebraMap T Rhat a)
          (⟨algebraMap T Rhat b, hs⟩ : Q.primeCompl)).symm
    let _ : Algebra Tq RQ := φq.toAlgebra
    have hST_T_Tq_RQ : IsScalarTower T Tq RQ := IsScalarTower.of_algebraMap_eq fun t ↦ by
      change algebraMap Rhat RQ (algebraMap T Rhat t) = φq (algebraMap T Tq t)
      exact (IsLocalization.lift_eq hq_unit t).symm
    have hST_T_Rhat_RQ : IsScalarTower T Rhat RQ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hisloc_RQ : IsLocalizedModule q.primeCompl
        (IsScalarTower.toAlgHom T Rhat RQ).toLinearMap := by
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun y ↦ ?_, fun {x y} hxy ↦ ?_⟩
      · convert (IsLocalization.map_units RQ (⟨algebraMap T Rhat t, ht⟩ : Q.primeCompl)).map
          (Algebra.lmul T RQ).toMonoidHom
        ext z
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply T Rhat RQ]
      · obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
        obtain ⟨b, rfl⟩ := hφ s
        refine ⟨⟨r, ⟨b, hs⟩⟩, ?_⟩
        change b • IsLocalization.mk' RQ r ⟨algebraMap T Rhat b, hs⟩ = algebraMap Rhat RQ r
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply T Rhat RQ]
        exact IsLocalization.mk'_spec' RQ r (⟨algebraMap T Rhat b, hs⟩ : Q.primeCompl)
      · obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalization.eq_iff_exists Q.primeCompl RQ).mp hxy
        obtain ⟨u, rfl⟩ := hφ t
        exact ⟨⟨u, ht⟩, by change u • x = u • y; simpa [Algebra.smul_def] using ht0⟩
    have : IsLocalizedModule q.primeCompl
        ((ModuleCat.of T Rhat).localizedModuleMkLinearMap q.primeCompl) :=
      ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of T Rhat) q.primeCompl
    have : IsLocalizedModule q.primeCompl
        ((ModuleCat.of T T).localizedModuleMkLinearMap q.primeCompl) :=
      ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of T T) q.primeCompl
    let eRhat_loc : ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj
        (ModuleCat.of T Rhat)) ≅ ModuleCat.of Tq RQ :=
      ((IsLocalizedModule.linearEquiv q.primeCompl
        ((ModuleCat.of T Rhat).localizedModuleMkLinearMap q.primeCompl)
        (IsScalarTower.toAlgHom T Rhat RQ).toLinearMap).extendScalarsOfIsLocalization
        q.primeCompl Tq).toModuleIso
    let eT_loc : ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj
        (ModuleCat.of T T)) ≅ ModuleCat.of Tq Tq :=
      ((IsLocalizedModule.linearEquiv q.primeCompl
        ((ModuleCat.of T T).localizedModuleMkLinearMap q.primeCompl)
        (Algebra.linearMap T Tq)).extendScalarsOfIsLocalization q.primeCompl Tq).toModuleIso
    have hnt_ext' : Nontrivial (Ext (ModuleCat.of Tq RQ) (ModuleCat.of Tq Tq) j) := by
      let fwd : Ext ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T Rhat))
          ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T T)) j →
          Ext (ModuleCat.of Tq RQ) (ModuleCat.of Tq Tq) j :=
        fun e ↦ ((Ext.mk₀ eRhat_loc.inv).comp e (zero_add j)).comp (Ext.mk₀ eT_loc.hom) (add_zero j)
      let bwd : Ext (ModuleCat.of Tq RQ) (ModuleCat.of Tq Tq) j →
          Ext ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T Rhat))
          ((ModuleCat.localizedModuleFunctor.{u} q.primeCompl).obj (ModuleCat.of T T)) j :=
        fun e ↦ ((Ext.mk₀ eRhat_loc.hom).comp e (zero_add j)).comp (Ext.mk₀ eT_loc.inv) (add_zero j)
      have hinj : Function.Injective fwd := Function.LeftInverse.injective (g := bwd) fun e ↦ by
        simp only [fwd, bwd, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
          Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
          Ext.mk₀_id_comp, Ext.comp_mk₀_id]
      exact hinj.nontrivial
    -- Auslander–Buchsbaum over the regular local ring `T_q` bounds `pd_{T_q}(R̂_Q) ≤ m - d < j`.
    have hfin_RQ_Tq : Module.Finite Tq RQ :=
      Module.Finite.of_surjective (Algebra.linearMap Tq RQ) hφq_surj
    have hpd_fin : projectiveDimension (ModuleCat.of Tq RQ) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, ← hq_eq]
          exact WithBot.coe_injective.ne (ENat.natCast_ne_top hq_n))
        (ModuleCat.projectiveDimension_le_ringKrullDim (ModuleCat.of Tq RQ))
    have hab := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of Tq RQ) hpd_fin
    have hdepth_RQ : IsLocalRing.depth (ModuleCat.of Tq RQ) = (hQ_n : ℕ∞) := by
      have h1 : IsLocalRing.depth (ModuleCat.of Tq RQ) =
          IsLocalRing.depth (ModuleCat.of RQ RQ) :=
        IsLocalRing.depth_eq_depth_of_surjective (R := Tq) (T := RQ) (M := RQ) hφq_surj
      have h2 : (IsLocalRing.depth (ModuleCat.of RQ RQ) : WithBot ℕ∞) = ringKrullDim RQ := by
        rw [← Module.supportDim_self_eq_ringKrullDim]
        exact (Module.isCohenMacaulay_iff_depth_eq.mp hCM_RQ)
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q, ← hQ_eq] at h2
      rw [h1]
      exact WithBot.coe_injective h2
    have hdepth_Tq : IsLocalRing.depth (ModuleCat.of Tq Tq) = (hq_n : ℕ∞) := by
      have hCM_Tq : Module.IsCohenMacaulay Tq Tq := TauCeti.IsRegularLocalRing.isCohenMacaulay
      have h2 : (IsLocalRing.depth (ModuleCat.of Tq Tq) : WithBot ℕ∞) = ringKrullDim Tq := by
        rw [← Module.supportDim_self_eq_ringKrullDim]
        exact (Module.isCohenMacaulay_iff_depth_eq.mp hCM_Tq)
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, ← hq_eq] at h2
      exact WithBot.coe_injective h2
    have hpd_le : projectiveDimension (ModuleCat.of Tq RQ) ≤ ((m - d : ℕ) : WithBot ℕ∞) := by
      have hbot : projectiveDimension (ModuleCat.of Tq RQ) ≠ ⊥ := by
        rw [ne_eq, projectiveDimension_eq_bot_iff]
        exact fun h ↦ not_subsingleton RQ (ModuleCat.subsingleton_of_isZero h)
      obtain ⟨p_enat, hp_eq⟩ := WithBot.ne_bot_iff_exists.mp hbot
      have hp_ne_top : p_enat ≠ ⊤ := fun h ↦ hpd_fin (by simp [← hp_eq, h])
      obtain ⟨p_nat, rfl⟩ := ENat.ne_top_iff_exists.mp hp_ne_top
      rw [← hp_eq, hdepth_RQ, hdepth_Tq] at hab
      have hab_nat : p_nat + hQ_n = hq_n := by exact_mod_cast hab
      rw [← hp_eq]
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    have hpdLE : HasProjectiveDimensionLE (ModuleCat.of Tq RQ) (m - d) :=
      (projectiveDimension_le_iff _ _).mp hpd_le
    have hsub : Subsingleton (Ext (ModuleCat.of Tq RQ) (ModuleCat.of Tq Tq) j) :=
      HasProjectiveDimensionLT.subsingleton (ModuleCat.of Tq RQ) (m - d + 1) j (by omega)
        (ModuleCat.of Tq Tq)
    exact false_of_nontrivial_of_subsingleton (Ext (ModuleCat.of Tq RQ) (ModuleCat.of Tq Tq) j)
  -- Pick a nonzero `c_j ∈ J_j` for each `j ∈ Finset.Ioc (m - d) m` and multiply them.
  have hex_c : ∀ j ∈ Finset.Ioc (m - d) m,
      ∃ c : R, c ≠ 0 ∧ algebraMap R Rhat c ∈
        (Module.annihilator T (Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j)).map
          (algebraMap T Rhat) := by
    intro j hj
    have hne := hJ_ne_bot j (Finset.mem_Ioc.mp hj).1
    obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨c, hc0, hc_mem⟩
  choose cj hcj0 hcj_mem using hex_c
  let c : R := ∏ j ∈ (Finset.Ioc (m - d) m).attach, cj j.1 j.2
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hcj0 j.1 j.2
  obtain ⟨s, hs⟩ := hφ (algebraMap R Rhat c)
  refine ⟨c, hc0, s, hs, fun j hj e ↦ ?_⟩
  by_cases hjm : j ≤ m
  · have hj_mem : j ∈ Finset.Ioc (m - d) m := Finset.mem_Ioc.mpr ⟨hj, hjm⟩
    have hc_mem : algebraMap R Rhat c ∈
        (Module.annihilator T (Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j)).map
          (algebraMap T Rhat) := by
      have hdvd : cj j hj_mem ∣ c :=
        Finset.dvd_prod_of_mem (fun x : { j // j ∈ Finset.Ioc (m - d) m } ↦ cj x.1 x.2)
          (Finset.mem_attach _ ⟨j, hj_mem⟩)
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, map_mul]
      exact Ideal.mul_mem_right _ _ (hcj_mem j hj_mem)
    rw [← hs] at hc_mem
    obtain ⟨s', hs'_ann, hs'_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hφ).mp hc_mem
    have hdiff_ann : s - s' ∈ Module.annihilator T Rhat := by
      rw [Module.mem_annihilator]
      intro x
      rw [Algebra.smul_def, map_sub, hs'_eq, sub_self, zero_mul]
    have hdiff_kill : (s - s') • e = 0 :=
      Ext.smul_eq_zero_of_mem_annihilator_left hdiff_ann e
    have hs'_kill : s' • e = 0 := Module.mem_annihilator.mp hs'_ann e
    have hcalc : s • e = (s - s') • e + s' • e := by rw [← add_smul, sub_add_cancel]
    rw [hcalc, hdiff_kill, hs'_kill, add_zero]
  · -- For `j > m`, `pd_T(R̂) ≤ dim T = m < j`, so `Ext^j_T(R̂, T) = 0`.
    have hpdLE : HasProjectiveDimensionLE (ModuleCat.of T Rhat) m :=
      (projectiveDimension_le_iff _ _).mp <|
        (ModuleCat.projectiveDimension_le_ringKrullDim (ModuleCat.of T Rhat)).trans
          (by rw [hm])
    have : Subsingleton (Ext (ModuleCat.of T Rhat) (ModuleCat.of T T) j) :=
      HasProjectiveDimensionLT.subsingleton (ModuleCat.of T Rhat) (m + 1) j (by omega)
        (ModuleCat.of T T)
    exact Subsingleton.elim _ _

end ExtAnnihilator

/-! ### 3. Uniform colon capturing via iterated mapping cones -/

section UniformColonCapture

private lemma uniform_colon_capture_of_ext_annihilator
    {R T : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing T] [IsRegularLocalRing T]
    {m d : ℕ} (hm : ringKrullDim T = m) (hd : ringKrullDim R = d) (hd3 : 3 ≤ d)
    [Algebra T (AdicCompletion (maximalIdeal R) R)]
    (hφ : Function.Surjective (algebraMap T (AdicCompletion (maximalIdeal R) R)))
    {c : R} {s : T}
    (hs : algebraMap T (AdicCompletion (maximalIdeal R) R) s =
      algebraMap R (AdicCompletion (maximalIdeal R) R) c)
    (hkill : ∀ j > m - d, ∀ e : Ext (ModuleCat.of T (AdicCompletion (maximalIdeal R) R))
      (ModuleCat.of T T) j, s • e = 0)
    (yd : R) (ys : List R) (hsop : IsLocalRing.IsListSystemOfParameters R (yd :: ys))
    (z : R) (hz : yd * z ∈ Ideal.ofList ys) :
    c ^ (2 ^ d) * z ∈ Ideal.ofList ys := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  have hlen_sop : (yd :: ys).length = d := by
    have := hsop.length_eq_ringKrullDim
    rw [hd] at this
    exact_mod_cast this
  have hmd : d ≤ m := by
    have hdim_le : ringKrullDim Rhat ≤ ringKrullDim T :=
      ringKrullDim_le_of_surjective (algebraMap T Rhat) hφ
    rw [TauCeti.AdicCompletion.ringKrullDim_eq, hd, hm] at hdim_le
    exact_mod_cast hdim_le
  -- Choose a finite free resolution `F` of `R̂` over `T`.
  have hfin_Rhat : Module.Finite T Rhat :=
    Module.Finite.of_surjective (Algebra.linearMap T Rhat) hφ
  obtain ⟨F, ε, hFfin, hFfree, _, hεsurj, hεker, hFex⟩ :=
    exists_finiteFreeResolution hm Rhat
  have hFproj : ∀ n, Module.Projective T (F.X n) := fun n ↦ by
    have := hFfree n; infer_instance
  -- `s` kills `F.cohomSucc j` for all `j ≥ m - d`.
  have hFkill : F.KillsCohomology (m - d) s := by
    rw [ChainCpx.killsCohomology_iff]
    intro j hj x
    let e := cohomSuccEquivExt ε hFproj hεsurj hεker hFex j
    apply e.injective
    rw [map_smul, map_zero]
    exact hkill (j + 1) (by omega) (e x)
  -- Lift `ys` and `yd` along `φ : T ↠ R̂`.
  have hlift_elem : ∀ r : R, ∃ t : T, algebraMap T Rhat t = algebraMap R Rhat r := fun r ↦
    hφ (algebraMap R Rhat r)
  choose liftT hliftT using hlift_elem
  let td : T := liftT yd
  let ts : List T := ys.map liftT
  let C := F.coneList ts
  let D := C.cone td
  -- Check that `D` satisfies all hypotheses of `extMaxEquivCohomSucc`.
  have hDfin : ∀ n, Module.Finite T (D.X n) :=
    F.coneList_finite hFfin (td :: ts)
  have hDfree : ∀ n, Module.Free T (D.X n) :=
    F.coneList_free hFfree (td :: ts)
  have hmap_ts : (Ideal.ofList ts).map (algebraMap T Rhat) =
      (Ideal.ofList ys).map (algebraMap R Rhat) := by
    rw [Ideal.map_ofList, Ideal.map_ofList]
    congr 1
    simp [ts, List.map_map, Function.comp_def, hliftT]
  have hDsupp : ∀ n, maximalIdeal T ≤ (Module.annihilator T (D.homol n)).radical := by
    intro n t ht
    have hmap_max := IsLocalRing.map_maximalIdeal_of_surjective (algebraMap T Rhat) hφ
    have ht_Rhat : algebraMap T Rhat t ∈ maximalIdeal Rhat :=
      hmap_max ▸ Ideal.mem_map_of_mem _ ht
    have hsop_rad : maximalIdeal R ≤ (Ideal.ofList (yd :: ys)).radical :=
      hsop.radical_ofList_eq_maximalIdeal.symm.le
    have hrad_Rhat : maximalIdeal Rhat ≤
        ((Ideal.ofList (yd :: ys)).map (algebraMap R Rhat)).radical := by
      rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap]
      intro r hr
      obtain ⟨k, hk⟩ := hsop_rad hr
      exact ⟨k, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hk⟩
    obtain ⟨k, hk⟩ := hrad_Rhat ht_Rhat
    have hmap_eq : (Ideal.ofList (yd :: ys)).map (algebraMap R Rhat) =
        (Ideal.ofList (td :: ts)).map (algebraMap T Rhat) := by
      rw [Ideal.map_ofList, Ideal.map_ofList]
      congr 1
      simp [td, ts, List.map_map, Function.comp_def, hliftT]
    rw [hmap_eq, ← map_pow] at hk
    obtain ⟨u, hu_mem, hu_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hφ).mp hk
    have hle_ann : RingHom.ker (algebraMap T Rhat) ⊔ Ideal.ofList (td :: ts) ≤
        Module.annihilator T (D.homol n) := by
      refine sup_le ?_ ?_
      · intro r hr
        have hr_ann : r ∈ Module.annihilator T Rhat := by
          rw [Module.mem_annihilator]
          intro x
          rw [Algebra.smul_def, RingHom.mem_ker.mp hr, zero_mul]
        have hnh : F.IsNullHomotopic r :=
          ChainCpx.isNullHomotopic_of_exact_of_projective ε hεker hFex hFproj hr_ann
        exact (hnh.coneList (td :: ts)).mem_annihilator_homol n
      · rw [Ideal.ofList, Ideal.span_le]
        intro w hw
        exact (F.isNullHomotopic_coneList_of_mem (ws := td :: ts) hw).mem_annihilator_homol n
    refine ⟨k, hle_ann ?_⟩
    have hdiff : t ^ k - u ∈ RingHom.ker (algebraMap T Rhat) := by
      rw [RingHom.mem_ker, map_sub, hu_eq, sub_self]
    have htk : t ^ k = (t ^ k - u) + u := by ring
    rw [htk]
    exact Submodule.add_mem_sup hdiff hu_mem
  -- `s ^ (2 ^ d)` kills `D.cohomSucc m`, hence `Ext^m_T(D.homol 1, T)`, hence `D.homol 1`.
  have hDkill : D.KillsCohomology m (s ^ (2 ^ d)) := by
    have hk := hFkill.coneList (td :: ts)
    have hlen : (td :: ts).length = d := by simpa [ts] using hlen_sop
    have hidx : m - d + (td :: ts).length = m := by omega
    rw [hidx, hlen] at hk
    exact hk
  have hkill_cohom : ∀ x : D.cohomSucc m, s ^ (2 ^ d) • x = 0 :=
    (ChainCpx.killsCohomology_iff D m (s ^ (2 ^ d))).mp hDkill m le_rfl
  let eExt : Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) m ≃ₗ[T] D.cohomSucc m :=
    extMaxEquivCohomSucc hm (by omega : 2 ≤ m) D hDfin hDfree hDsupp
  have hkill_ext : ∀ e : Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) m,
      s ^ (2 ^ d) • e = 0 := fun e ↦ by
    apply eExt.injective
    rw [map_smul, map_zero]
    exact hkill_cohom (eExt e)
  have hfin_H1 : Module.Finite T (D.homol 1) := by
    have := hDfin 1
    exact Module.Finite.quotient (R := T) _
  have hvan_H1 : ∀ p < m,
      Subsingleton (Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) p) := fun p hp ↦
    subsingleton_ext_of_maximalIdeal_le_radical_annihilator hm (hDsupp 1) (ne_of_lt hp)
  have hkill_H1 : ∀ x : D.homol 1, s ^ (2 ^ d) • x = 0 :=
    annihilates_of_annihilates_extMax hm (by omega : 1 ≤ m) hvan_H1 hkill_ext
  -- Deduce colon capture in `C.X 0 ≃ F.X 0`, push forward via `ε`, and descend along `R → R̂`.
  obtain ⟨x0, hx0⟩ := hεsurj (algebraMap R Rhat z)
  let xC : C.X 0 := (F.coneListX0Equiv ts).symm x0
  have hmem_range : td • xC ∈ LinearMap.range (C.d 0) := by
    have hε_td : ε (td • x0) ∈ (Ideal.ofList ts) • (⊤ : Submodule T Rhat) := by
      rw [map_smul, hx0, Algebra.smul_def td (algebraMap R Rhat z)]
      dsimp only [td]
      rw [hliftT yd, ← map_mul]
      have h1 : algebraMap R Rhat (yd * z) ∈ (Ideal.ofList ts).map (algebraMap T Rhat) := by
        rw [hmap_ts]; exact Ideal.mem_map_of_mem _ hz
      simpa [Ideal.smul_top_eq_map] using h1
    have hmem_sup : td • x0 ∈
        LinearMap.range (F.d 0) ⊔ Ideal.ofList ts • (⊤ : Submodule T (F.X 0)) := by
      have hε_map : Submodule.map ε (Ideal.ofList ts • (⊤ : Submodule T (F.X 0))) =
          Ideal.ofList ts • (⊤ : Submodule T Rhat) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hεsurj]
      rw [← hε_map] at hε_td
      obtain ⟨w, hw_mem, hw_eq⟩ := hε_td
      have hdiff_ker : td • x0 - w ∈ LinearMap.range (F.d 0) := by
        rw [← hεker, LinearMap.mem_ker, map_sub, hw_eq, sub_self]
      have heq : td • x0 = (td • x0 - w) + w := by abel
      rw [heq]
      exact Submodule.add_mem_sup hdiff_ker hw_mem
    rw [← F.range_d_zero_coneList ts] at hmem_sup
    obtain ⟨u, hu_range, hu_eq⟩ := hmem_sup
    have hux : u = td • xC := by
      apply (F.coneListX0Equiv ts).injective
      change (F.coneListX0Equiv ts) u =
        (F.coneListX0Equiv ts) (td • (F.coneListX0Equiv ts).symm x0)
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact hu_eq
    rwa [← hux]
  have hcap_C : s ^ (2 ^ d) • xC ∈ LinearMap.range (C.d 0) :=
    ChainCpx.smul_eq_zero_of_smul_homol_cone_one hkill_H1 hmem_range
  have hcap_F : s ^ (2 ^ d) • x0 ∈
      LinearMap.range (F.d 0) ⊔ Ideal.ofList ts • (⊤ : Submodule T (F.X 0)) := by
    rw [← F.range_d_zero_coneList ts]
    refine ⟨s ^ (2 ^ d) • xC, hcap_C, ?_⟩
    change (F.coneListX0Equiv ts) (s ^ (2 ^ d) • (F.coneListX0Equiv ts).symm x0) = _
    rw [map_smul, LinearEquiv.apply_symm_apply]
  -- Apply `ε` to obtain `algebraMap R Rhat (c ^ (2 ^ d) * z) ∈ (Ideal.ofList ys).map _`.
  have hmem_Rhat : algebraMap R Rhat (c ^ (2 ^ d) * z) ∈
      (Ideal.ofList ys).map (algebraMap R Rhat) := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hcap_F
    have hεu : ε u = 0 := LinearMap.mem_ker.mp (hεker.symm ▸ hu)
    have hεv : ε v ∈ (Ideal.ofList ts).map (algebraMap T Rhat) := by
      have : ε v ∈ Submodule.map ε (Ideal.ofList ts • (⊤ : Submodule T (F.X 0))) := ⟨v, hv, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hεsurj,
        Ideal.smul_top_eq_map] at this
      exact this
    have hε_eq : ε (s ^ (2 ^ d) • x0) = algebraMap R Rhat (c ^ (2 ^ d) * z) := by
      rw [map_smul, hx0, Algebra.smul_def, map_pow, hs, ← map_pow, ← map_mul]
    rw [← hε_eq, ← huv, map_add, hεu, zero_add, ← hmap_ts]
    exact hεv
  -- Descend along the faithfully flat map `R → R̂`.
  have : Module.FaithfullyFlat R Rhat := .of_flat_of_isLocalHom
  have hcomap : ((Ideal.ofList ys).map (algebraMap R Rhat)).comap (algebraMap R Rhat) =
      Ideal.ofList ys := Ideal.comap_map_eq_self_of_faithfullyFlat (Ideal.ofList ys)
  rw [← hcomap]
  exact hmem_Rhat

end UniformColonCapture

/-! ### 4. Main theorem: F-rational quotients of Cohen–Macaulay rings are Cohen–Macaulay -/

section MainTheorem

private lemma isListSystemOfParameters_of_pow_perm
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {xs : List R} (hxs : IsLocalRing.IsListSystemOfParameters R xs)
    {k : ℕ} (hk : k < xs.length) (q t : ℕ) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    IsLocalRing.IsListSystemOfParameters R
      ((xs[k]'hk ^ q) :: ((xs.take k).map (· ^ q) ++ (xs.drop (k + 1)).map (· ^ t))) := by
  let xk := xs[k]'hk
  let ys := (xs.take k).map (· ^ q) ++ (xs.drop (k + 1)).map (· ^ t)
  rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
  refine ⟨inferInstance, le_antisymm ?_ ?_, ?_⟩
  · -- All entries lie in `maximalIdeal R`, hence the radical is `≤ maximalIdeal R`.
    rw [← (maximalIdeal.isMaximal R).isPrime.radical]
    refine Ideal.radical_mono ?_
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact Ideal.pow_mem_of_mem _ (hxs.mem_maximalIdeal (List.getElem_mem hk)) q (by omega)
    · rcases List.mem_append.mp hr' with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
        exact Ideal.pow_mem_of_mem _
          (hxs.mem_maximalIdeal (List.mem_of_mem_take hu)) q (by omega)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
        exact Ideal.pow_mem_of_mem _
          (hxs.mem_maximalIdeal (List.mem_of_mem_drop hu)) t (by omega)
  · -- Radical contains `maximalIdeal R`.
    have hxs_le : Ideal.ofList xs ≤ (Ideal.ofList (xk ^ q :: ys)).radical := by
      rw [Ideal.ofList, Ideal.span_le]
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      by_cases hik : i = k
      · subst hik
        exact ⟨q, Ideal.subset_span (List.mem_cons_self ..)⟩
      · by_cases hlt : i < k
        · refine ⟨q, Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
          refine List.mem_map.mpr ⟨xs[i]'hi, ?_, rfl⟩
          exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
        · refine ⟨t, Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))⟩
          refine List.mem_map.mpr ⟨xs[i]'hi, ?_, rfl⟩
          refine List.mem_iff_getElem.mpr ⟨i - (k + 1), by simp; omega, ?_⟩
          simp [Nat.add_sub_cancel' (by omega : k + 1 ≤ i)]
    exact hxs.radical_ofList_eq_maximalIdeal.symm.le.trans (Ideal.radical_le_radical_iff.mpr hxs_le)
  · -- Length equals `ringKrullDim R`.
    have hlen : (xk ^ q :: ys).length = xs.length := by
      simp only [ys, List.length_cons, List.length_append, List.length_map,
        List.length_take, List.length_drop]
      omega
    rw [hlen]
    exact hxs.length_eq_ringKrullDim

private lemma isWeaklyRegular_of_forall_colon_mem
    {R : Type u} [CommRing R] (xs : List R)
    (h : ∀ (k : ℕ) (hk : k < xs.length) (z : R),
      xs[k]'hk * z ∈ Ideal.ofList (xs.take k) → z ∈ Ideal.ofList (xs.take k)) :
    RingTheory.Sequence.IsWeaklyRegular R xs := by
  refine ⟨fun i hi a b hab ↦ ?_⟩
  obtain ⟨z1, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z2, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hsub : xs[i]'hi * (z1 - z2) ∈ Ideal.ofList (xs.take i) := by
    have h0 : Submodule.Quotient.mk (p := (Ideal.ofList (xs.take i) • ⊤ : Submodule R R))
        (xs[i]'hi * (z1 - z2)) = 0 := by
      change Submodule.Quotient.mk (xs[i]'hi • (z1 - z2)) = 0
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]
      exact hab
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0
    simpa [Ideal.smul_top_eq_map] using hmem
  rw [Submodule.Quotient.eq]
  simpa [Ideal.smul_top_eq_map] using h i hi (z1 - z2) hsub

/-- **Hochster–Huneke Cohen–Macaulayness of F-rational quotients of CM rings (Part 2).**
Every F-rational local ring `R` of characteristic `p` that is a homomorphic image of a
Cohen–Macaulay ring `A` is Cohen–Macaulay. -/
public theorem IsFRationalLocal.isCohenMacaulay_of_surjective_isCohenMacaulay
    {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hR : IsFRationalLocal R p)
    (hsurj : ∃ (A : Type u) (_ : CommRing A) (_ : TauCeti.Ring.IsCohenMacaulay A)
      (π : A →+* R), Function.Surjective π) :
    Module.IsCohenMacaulay R R := by
  have : IsNoetherianRing R := hR.isNoetherianRing
  have : IsDomain R := hR.isDomain
  have : IsIntegrallyClosed R := hR.isIntegrallyClosed
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := R)
  rw [Module.supportDim_self_eq_ringKrullDim] at hd
  -- Dimension `≤ 2`: every normal Noetherian local domain of dimension `≤ 2` is Cohen–Macaulay.
  by_cases hd2 : d ≤ 2
  · have : Ring.KrullDimLE 2 R := ⟨by change ringKrullDim R ≤ _; rw [hd]; exact_mod_cast hd2⟩
    exact Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two
  -- Dimension `≥ 3`: use Cohen structure + uniform colon capturing + F-rationality.
  have hd3 : 3 ≤ d := by omega
  obtain ⟨A, _, _, π, hπ⟩ := hsurj
  let Rhat := AdicCompletion (maximalIdeal R) R
  have : Module.FaithfullyFlat R Rhat := .of_flat_of_isLocalHom
  have hchar_Rhat : CharP Rhat p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R Rhat) p
  let _ : Algebra (ZMod p) Rhat := (ZMod.castHom dvd_rfl Rhat).toAlgebra
  obtain ⟨_, _, φ, hφ_surj, _, _⟩ :=
    TauCeti.exists_surjective_mvPowerSeries_spanFinrank (ZMod p) Rhat
      (maximalIdeal Rhat).fg_of_isNoetherianRing
  let m := (maximalIdeal Rhat).spanFinrank
  let T := MvPowerSeries (Fin m) (ResidueField Rhat)
  have hT_reg : IsRegularLocalRing T :=
    MvPowerSeries.isRegularLocalRing_of_field (ResidueField Rhat) (Fin m)
  have hT_dim : ringKrullDim T = m :=
    MvPowerSeries.ringKrullDim_fin_of_field (ResidueField Rhat) m
  -- Obtain nonzero `c ∈ R` and lift `s ∈ T` annihilating `Ext^j_T(R̂, T)` for all `j > m - d`.
  obtain ⟨c, hc0, s, hs, hkill⟩ :=
    @exists_annihilator_ext_of_generic_cm R T _ _ _ _ _ hT_reg m d hT_dim hd φ.toAlgebra hφ_surj
      (fun Q _ hQ0 ↦ exists_generic_isCohenMacaulay_and_height_add_dim π hπ Q hQ0)
  -- Pick a list system of parameters `xs` of `R` and show `xs` is `R`-regular.
  obtain ⟨xs, hxs⟩ := IsLocalRing.exists_isListSystemOfParameters R
  have hweak : RingTheory.Sequence.IsWeaklyRegular R xs := by
    refine isWeaklyRegular_of_forall_colon_mem xs fun k hk z hz ↦ ?_
    have hsub : IsLocalRing.IsSubsystemOfParameters R (xs.take k) :=
      IsLocalRing.IsSubsystemOfParameters.of_append_left
        (by rw [List.take_append_drop]; exact hxs.isSubsystemOfParameters)
    have htc : (Ideal.ofList (xs.take k)).IsTightlyClosed p :=
      hR.isTightlyClosed_of_isSubsystemOfParameters hsub
    rw [← htc, Ideal.mem_tightClosure_iff]
    refine ⟨c ^ (2 ^ d), Ring.mem_minimalPrimeCompl_iff_ne_zero.mpr (pow_ne_zero _ hc0), 0,
      fun e _ ↦ ?_⟩
    set q := p ^ e
    have hq1 : 1 ≤ q := Nat.one_le_pow e p (Fact.out : p.Prime).pos
    set Ikq := (Ideal.ofList (xs.take k)).frobeniusBracketPow p e
    -- Show `c ^ (2 ^ d) * z ^ q ∈ Ikq ⊔ (maximalIdeal R) ^ t` for every `t ≥ 1`.
    have hmem_sup : ∀ t ≥ 1, c ^ (2 ^ d) * z ^ q ∈ Ikq ⊔ maximalIdeal R ^ t := by
      intro t ht
      have hpow_hz : (xs[k]'hk ^ q) * z ^ q ∈ Ideal.ofList ((xs.take k).map (· ^ q)) := by
        rw [← mul_pow]
        have hmem_frob :
            (xs[k]'hk * z) ^ q ∈ (Ideal.ofList (xs.take k)).frobeniusBracketPow p e := by
          rw [Ideal.frobeniusBracketPow_def]
          exact Ideal.mem_map_of_mem _ hz
        rwa [frobeniusBracketPow_ofList] at hmem_frob
      let ys := (xs.take k).map (· ^ q) ++ (xs.drop (k + 1)).map (· ^ t)
      have hsop_qt := isListSystemOfParameters_of_pow_perm hxs hk q t hq1 ht
      have hhz_ys : (xs[k]'hk ^ q) * z ^ q ∈ Ideal.ofList ys := by
        have hle : Ideal.ofList ((xs.take k).map (· ^ q)) ≤ Ideal.ofList ys := by
          rw [Ideal.ofList, Ideal.ofList]
          exact Ideal.span_mono (by intro u hu; exact List.mem_append_left _ hu)
        exact hle hpow_hz
      have hcap := @uniform_colon_capture_of_ext_annihilator R T _ _ _ _ hT_reg m d hT_dim hd
        hd3 φ.toAlgebra hφ_surj c s hs hkill (xs[k]'hk ^ q) ys hsop_qt (z ^ q) hhz_ys
      have hys_le : Ideal.ofList ys ≤ Ikq ⊔ maximalIdeal R ^ t := by
        rw [Ideal.ofList, Ideal.span_le]
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · refine Ideal.mem_sup_left ?_
          dsimp only [Ikq]
          rw [frobeniusBracketPow_ofList]
          exact Ideal.subset_span h1
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
          refine Ideal.mem_sup_right ?_
          exact Ideal.pow_mem_pow (hxs.mem_maximalIdeal (List.mem_of_mem_drop hv)) t
      exact hys_le hcap
    -- Conclude `c ^ (2 ^ d) * z ^ q ∈ Ikq` by Krull's intersection theorem on `R ⧸ Ikq`.
    have hIkq_ne_top : Ikq ≠ ⊤ := by
      have hle_m : Ikq ≤ maximalIdeal R := by
        dsimp only [Ikq]
        rw [frobeniusBracketPow_ofList, Ideal.ofList, Ideal.span_le]
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact Ideal.pow_mem_of_mem _
          (hxs.mem_maximalIdeal (List.mem_of_mem_take hv)) q (by omega)
      exact ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hle_m
    have : Nontrivial (R ⧸ Ikq) := Ideal.Quotient.nontrivial_iff.mpr hIkq_ne_top
    have : IsLocalRing (R ⧸ Ikq) := .of_surjective' _ Ideal.Quotient.mk_surjective
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
      ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ Ikq))
        (maximalIdeal.isMaximal _).ne_top, Ideal.mem_iInf]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hmem_sup n hn)
      rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
      have hmap_q : (maximalIdeal R).map (Ideal.Quotient.mk Ikq) = maximalIdeal (R ⧸ Ikq) :=
        IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      rw [← hmap_q, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hv
  have hreg : RingTheory.Sequence.IsRegular R xs :=
    ⟨hweak, fun h ↦ hxs.isSubsystemOfParameters.ofList_ne_top
      (by simpa [Ideal.smul_top_eq_map] using h.symm)⟩
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp
    (IsLocalRing.isCohenMacaulay_iff_exists_isListSystemOfParameters_isRegular.mpr ⟨xs, hxs, hreg⟩)

end MainTheorem

end RingTheory
