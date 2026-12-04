/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceEmbed
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LocalSurfaceBlowup
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceComponents

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceGlobal
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SeparatingCohen
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Local Complete Normal Surface Blowup Oracle

This module assembles the local complete-normal-surface blowup oracle
`AlgebraicGeometry.LocalCompleteNormalSurfaceBlowupOracle` from three modular ingredients:

1. **Equicharacteristic separating Cohen normalization** (`hsep`), combined with the
   mixed-characteristic counterpart `exists_separating_cohen_normalization_mixed_char_dim_two`
   and the finite birational hypersurface embedding
   `exists_finite_birational_hypersurface_of_separating_cohen` in `HypersurfaceEmbed`.
2. **Embedded hypersurface blowup resolution in a 3-dimensional complete regular local ring**
   (`hhyp`), transferred to `Spec A` via
   `isRegular_and_dim_blowup_of_integral_birational_regular` in `LocalSurfaceBlowup`.
3. **Regular-surface ideal principalization** (`hprinc`), which upgrades an arbitrary nonzero
   resolving blowup center on `Spec A` to an `𝔪_A`-primary center via the algebraic colon trick
   `exists_primary_ideal_blowup_regular_of_any_blowup_and_principalization`.

## Main declarations

* `AlgebraicGeometry.localCompleteNormalSurfaceBlowupOracle_of_oracles`: reduces
  `LocalCompleteNormalSurfaceBlowupOracle` to the three modular oracles `hsep`, `hhyp`, `hprinc`.
-/

public section

universe u

open CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-- Every field `k` is complete with respect to its maximal ideal `⊥`. -/
private theorem isAdicComplete_maximalIdeal_field (k : Type u) [Field k] :
    IsAdicComplete (maximalIdeal k) k := by
  have hbot : maximalIdeal k = ⊥ := maximalIdeal_eq_bot
  rw [hbot]
  exact
    { toIsHausdorff := ⟨fun x hx ↦ by
        have h1 := SModEq.sub_mem.mp (hx 1)
        simpa [pow_one, smul_eq_mul, Ideal.mul_top] using h1⟩
      toIsPrecomplete := ⟨fun f hf ↦ ⟨f 1, fun n ↦ by
        cases n with
        | zero =>
          exact SModEq.sub_mem.mpr (by simp [pow_zero, smul_eq_mul])
        | succ m =>
          have hle : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
          have h1 := SModEq.sub_mem.mp (hf hle)
          have heq : f 1 = f (m + 1) := by
            have hmem : f 1 - f (m + 1) ∈ (⊥ : Ideal k) := by
              simpa [pow_one, smul_eq_mul, Ideal.mul_top] using h1
            exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)
          rw [heq]
          rfl⟩⟩ }

/-- **Modular assembly of `LocalCompleteNormalSurfaceBlowupOracle`**: combines
equicharacteristic separating Cohen normalization (`hsep`), embedded 3D complete hypersurface
blowup resolution (`hhyp`), and regular-surface principalization (`hprinc`) with the already
verified mixed-characteristic separating Cohen normalization, finite birational hypersurface
embedding, birational integral blowup transfer, and primary-center colon reduction. -/
theorem localCompleteNormalSurfaceBlowupOracle_of_oracles
    (hsep : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A],
      ringKrullDim A = 2 → ringChar A = ringChar (ResidueField A) →
      ∃ (φ : PowerSeries (PowerSeries (ResidueField A)) →+* A)
        (hφ : Function.Injective φ),
        IsLocalHom φ ∧
        Function.Surjective ((IsLocalRing.residue A).comp φ) ∧
        (let _ := φ.toAlgebra
         Module.Finite (PowerSeries (PowerSeries (ResidueField A))) A) ∧
        (let _ := (IsFractionRing.map
          (K := FractionRing (PowerSeries (PowerSeries (ResidueField A))))
          (L := FractionRing A) hφ).toAlgebra
         Algebra.IsSeparable
          (FractionRing (PowerSeries (PowerSeries (ResidueField A))))
          (FractionRing A)))
    (hhyp : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S]
      [IsAdicComplete (maximalIdeal S) S],
      ringKrullDim S = 3 → ∀ {f : S}, Prime f → f ∈ maximalIdeal S →
      (∃ E : Derivation ℤ S S, E f ∉ Ideal.span {f}) →
      let B := S ⧸ Ideal.span {f}
      ∃ (J : Ideal B), J ≠ ⊥ ∧
        IsRegular (Scheme.IdealSheafData.ofIdealTop
          (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ∧
        topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
          (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ≤ 2)
    (hprinc : ∀ (Y : Scheme.{u}) [IsRegular Y] [IsNoetherian Y],
      topologicalKrullDim Y ≤ 2 → ∀ (I : Y.IdealSheafData), Dense (I.support.compl : Set Y) →
        ∃ (n : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
          IsPointBlowupTower n h ∧ (I.comap h).IsEffectiveCartier ∧
          (∀ U : Y.Opens, (I.comap U.ι).IsEffectiveCartier → IsIso (h ∣_ U))) :
    LocalCompleteNormalSurfaceBlowupOracle.{u} := by
  intro A _ _ _ _ _ _ hdim
  by_cases hdim2 : ringKrullDim A = 2
  · -- Dimension 2: obtain a separating Cohen normalization `φ : R →+* A` from a 2D complete
    -- regular local ring `R` (handling both equicharacteristic and mixed characteristic).
    have hcohen :
        ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R)
          (_ : IsAdicComplete (maximalIdeal R) R)
          (φ : R →+* A) (hφ : Function.Injective φ),
          Function.Surjective ((residue A).comp φ) ∧
          ringKrullDim R = 2 ∧
          (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) ∧
          (let _ := (IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ).toAlgebra
           Algebra.IsSeparable (FractionRing R) (FractionRing A)) := by
      by_cases heq : ringChar A = ringChar (ResidueField A)
      · obtain ⟨φ, hφ, _, hsurj, hfin, hsep'⟩ := hsep A hdim2 heq
        let k := ResidueField A
        have _ : IsAdicComplete (maximalIdeal k) k := isAdicComplete_maximalIdeal_field k
        have _ : IsRegularLocalRing (PowerSeries k) := inferInstance
        have _ : IsRegularLocalRing (PowerSeries (PowerSeries k)) := inferInstance
        have _ : IsAdicComplete (maximalIdeal (PowerSeries (PowerSeries k)))
            (PowerSeries (PowerSeries k)) := inferInstance
        have hdimR : ringKrullDim (PowerSeries (PowerSeries k)) = 2 :=
          TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := PowerSeries k)
        exact ⟨PowerSeries (PowerSeries k), inferInstance, inferInstance, inferInstance,
          φ, hφ, hsurj, hdimR, hfin, hsep'⟩
      · obtain ⟨R, _, _, _, _, _, _, φ, hφ, _, hsurj, hdimR, hfin, hsep'⟩ :=
          exists_separating_cohen_normalization_mixed_char_dim_two A hdim2 heq
        exact ⟨R, inferInstance, inferInstance, inferInstance,
          φ, hφ, hsurj, hdimR, hfin, hsep'⟩
    rcases hcohen with ⟨R, _, _, _, φ, hφ, hsurj, hdimR, hfin, hsep'⟩
    -- Embed `Spec A` birationally and integrally over a hypersurface `S ⧸ (f)` in `S = R⟦T⟧`.
    obtain ⟨f, hf_prime, hf_mem, hE, ι, hι_inj, hι_int, hι_birat⟩ :=
      exists_finite_birational_hypersurface_of_separating_cohen φ hφ hsurj hfin hsep'
    let S := PowerSeries R
    have hdimS : ringKrullDim S = 3 := by
      rw [PowerSeries.ringKrullDim_of_isNoetherianRing (R := R), hdimR]
      rfl
    -- Resolve the hypersurface `B = S ⧸ (f)` via `hhyp`, then transfer to `Spec A`.
    obtain ⟨E, hEf⟩ := hE
    let E' : @Derivation ℤ S S _ CommRing.toCommSemiring CommRing.toCommSemiring.toAddCommMonoid
        (Ring.toIntAlgebra S) Semiring.toModule (AddCommGroup.toIntModule S) :=
      @Derivation.mk ℤ S S _ CommRing.toCommSemiring CommRing.toCommSemiring.toAddCommMonoid
        (Ring.toIntAlgebra S) Semiring.toModule (AddCommGroup.toIntModule S)
        { toFun := E
          map_add' := E.map_add'
          map_smul' := fun n x ↦ by
            change E (n • x) = n • E x
            exact map_zsmul E n x }
        E.map_one_eq_zero' E.leibniz'
    have hE'f : E' f ∉ Ideal.span {f} := hEf
    obtain ⟨J₀, hJ₀_ne, hreg₀, hdim₀⟩ := hhyp S hdimS hf_prime hf_mem ⟨E', hE'f⟩
    let B := S ⧸ Ideal.span {f}
    have _ : IsDomain B := Function.Injective.isDomain ι hι_inj
    have ⟨hreg₁, hdim₁⟩ :=
      isRegular_and_dim_blowup_of_integral_birational_regular
        ι hι_inj hι_int hι_birat J₀ hJ₀_ne hreg₀ hdim₀
    let J₁ : Ideal A := J₀.map ι
    have hJ₁_ne : J₁ ≠ ⊥ := by
      intro hbot
      apply hJ₀_ne
      refine le_antisymm (fun b hb ↦ Ideal.mem_bot.mpr ?_) bot_le
      have hmem : ι b ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mem_map_of_mem ι hb
      exact hι_inj ((Ideal.mem_bot.mp hmem).trans (map_zero ι).symm)
    -- Upgrade `J₁` to an `𝔪_A`-primary resolving ideal `K` using the colon trick + `hprinc`.
    exact exists_primary_ideal_blowup_regular_of_any_blowup_and_principalization
      hdim J₁ hJ₁_ne hreg₁ hdim₁ fun Y _ _ _ hY I hI ↦ hprinc Y hY I hI
  · -- Dimension `≤ 1`: a normal Noetherian local domain of dim `≤ 1` is already regular.
    have hle1 : ringKrullDim A ≤ 1 := by
      have hmax_ht : ((maximalIdeal A).height : WithBot ℕ∞) = ringKrullDim A :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      have hle2 : (maximalIdeal A).height ≤ 2 :=
        WithBot.coe_le_coe.mp (hmax_ht.trans_le hdim)
      have hne_top : (maximalIdeal A).height ≠ ⊤ :=
        ne_top_of_le_ne_top (by decide) hle2
      lift (maximalIdeal A).height to ℕ using hne_top with d hd
      have hd_le : d ≤ 2 := by
        have : (d : ℕ∞) ≤ (2 : ℕ) := by simpa [← hd] using hle2
        exact Nat.cast_le.mp this
      have hd_ne : d ≠ 2 := by
        intro hd2
        apply hdim2
        rw [← hmax_ht, hd2]
        rfl
      have hd_le1 : d ≤ 1 := by omega
      rw [← hmax_ht]
      exact_mod_cast hd_le1
    have _ : IsRegularLocalRing A := isRegularLocalRing_of_isIntegrallyClosed_dim_le_one A hle1
    exact exists_primary_ideal_blowup_regular_of_isRegularLocalRing hdim

/-- Instantiates `localCompleteNormalSurfaceBlowupOracle_of_oracles` with the verified
`SeparatingCohen.exists_separating_cohen_normalization_dim_two` and
`SurfacePrincipalization.exists_pointBlowupTower_principalization`, leaving only the embedded
3D complete hypersurface resolution theorem. -/
theorem localCompleteNormalSurfaceBlowupOracle_of_hypersurface
    (hhyp : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S]
      [IsAdicComplete (maximalIdeal S) S],
      ringKrullDim S = 3 → ∀ {f : S}, Prime f → f ∈ maximalIdeal S →
      (∃ E : Derivation ℤ S S, E f ∉ Ideal.span {f}) →
      let B := S ⧸ Ideal.span {f}
      ∃ (J : Ideal B), J ≠ ⊥ ∧
        IsRegular (Scheme.IdealSheafData.ofIdealTop
          (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ∧
        topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
          (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ≤ 2) :
    LocalCompleteNormalSurfaceBlowupOracle.{u} :=
  localCompleteNormalSurfaceBlowupOracle_of_oracles
    (fun A _ _ _ _ _ _ hdim heq ↦ exists_separating_cohen_normalization_dim_two A hdim heq)
    hhyp
    (fun _ _ _ hdim I hI ↦ exists_pointBlowupTower_principalization hdim I hI)

/-- **Local Complete Normal Surface Blowup Oracle** (unconditional theorem in Lean with standard
axioms): every
2-dimensional complete normal Noetherian local domain admits an `𝔪_A`-primary resolving ideal. -/
theorem localCompleteNormalSurfaceBlowupOracle : LocalCompleteNormalSurfaceBlowupOracle.{u} :=
  localCompleteNormalSurfaceBlowupOracle_of_hypersurface
    (fun S _ _ _ hdim _ hf hfm hder ↦
      exists_blowup_regular_of_complete_hypersurface_dim_three S hdim hf hfm hder)

end AlgebraicGeometry
