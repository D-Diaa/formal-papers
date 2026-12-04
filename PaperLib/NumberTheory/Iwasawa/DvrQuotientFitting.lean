/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.EisensteinLatticeExtraction

import PaperLib.RingTheory.UniqueFactorizationDomain.HeightOneFitting
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Cyclic DVR Quotient Factorization, Fitting Bounds, and Height-One Block-GMA Selmer Divisibility

Algebraic bridges for Iwasawa characteristic-ideal and Fitting-ideal divisibility over discrete
valuation rings (DVRs) and Noetherian unique factorization domains, proved under standard Lean
axioms:

1. **Cyclic DVR quotient factorization**: upgrades a surjective `O`-algebra map `O ↠ (T ⧸ I)` with
   `Module.length O (T ⧸ I) ≥ m` into an algebra homomorphism
   `(T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m)`.
2. **Cyclic DVR quotient Fitting-ideal bound**: deduces
   `TauCeti.fittingIdeal O (B ⧸ B') 0 ≤ maximalIdeal O ^ m` and `m ≤ Module.length O (B ⧸ B')`
   directly from cyclic `O ↠ (T ⧸ I)` of `O`-length `≥ m` and `B' ≤ I • ⊤`.
3. **Arbitrary-block height-one block-GMA Selmer divisibility**: for arbitrary nonempty finite
   block index types `d₁` and `d₂`, derives `TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis}`
   and `TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis}` from height-one prime two-block GMA
   congruences under local Sah central separation.

## Main declarations

* `PaperLib.NumberTheory.Iwasawa.exists_algHom_dvrQuotient_of_surjective_of_le_length`
* `PaperLib.NumberTheory.Iwasawa.fittingIdeal_zero_dvr_le_pow_of_cyclic_quotient`
* `PaperLib.NumberTheory.Iwasawa.iwasawa_heightOne_blockGMA_selmer_bound`

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83,
  Springer, 1997 (ISBN: 978-0-387-94762-4; DOI: 10.1007/978-1-4612-1934-7).
* G. Cornell, J. H. Silverman, and G. Stevens (eds.), *Modular Forms and Fermat's Last Theorem*,
  Springer, 1997 (ISBN: 978-0-387-98998-3; DOI: 10.1007/978-1-4612-1974-3).
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324, Société Mathématique de France, 2009 (DOI: 10.24033/ast.782).
* C. M. Skinner and A. J. Wiles, *Residually reducible representations and modular forms*,
  Publ. Math. IHÉS 89 (1999), 5–126 (DOI: 10.1007/bf02698855).
-/

universe u

open IsLocalRing NumberTheory
open scoped MonoidAlgebra TensorProduct

namespace PaperLib.NumberTheory.Iwasawa

open _root_.GaloisDeformation
open Representation (ofMatrixGL)

/-- **Cyclic DVR Quotient Factorization** (`thm:iwa_dqf_cyclic_fitting`): for a DVR `O` and an
`O`-algebra `T` with ideal `I`, if `algebraMap O (T ⧸ I)` is surjective (i.e. `T ⧸ I` is cyclic
over `O`) and `(m : ℕ∞) ≤ Module.length O (T ⧸ I)`, then there exists an `O`-algebra homomorphism
`π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m)`. -/
public theorem exists_algHom_dvrQuotient_of_surjective_of_le_length
    {O T : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing T] [Algebra O T] (I : Ideal T) {m : ℕ}
    (hsurj : Function.Surjective (algebraMap O (T ⧸ I)))
    (hlen : (m : ℕ∞) ≤ Module.length O (T ⧸ I)) :
    Nonempty ((T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m)) := by
  let K_ker : Ideal O := RingHom.ker (algebraMap O (T ⧸ I))
  let eRing : (O ⧸ K_ker) ≃+* (T ⧸ I) := RingHom.quotientKerEquivOfSurjective hsurj
  let eAlg : (O ⧸ K_ker) ≃ₐ[O] (T ⧸ I) :=
    { eRing with
      commutes' := fun o ↦ by
        change eRing (Ideal.Quotient.mk K_ker o) = algebraMap O (T ⧸ I) o
        exact RingHom.quotientKerEquivOfSurjective_apply_mk hsurj o }
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal K_ker
  by_cases ha0 : a = 0
  · have hle : K_ker ≤ maximalIdeal O ^ m := by
      rw [ha, ha0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]; exact bot_le
    exact ⟨(Ideal.Quotient.factorₐ O hle).comp eAlg.symm.toAlgHom⟩
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    have hK_eq : K_ker = maximalIdeal O ^ k := by
      rw [ha, Ideal.submodule_span_eq, Ideal.span_singleton_mul_left_unit u.isUnit,
        hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hlen_eq : Module.length O (T ⧸ I) = (k : ℕ∞) := by
      rw [← eAlg.toLinearEquiv.length_eq,
        (Ideal.quotientEquivAlgOfEq O hK_eq).toLinearEquiv.length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) k]
    rw [hlen_eq, Nat.cast_le] at hlen
    have hle : K_ker ≤ maximalIdeal O ^ m := by
      rw [hK_eq]; exact Ideal.pow_le_pow_right hlen
    let fac : (O ⧸ K_ker) →ₐ[O] (O ⧸ maximalIdeal O ^ m) :=
      Ideal.Quotient.factorₐ O hle
    exact ⟨fac.comp eAlg.symm.toAlgHom⟩

/-- **Cyclic DVR Quotient Fitting Bound** (`thm:iwa_dqf_cyclic_fitting`): combines
`exists_algHom_dvrQuotient_of_surjective_of_le_length` with
`fittingIdeal_zero_dvr_le_pow_of_quotient_submodule` to deduce
`TauCeti.fittingIdeal O (B ⧸ B') 0 ≤ maximalIdeal O ^ m` and `(m : ℕ∞) ≤ Module.length O (B ⧸ B')`
directly from cyclic `O ↠ (T ⧸ I)` of `O`-length `≥ m` and `B' ≤ I • ⊤`. -/
public theorem fittingIdeal_zero_dvr_le_pow_of_cyclic_quotient
    {O T B : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [CommRing T] [Algebra O T] (I : Ideal T)
    (hsurj : Function.Surjective (algebraMap O (T ⧸ I)))
    (hlen : (m : ℕ∞) ≤ Module.length O (T ⧸ I))
    [AddCommGroup B] [Module T B] [Module O B] [IsScalarTower O T B]
    [Module.Finite T B] [Module.Finite O B] [FaithfulSMul T B]
    (B' : Submodule T B) (hB' : B' ≤ I • (⊤ : Submodule T B)) :
    let _ : Module O (B ⧸ B') := Module.compHom (B ⧸ B') (algebraMap O T)
    ∃ (_ : Module.Finite O (B ⧸ B')),
      TauCeti.fittingIdeal O (B ⧸ B') 0 ≤ maximalIdeal O ^ m ∧
        (m : ℕ∞) ≤ Module.length O (B ⧸ B') := by
  obtain ⟨π⟩ := exists_algHom_dvrQuotient_of_surjective_of_le_length I hsurj hlen
  exact fittingIdeal_zero_dvr_le_pow_of_quotient_submodule m I π B' hB'

/-- **Arbitrary-Block Height-One Block-GMA Selmer Lattice Bound**
(`thm:iwa_dqf_blockgma_selmer`): for arbitrary nonempty finite block index types `d₁` and `d₂`,
a Noetherian UFD `Λ`, a finite torsion `Λ`-module `X`, and `L_Eis ≠ 0`, if at every height-one
prime `𝔭` containing `L_Eis` a two-block GMA congruence modulo `𝔪_𝔭^ord_𝔭(L_Eis)` satisfies
local Sah central separation and `X_𝔭` surjects `Λ_𝔭`-linearly onto
`PontryaginDual (selmerModule loc F)`, then BOTH
`TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis}` and
`TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis}`. -/
public theorem iwasawa_heightOne_blockGMA_selmer_bound
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {Λ X : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {L_Eis : Λ} (hL : L_Eis ≠ 0)
    (hgma : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      let O := Localization.AtPrime 𝔭.asIdeal
      let K_O := FractionRing O
      let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat
      ∃ (T K G : Type u) (_ : CommRing T) (_ : Algebra O T) (_ : CommRing K) (_ : Algebra T K)
        (hinj : Function.Injective (algebraMap T K)) (_ : Group G)
        (B C : Submodule T K) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K))
        (_ : Module.Finite T B) (_ : FaithfulSMul T B)
        (I : Ideal T) (hI : reducibilityIdeal B C ≤ I)
        (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
        (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
        (_ : Function.Surjective
          (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
            ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
        (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O)
        (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
        (ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O))
        (ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O))
        (_ : ∀ (g : G) (p q : d₁),
          π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
            (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
        (_ : ∀ (g : G) (p q : d₂),
          π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
            (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
        (_ : ∀ (g : G) (p q : d₁),
          (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q =
            residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
        (_ : ∀ (g : G) (p q : d₂),
          (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q =
            residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
        (_ : (ofMatrixGL ρbar₁).IsIrreducible)
        (_ : (ofMatrixGL ρbar₂).IsIrreducible)
        (_ : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
        (V : Type u) (H : V → Type u) (_ : ∀ v, Group (H v)) (φ : ∀ v, H v →* G)
        (z : ∀ v, H v) (_ : ∀ v (h : H v), z v * h = h * z v)
        (α₁ : V → O) (α₂ : V → Oˣ)
        (_ : ∀ v, (ρ₁ (φ v (z v)) : Matrix d₁ d₁ O) = α₁ v • 1)
        (_ : ∀ v, (ρ₂ (φ v (z v)) : Matrix d₂ d₂ O) = (α₂ v : O) • 1)
        (_ : ∀ v, IsUnit (α₁ v - (α₂ v : O)))
        (F :
          let M := BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)
          let _ (v : V) : DistribMulAction (H v) M := DistribMulAction.compHom M (φ v)
          let _ (v : V) : SMulCommClass (H v) O M :=
            { smul_comm := fun h r x ↦ smul_comm (φ v h) r x }
          NumberTheory.LinearSelmerStructure O (fun v ↦ NumberTheory.FirstCohomology (H v) M)),
        let M := BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)
        let _ (v : V) : DistribMulAction (H v) M := DistribMulAction.compHom M (φ v)
        let _ (v : V) : SMulCommClass (H v) O M :=
          { smul_comm := fun h r x ↦ smul_comm (φ v h) r x }
        let loc : ∀ v : V, NumberTheory.FirstCohomology G M →ₗ[O]
            NumberTheory.FirstCohomology (H v) M := fun v ↦ firstCohomologyRes (φ v)
        ∃ (pDual : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[O]
            AddCommGroup.PontryaginDual (NumberTheory.selmerModule loc F)),
          Function.Surjective pDual) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis} := by
  refine PaperLib.UniqueFactorizationDomain.fittingIdeal_zero_le_span_of_forall_heightOne_length
    hX hL fun 𝔭 h𝔭 hmem ↦ ?_
  let O := Localization.AtPrime 𝔭.asIdeal
  have _ : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hne_top : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis ≠ ⊤ := by
    rw [ne_eq, TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal]; exact hL
  obtain ⟨T, K, G, _, _, _, _, hinj, _, B, C, hBC, _, _, I, hI, π, ρ, hsurj, ρ₁, ρ₂, ρbar₁,
    ρbar₂, hdiag₁, hdiag₂, hcompat₁, hcompat₂, hirr₁, hirr₂, hne, V, H, _, φ, z, hz, α₁, α₂,
    hα₁, hα₂, hsep, F, pDual, hpDual⟩ := hgma 𝔭 h𝔭 hmem
  obtain ⟨_, _, _, _, _, hpont⟩ :=
    blockGMA_eisenstein_selmer_lattice (K_O := FractionRing O)
      hϖ hinj hI π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne φ z hz
      α₁ α₂ hα₁ hα₂ hsep F
  have hlen := hpont.trans (Module.length_le_of_surjective pDual hpDual)
  rwa [ENat.natCast_toNat hne_top] at hlen

end PaperLib.NumberTheory.Iwasawa
