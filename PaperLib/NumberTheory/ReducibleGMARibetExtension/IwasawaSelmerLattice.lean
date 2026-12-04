/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.EisensteinLatticeExtraction
public import PaperLib.RingTheory.Krull.HeightOneLocalization
public import PaperLib.RingTheory.UniqueFactorizationDomain.HeightOneFitting
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Krull Height-One Localizations and Iwasawa Selmer Lattice Bounds

This module connects the DVR Eisenstein-congruence finite lattice extraction machinery
(`PaperLib.NumberTheory.ReducibleGMARibetExtension.EisensteinLatticeExtraction`) to height-one
prime localizations of Krull domains (`PaperLib.RingTheory.Krull.HeightOneLocalization`) and
Noetherian unique factorization domains
(`PaperLib.RingTheory.UniqueFactorizationDomain.HeightOneFitting`), establishing decoupled
surjection-transfer bounds, single-prime block and multi-block GMA finite lattice bounds, and global
Iwasawa characteristic-ideal and zeroth Fitting-ideal divisibility theorems under standard Lean
axioms.

## Main results

* `PaperLib.GaloisDeformation.heightOne_localizedModule_length_and_fittingIdeal_of_surjective`:
  transfers a module-length lower bound across a surjective `O`-linear map from a finite
  localization `LocalizedModule P.primeCompl X` at a height-one prime `P` of a Krull domain,
  yielding both `(m : ℕ∞) ≤ Module.length O X_P` and `Fitt_0^O(X_P) ≤ maximalIdeal O ^ m`.
* `PaperLib.GaloisDeformation.iwasawa_heightOne_blockGMA_lattice_bound`,
  `PaperLib.GaloisDeformation.iwasawa_heightOne_multiBlockGMA_lattice_bound`:
  single height-one prime finite lattice extraction in `H¹(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` over a Krull
  domain for two-block and multi-block GMAs.
* `PaperLib.GaloisDeformation.iwasawa_charIdeal_le_of_heightOne_blockGMA`,
  `PaperLib.GaloisDeformation.iwasawa_charIdeal_le_of_heightOne_multiBlockGMA`:
  global `charIdeal Λ X ≤ Ideal.span {f}` and `TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f}`
  divisibility over a Noetherian UFD `Λ` from height-one block or multi-block GMA congruences and
  surjections onto Pontryagin duals of adjoint cohomology.

## References

* A. Wiles, *On ordinary λ-adic representations associated to modular forms*, Invent. Math.
  **94** (1988), 529–573, doi:10.1007/bf01394275.
* C. M. Skinner and A. J. Wiles, *Residually reducible representations and modular forms*, Publ.
  Math. Inst. Hautes Études Sci. **89** (1999), 5–126, doi:10.1007/bf02698855.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), doi:10.24033/ast.782.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1987, doi:10.1017/cbo9781139171762, ISBN 9780521259163.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997,
  doi:10.1007/978-1-4612-1934-7, ISBN 9781461273462.
-/

namespace PaperLib.GaloisDeformation

open IsLocalRing PaperLib.Krull PaperLib.UniqueFactorizationDomain
open scoped TensorProduct MonoidAlgebra
open _root_.GaloisDeformation
open Representation (ofMatrixGL)

universe u v

/-! ### 1. Height-one surjection transfer and Krull GMA lattice bounds -/

section HeightOneGMALattice

/-- **Height-One Surjection-Transfer Lemma over a Krull Domain**:
given a Krull domain `Λ` (`Ring.IsKrullDomain Λ`), a height-one prime `P ◁ Λ` with localization
`O := Localization.AtPrime P`, a `Λ`-module `X` whose localization `X_P` is finite over `O`, an
`O`-module `D : Type v`, and a surjective `O`-linear map `pDual : X_P →ₗ[O] D` with
`(m : ℕ∞) ≤ Module.length O D`, one obtains `(m : ℕ∞) ≤ Module.length O X_P` and
`TauCeti.fittingIdeal O X_P 0 ≤ maximalIdeal O ^ m`. -/
public theorem heightOne_localizedModule_length_and_fittingIdeal_of_surjective
    {Λ : Type*} [CommRing Λ] [IsDomain Λ] (hKrull : Ring.IsKrullDomain Λ)
    {P : Ideal Λ} [P.IsPrime] (hP : P.height = 1)
    {X : Type*} [AddCommGroup X] [Module Λ X]
    [Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl X)]
    {D : Type v} [AddCommGroup D] [Module (Localization.AtPrime P) D]
    (pDual : LocalizedModule P.primeCompl X →ₗ[Localization.AtPrime P] D)
    (hpDual : Function.Surjective pDual) {m : ℕ}
    (hm : (m : ℕ∞) ≤ Module.length (Localization.AtPrime P) D) :
    (m : ℕ∞) ≤ Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl X) ∧
      TauCeti.fittingIdeal (Localization.AtPrime P) (LocalizedModule P.primeCompl X) 0 ≤
        maximalIdeal (Localization.AtPrime P) ^ m := by
  let O := Localization.AtPrime P
  have _ : IsDiscreteValuationRing O := isDiscreteValuationRing_atPrime_of_isKrullDomain hKrull hP
  have hlenX : (m : ℕ∞) ≤ Module.length O (LocalizedModule P.primeCompl X) :=
    hm.trans (Module.length_le_of_surjective pDual hpDual)
  exact ⟨hlenX, (fittingIdeal_zero_le_pow_maximalIdeal_iff_le_length m).mpr hlenX⟩

/-- **Single Height-One Prime Block-GMA Lattice Bound over a Krull Domain**:
for a Krull domain `Λ` (`Ring.IsKrullDomain Λ`) and a height-one prime `P ◁ Λ`, setting
`O := Localization.AtPrime P` and `K_O := FractionRing O`, any two-block GMA datum mod
`maximalIdeal O ^ m` extracts a uniformizer `ϖ : O` and a finite `O`-submodule
`M_sub ≤ H¹(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` annihilated by `ϖ^m` with `Fitt_0^O(M_sub) ≤ 𝔪_P^m` and
`m ≤ len_O(M_sub) ≤ len_O((H¹)^∨)`. -/
public theorem iwasawa_heightOne_blockGMA_lattice_bound
    {Λ : Type*} [CommRing Λ] [IsDomain Λ] (hKrull : Ring.IsKrullDomain Λ)
    {P : Ideal Λ} [P.IsPrime] (hP : P.height = 1)
    {m : ℕ} {T K G : Type*} [CommRing T] [Algebra (Localization.AtPrime P) T]
    [CommRing K] [Algebra T K] (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] [FaithfulSMul T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[Localization.AtPrime P]
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m))
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (Localization.AtPrime P))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (Localization.AtPrime P))
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField (Localization.AtPrime P))}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField (Localization.AtPrime P))}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g :
          Matrix d₁ d₁ (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g :
          Matrix d₂ d₂ (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField (Localization.AtPrime P))) p q =
        residue (Localization.AtPrime P) ((ρ₁ g : Matrix d₁ d₁ (Localization.AtPrime P)) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField (Localization.AtPrime P))) p q =
        residue (Localization.AtPrime P) ((ρ₂ g : Matrix d₂ d₂ (Localization.AtPrime P)) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    let O := Localization.AtPrime P
    let K_O := FractionRing O
    ∃ (ϖ : O) (_ : Irreducible ϖ)
      (M_sub : Submodule O
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))))
      (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0) ∧
      (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  let O := Localization.AtPrime P
  let K_O := FractionRing O
  have _ : IsDiscreteValuationRing O := isDiscreteValuationRing_atPrime_of_isKrullDomain hKrull hP
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨M_sub, hfin, hfit, hlen, htor, hpont⟩ :=
    blockGMA_eisenstein_finite_lattice (K_O := K_O) hϖ hinj hI π ρ hsurj ρ₁ ρ₂
      hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  exact ⟨ϖ, hϖ, M_sub, hfin, hfit, hlen, htor, hpont⟩

/-- **Single Height-One Prime Multi-Block GMA Lattice Bound over a Krull Domain**:
multi-block counterpart to `iwasawa_heightOne_blockGMA_lattice_bound`. -/
public theorem iwasawa_heightOne_multiBlockGMA_lattice_bound
    {Λ : Type*} [CommRing Λ] [IsDomain Λ] (hKrull : Ring.IsKrullDomain Λ)
    {P : Ideal Λ} [P.IsPrime] (hP : P.height = 1)
    {m : ℕ} {T K G : Type*} [CommRing T] [Algebra (Localization.AtPrime P) T]
    [CommRing K] [Algebra T K] (hinj : Function.Injective (algebraMap T K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    {Aij : ι → ι → Submodule T K}
    {hdiag : ∀ k, Aij k k = LinearMap.range (Algebra.linearMap T K)}
    {hmul : ∀ a b c, Aij a b * Aij b c ≤ Aij a c}
    {i j : ι} (hij : i ≠ j) [Nonempty (d i)] [Nonempty (d j)]
    [Module.Finite T (Aij i j ⧸ compositeSubmodule Aij i j)]
    [FaithfulSMul T (Aij i j ⧸ compositeSubmodule Aij i j)]
    {I : Ideal T} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I)
    (π : (T ⧸ I) →ₐ[Localization.AtPrime P]
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m))
    [Group G] (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup (d i) (Localization.AtPrime P))
    (ρ₂ : G →* Matrix.GeneralLinearGroup (d j) (Localization.AtPrime P))
    {ρbar₁ : G →* Matrix.GeneralLinearGroup (d i) (ResidueField (Localization.AtPrime P))}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup (d j) (ResidueField (Localization.AtPrime P))}
    (hdiag₁ : ∀ (g : G) (p q : d i),
      π (multiBlockGMADiagMod hinj i hIi (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix (d i) (d i)
          (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d j),
      π (multiBlockGMADiagMod hinj j hIj (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix (d j) (d j)
          (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d i),
      (ρbar₁ g : Matrix (d i) (d i) (ResidueField (Localization.AtPrime P))) p q =
        residue (Localization.AtPrime P) ((ρ₁ g : Matrix (d i) (d i) (Localization.AtPrime P)) p q))
    (hcompat₂ : ∀ (g : G) (p q : d j),
      (ρbar₂ g : Matrix (d j) (d j) (ResidueField (Localization.AtPrime P))) p q =
        residue (Localization.AtPrime P) ((ρ₂ g : Matrix (d j) (d j) (Localization.AtPrime P)) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    let O := Localization.AtPrime P
    let K_O := FractionRing O
    ∃ (ϖ : O) (_ : Irreducible ϖ)
      (M_sub : Submodule O
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))))
      (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0) ∧
      (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  let O := Localization.AtPrime P
  let K_O := FractionRing O
  have _ : IsDiscreteValuationRing O := isDiscreteValuationRing_atPrime_of_isKrullDomain hKrull hP
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨M_sub, hfin, hfit, hlen, htor, hpont⟩ :=
    multiBlockGMA_eisenstein_finite_lattice (K_O := K_O) hϖ hinj hij hIi hIj π ρ hsurj ρ₁ ρ₂
      hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  exact ⟨ϖ, hϖ, M_sub, hfin, hfit, hlen, htor, hpont⟩

end HeightOneGMALattice

/-! ### 2. Global characteristic-ideal and Fitting-ideal divisibility -/

section GlobalCharIdeal

/-- **Iwasawa Characteristic-Ideal Divisibility via Block GMAs**:
over a Noetherian UFD `Λ`, if at every height-one prime `𝔭` containing `f ≠ 0` a two-block GMA
over a `Λ_𝔭`-algebra `T` gives a mod-`𝔪_𝔭^m` congruence (`m = (heightOneOrder 𝔭.asIdeal f).toNat`)
and `X_𝔭` surjects `Λ_𝔭`-linearly onto `PontryaginDual H¹(G, Ad(ρ₁, ρ₂; K_O ⧸ O))`, then
`charIdeal Λ X ≤ Ideal.span {f}` and `TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f}`. -/
public theorem iwasawa_charIdeal_le_of_heightOne_blockGMA {Λ X : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {f : Λ} (hf : f ≠ 0)
    (hgma : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 → f ∈ 𝔭.asIdeal →
      let O := Localization.AtPrime 𝔭.asIdeal
      let K_O := FractionRing O
      let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat
      ∃ (T K G : Type u) (_ : CommRing T) (_ : Algebra O T) (_ : CommRing K) (_ : Algebra T K)
        (hinj : Function.Injective (algebraMap T K)) (_ : Group G)
        (d₁ d₂ : Type u) (_ : Fintype d₁) (_ : Fintype d₂)
        (_ : DecidableEq d₁) (_ : DecidableEq d₂) (_ : Nonempty d₁) (_ : Nonempty d₂)
        (B C : Submodule T K) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K))
        (_ : Module.Finite T B) (_ : FaithfulSMul T B)
        (I : Ideal T) (hI : reducibilityIdeal B C ≤ I)
        (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
        (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
        (_ : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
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
        (pDual : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[O]
          AddCommGroup.PontryaginDual (NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))),
        Function.Surjective pDual) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {f} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f} := by
  refine charIdeal_and_fittingIdeal_zero_le_span_of_forall_heightOne_surjective
    hX hf fun 𝔭 h𝔭 hmem _ ϖ hϖ ↦ ?_
  obtain ⟨T, K, G, _, _, _, _, hinj, _, d₁, d₂, _, _, _, _, _, _, B, C, hBC, _, _,
    I, hI, π, ρ, hsurj, ρ₁, ρ₂, ρbar₁, ρbar₂, hdiag₁, hdiag₂, hcompat₁, hcompat₂,
    hirr₁, hirr₂, hne, pDual, hpDual⟩ := hgma 𝔭 h𝔭 hmem
  exact ⟨_, inferInstance, inferInstance, pDual, hpDual,
    blockGMA_eisenstein_pontryagin_length (K_O := FractionRing (Localization.AtPrime 𝔭.asIdeal))
      hϖ hinj hI π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne⟩

/-- **Iwasawa Characteristic-Ideal Divisibility via Multi-Block GMAs**:
multi-block counterpart to `iwasawa_charIdeal_le_of_heightOne_blockGMA`. -/
public theorem iwasawa_charIdeal_le_of_heightOne_multiBlockGMA {Λ X : Type*} [CommRing Λ]
    [IsDomain Λ] [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {f : Λ} (hf : f ≠ 0)
    (hgma : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 → f ∈ 𝔭.asIdeal →
      let O := Localization.AtPrime 𝔭.asIdeal
      let K_O := FractionRing O
      let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat
      ∃ (T K G : Type u) (_ : CommRing T) (_ : Algebra O T) (_ : CommRing K) (_ : Algebra T K)
        (hinj : Function.Injective (algebraMap T K)) (_ : Group G)
        (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι)
        (d : ι → Type u) (_ : ∀ k, Fintype (d k)) (_ : ∀ k, DecidableEq (d k))
        (Aij : ι → ι → Submodule T K)
        (hdiag : ∀ k, Aij k k = LinearMap.range (Algebra.linearMap T K))
        (hmul : ∀ a b c, Aij a b * Aij b c ≤ Aij a c)
        (i j : ι) (_ : i ≠ j) (_ : Nonempty (d i)) (_ : Nonempty (d j))
        (_ : Module.Finite T (Aij i j ⧸ compositeSubmodule Aij i j))
        (_ : FaithfulSMul T (Aij i j ⧸ compositeSubmodule Aij i j))
        (I : Ideal T) (hIi : blockReducibilityIdeal Aij i ≤ I)
        (hIj : blockReducibilityIdeal Aij j ≤ I)
        (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
        (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
        (_ : Function.Surjective (MonoidAlgebra.lift T (multiBlockGMA d Aij hdiag hmul) G
          ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
        (ρ₁ : G →* Matrix.GeneralLinearGroup (d i) O)
        (ρ₂ : G →* Matrix.GeneralLinearGroup (d j) O)
        (ρbar₁ : G →* Matrix.GeneralLinearGroup (d i) (ResidueField O))
        (ρbar₂ : G →* Matrix.GeneralLinearGroup (d j) (ResidueField O))
        (_ : ∀ (g : G) (p q : d i),
          π (multiBlockGMADiagMod hinj i hIi (ρ g).1 p q) =
            (dvrModRep m ρ₁ g : Matrix (d i) (d i) (O ⧸ maximalIdeal O ^ m)) p q)
        (_ : ∀ (g : G) (p q : d j),
          π (multiBlockGMADiagMod hinj j hIj (ρ g).1 p q) =
            (dvrModRep m ρ₂ g : Matrix (d j) (d j) (O ⧸ maximalIdeal O ^ m)) p q)
        (_ : ∀ (g : G) (p q : d i),
          (ρbar₁ g : Matrix (d i) (d i) (ResidueField O)) p q =
            residue O ((ρ₁ g : Matrix (d i) (d i) O) p q))
        (_ : ∀ (g : G) (p q : d j),
          (ρbar₂ g : Matrix (d j) (d j) (ResidueField O)) p q =
            residue O ((ρ₂ g : Matrix (d j) (d j) O) p q))
        (_ : (ofMatrixGL ρbar₁).IsIrreducible)
        (_ : (ofMatrixGL ρbar₂).IsIrreducible)
        (_ : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
        (pDual : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[O]
          AddCommGroup.PontryaginDual (NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))),
        Function.Surjective pDual) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {f} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f} := by
  refine charIdeal_and_fittingIdeal_zero_le_span_of_forall_heightOne_surjective
    hX hf fun 𝔭 h𝔭 hmem _ ϖ hϖ ↦ ?_
  obtain ⟨T, K, G, _, _, _, _, hinj, _, ι, _, _, d, _, _, Aij, hdiag, hmul, i, j, hij,
    _, _, _, _, I, hIi, hIj, π, ρ, hsurj, ρ₁, ρ₂, ρbar₁, ρbar₂, hdiag₁, hdiag₂,
    hcompat₁, hcompat₂, hirr₁, hirr₂, hne, pDual, hpDual⟩ := hgma 𝔭 h𝔭 hmem
  obtain ⟨_, _, _, _, _, hpont⟩ :=
    multiBlockGMA_eisenstein_finite_lattice
      (K_O := FractionRing (Localization.AtPrime 𝔭.asIdeal))
      hϖ hinj hij hIi hIj π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  exact ⟨_, inferInstance, inferInstance, pDual, hpDual, hpont⟩

end GlobalCharIdeal

end PaperLib.GaloisDeformation
