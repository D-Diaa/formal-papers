module

public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
public import PaperLib.NumberTheory.Iwasawa.ShafarevichDuality
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist

import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.ShafarevichEnlargementInvariance
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.LocalField.Tame.Quotient
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

/-!
# Base-Universe Descent and Tame Inertia Control for Étale Tate-Twist Cohomology

For an algebraic number field $F$, a prime $\ell$, and finite sets of height-one prime ideals of
$\mathcal{O}_F$ containing $S_\ell(F)$, this module establishes two foundational reductions for
étale Tate-twist Galois cohomology under standard Lean axioms:

1. **Uniform base-universe model (`exists_shrink_locus`, `exists_shrink_outside`)**: constructs for
   every `F : Type u` a single prime-independent base-universe number field `F₀ : Type` preserving
   degree `[F : ℚ]`, discriminant `NumberField.discr`, Voronoi envelope `nfCellBound`, and all
   minimal-locus groups $H^2_{\mathrm{cont}}(G_{F, S_\ell}, \mathbb{Z}_\ell(i))$ across all primes
   $\ell$ and integer weights $i \in \mathbb{Z}$, together with base-universe descent for arbitrary
   finite prime sets $S \supseteq S_\ell(F)$.
2. **Local tame-inertia $H^1$ enlargement (`card_enlargeFirst_le`, `rat_enlargeFirst_empty`)**:
   bounds the cardinality growth of
   $H^1_{\mathrm{cont}}(G_{E, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(i))$ under adjoining tame finite
   places $v \notin S_\ell(E)$ for weights $i \ge 2$ uniformly across all torsion levels
   $n \in \mathbb{N}$, via pro-$p$ wild-inertia vanishing, procyclic tame inertia generation, and
   the Iwasawa Frobenius conjugation relation.

## Main declarations

* `NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl.exists_shrink_locus`
* `NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl.exists_shrink_outside`
* `NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl.card_enlargeFirst_le`
* `NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl.rat_enlargeFirst_empty`
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open TauCeti TauCeti.ContCohomology ValuativeRel
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open scoped AdicCompletionExtension BigOperators PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer NumberField
open scoped Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

/-- Scoped primality instance for $\ell = 3$. -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

universe u

/-! ### 1. Base-Universe Number-Field Model and Cohomology Transport -/

section ShrinkTransport

private def padicTwistGaloisEquiv {ℓ : ℕ} [Fact ℓ.Prime]
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (eG : G₀ ≃ₜ* G) (χ₀ : G₀ →ₜ* ℤ_[ℓ]ˣ) (χ : G →ₜ* ℤ_[ℓ]ˣ)
    (hχ : ∀ g₀ : G₀, χ (eG g₀) = χ₀ g₀) (i : ℤ) :
    H2 G₀ (PadicTateTwist χ₀ i) ≃+ H2 G (PadicTateTwist χ i) :=
  let eCoeff : PadicTateTwist χ₀ i ≃+ PadicTateTwist χ i :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous eCoeff :=
    (PadicTateTwist.isInducing_val χ i).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ₀ i).continuous
  have hcont_symm : Continuous eCoeff.symm :=
    (PadicTateTwist.isInducing_val χ₀ i).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ i).continuous
  explicitMap2Equiv G₀ (PadicTateTwist χ₀ i) G (PadicTateTwist χ i) eG.symm eCoeff
    hcont hcont_symm (fun g x ↦ PadicTateTwist.ext <| by
      change (⟨(eG.symm g • x).val⟩ : PadicTateTwist χ i).val =
        (g • (⟨x.val⟩ : PadicTateTwist χ i)).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, ← hχ (eG.symm g),
        eG.apply_symm_apply])

private theorem algClosure_equiv_of_ringEquiv {K : Type*} {L : Type*} [Field K] [Field L]
    (eF : K ≃+* L) :
    ∃ eBar : AlgebraicClosure K ≃+* AlgebraicClosure L,
      ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (eF c) := by
  have aux : ∀ [Algebra K L], Function.Surjective (algebraMap K L) →
      (∀ c : K, algebraMap K L c = eF c) →
      ∃ eBar : AlgebraicClosure K ≃+* AlgebraicClosure L,
        ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
          algebraMap L (AlgebraicClosure L) (eF c) := fun hsurj hc ↦ by
    have instAlgKL : Algebra.IsAlgebraic K L :=
      ⟨fun y ↦ by
        obtain ⟨c, rfl⟩ := hsurj y
        exact isAlgebraic_algebraMap c⟩
    have instAlgBar : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
      Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
    have instClos : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
    let eAlg : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
      IsAlgClosure.equiv K (AlgebraicClosure K) (AlgebraicClosure L)
    refine ⟨eAlg.toRingEquiv, fun c ↦ ?_⟩
    exact (eAlg.commutes c).trans
      ((IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) c).trans
        (congrArg (algebraMap L (AlgebraicClosure L)) (hc c)))
  let algKL : Algebra K L := eF.toRingHom.toAlgebra
  exact @aux algKL eF.surjective fun _ ↦ rfl

private theorem unramifiedMaxField_eq_etaleSelmer (K : Type*) [Field K]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    unramifiedOutsideMaximalField K S = EtaleSelmer.maximalUnramifiedField K S :=
  (Iwasawa.unramifiedOutsideMaximalField_def K S).trans
    (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup K S).symm

/-- **Uniform base-universe model (`Type u → Type`)**: every number field `F : Type u` admits a
single base-universe number field `F₀ : Type` preserving degree `[F : ℚ]`, discriminant, Voronoi
envelope `nfCellBound`, and degree-two étale Tate-twist cohomology at `primesAboveSet` across all
primes `ℓ` and integer weights `i : ℤ` simultaneously. -/
theorem exists_shrink_locus (F : Type u) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      Module.finrank ℚ F₀ = Module.finrank ℚ F ∧
      NumberField.discr F₀ = NumberField.discr F ∧
      (∀ (C₀ : ℝ) (B₀ N : ℕ), nfCellBound F₀ C₀ B₀ N = nfCellBound F C₀ B₀ N) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ),
        Nonempty
          (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl) i) ≃+
          H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i)) := by
  have _ : Small.{0} F := small_of_injective (Module.finBasis ℚ F).repr.injective
  let F₀ : Type := Shrink.{0} F
  let eFAlg : F₀ ≃ₐ[ℚ] F := Shrink.algEquiv ℚ F
  let eF : F₀ ≃+* F := eFAlg.toRingEquiv
  have _ : FiniteDimensional ℚ F₀ := Module.Finite.equiv eFAlg.symm.toLinearEquiv
  have _ : CharZero F₀ :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := F) <| by
      rw [← map_natCast eF.toRingHom a, ← map_natCast eF.toRingHom b, hab]⟩
  have instNF₀ : NumberField F₀ := {}
  have hdeg : Module.finrank ℚ F₀ = Module.finrank ℚ F := eFAlg.toLinearEquiv.finrank_eq
  have hdiscr : NumberField.discr F₀ = NumberField.discr F :=
    NumberField.discr_eq_discr_of_algEquiv F₀ eFAlg
  have hbound : ∀ (C₀ : ℝ) (B₀ N : ℕ), nfCellBound F₀ C₀ B₀ N = nfCellBound F C₀ B₀ N :=
    fun C₀ B₀ N ↦ by simp only [nfCellBound_eq, hdeg, hdiscr]
  obtain ⟨eBar, heBar⟩ := algClosure_equiv_of_ringEquiv eF
  have heBar_symm : ∀ c : F, eBar.symm (algebraMap F (AlgebraicClosure F) c) =
      algebraMap F₀ (AlgebraicClosure F₀) (eF.symm c) := fun c ↦
    eBar.injective (by rw [eBar.apply_symm_apply, heBar, eF.apply_symm_apply])
  refine ⟨F₀, inferInstance, instNF₀, hdeg, hdiscr, hbound, fun ℓ _ i ↦ ?_⟩
  let S₀ := primesAboveSet F₀ ℓ
  let S := primesAboveSet F ℓ
  have hS_fwd : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀ := fun v ↦ by
    simp only [S, S₀, mem_primesAboveSet_iff]
    change (ℓ : 𝓞 F) ∈ v.asIdeal ↔
      (RingOfIntegers.mapRingEquiv eF) (ℓ : 𝓞 F₀) ∈ v.asIdeal
    rw [map_natCast]
  have hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S :=
    fun v₀ ↦ by
      simp only [S, S₀, mem_primesAboveSet_iff]
      change (ℓ : 𝓞 F₀) ∈ v₀.asIdeal ↔
        (RingOfIntegers.mapRingEquiv eF.symm) (ℓ : 𝓞 F) ∈ v₀.asIdeal
      rw [map_natCast]
  let eClos : ↥(unramifiedOutsideMaximalField F₀ S₀) ≃+* ↥(unramifiedOutsideMaximalField F S) :=
    { toFun := fun z ↦ ⟨eBar z.1, mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd z.2⟩
      invFun := fun y ↦ ⟨eBar.symm y.1,
        mem_unramifiedOutside_ringEquiv eF.symm eBar.symm heBar_symm hS_bwd y.2⟩
      left_inv := fun z ↦ Subtype.ext (eBar.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eBar.apply_symm_apply y.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_mul z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_add z₁.1 z₂.1) }
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let G := unramifiedOutsideGaloisGroup F S
  let mulEq : G₀ ≃* G :=
    { toFun := fun g₀ ↦
        { eClos.symm.trans (g₀.toRingEquiv.trans eClos) with
          commutes' := fun c ↦ Subtype.ext <| by
            change eBar (g₀ ⟨eBar.symm (algebraMap F (AlgebraicClosure F) c), _⟩).1 = _
            have hc0 : (⟨eBar.symm (algebraMap F (AlgebraicClosure F) c),
                mem_unramifiedOutside_ringEquiv eF.symm eBar.symm heBar_symm hS_bwd
                  ((unramifiedOutsideMaximalField F S).algebraMap_mem c)⟩ :
                ↥(unramifiedOutsideMaximalField F₀ S₀)) =
                algebraMap F₀ _ (eF.symm c) := Subtype.ext (heBar_symm c)
            rw [hc0, g₀.commutes (eF.symm c)]
            exact (heBar (eF.symm c)).trans (congrArg _ (eF.apply_symm_apply c)) }
      invFun := fun g ↦
        { eClos.trans (g.toRingEquiv.trans eClos.symm) with
          commutes' := fun c₀ ↦ Subtype.ext <| by
            change eBar.symm (g ⟨eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀), _⟩).1 = _
            have hc : (⟨eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀),
                mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd
                  ((unramifiedOutsideMaximalField F₀ S₀).algebraMap_mem c₀)⟩ :
                ↥(unramifiedOutsideMaximalField F S)) =
                algebraMap F _ (eF c₀) := Subtype.ext (heBar c₀)
            rw [hc, g.commutes (eF c₀)]
            exact (heBar_symm (eF c₀)).trans (congrArg _ (eF.symm_apply_apply c₀)) }
      left_inv := fun g₀ ↦ AlgEquiv.ext fun z ↦ Subtype.ext <| by
        change eBar.symm (eBar (g₀ ⟨eBar.symm (eBar z.1), _⟩).1) = (g₀ z).1
        rw [eBar.symm_apply_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ (g₀ u).1)
          (Subtype.ext (eBar.symm_apply_apply z.1))
      right_inv := fun g ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (eBar.symm (g ⟨eBar (eBar.symm y.1), _⟩).1) = (g y).1
        rw [eBar.apply_symm_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F S) ↦ (g u).1)
          (Subtype.ext (eBar.apply_symm_apply y.1))
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (g₁ (g₂ ⟨eBar.symm y.1, _⟩)).1 =
          eBar (g₁ ⟨eBar.symm (eBar (g₂ ⟨eBar.symm y.1, _⟩).1), _⟩).1
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ eBar (g₁ u).1)
          (Subtype.ext (eBar.symm_apply_apply _).symm) }
  have hcont : Continuous mulEq := by
    refine continuous_of_continuousAt_one mulEq.toMonoidHom
      (continuousAt_def.mpr fun N hN ↦ ?_)
    rw [map_one, krullTopology_mem_nhds_one_iff] at hN
    obtain ⟨M_sub, hM_fin, hMN⟩ := hN
    let _ := hM_fin
    have _ : FiniteDimensional ℚ M_sub := Module.Finite.trans F M_sub
    let bQ := Module.finBasis ℚ M_sub
    let t : Set M_sub := Set.range bQ
    have ht_fin : t.Finite := Set.finite_range bQ
    rw [krullTopology_mem_nhds_one_iff]
    let t₀ : Set ↥(unramifiedOutsideMaximalField F₀ S₀) :=
      (fun x : M_sub ↦ eClos.symm (x : ↥(unramifiedOutsideMaximalField F S))) '' t
    have _ : Finite t₀ := (ht_fin.image _).to_subtype
    refine ⟨IntermediateField.adjoin F₀ t₀,
      IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y,
      fun g₀ hg₀ ↦ hMN fun y ↦ ?_⟩
    have hfix_t : ∀ x ∈ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x := fun x hx ↦ by
      have hg₀x : g₀ (eClos.symm x) = eClos.symm x :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg₀ _
          (IntermediateField.subset_adjoin F₀ t₀ ⟨x, hx, rfl⟩)
      change eClos (g₀ (eClos.symm x)) = x
      rw [hg₀x, eClos.apply_symm_apply]
    have hy_alg : y ∈ Algebra.adjoin ℚ t :=
      (Submodule.span_le (p := (Algebra.adjoin ℚ t).toSubmodule)).mpr
        Algebra.subset_adjoin (bQ.mem_span y)
    have hy_fix :
        ∀ x ∈ Algebra.adjoin ℚ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x :=
      fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem b hb => exact hfix_t b hb
        | algebraMap q =>
          change mulEq g₀
            (algebraMap F ↥(unramifiedOutsideMaximalField F S) (algebraMap ℚ F q)) = _
          exact (mulEq g₀).commutes _
        | add a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) + b) = a + b
          rw [map_add, ha, hb]
        | mul a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) * b) = a * b
          rw [map_mul, ha, hb]
    exact hy_fix y hy_alg
  have _ : T2Space G := krullTopology_t2
  let eG : G₀ ≃ₜ* G :=
    { toMulEquiv := mulEq
      continuous_toFun := hcont
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv) hcont).symm.continuous }
  have hχ_eq : ∀ g₀ : G₀,
      unramifiedOutsideCyclotomicChar ℓ F S Set.Subset.rfl (eG g₀) =
        unramifiedOutsideCyclotomicChar ℓ F₀ S₀ Set.Subset.rfl g₀ := fun g₀ ↦ by
    obtain ⟨σ₀, rfl⟩ := surjective_unramifiedOutsideMk F₀ S₀ g₀
    let σ₀G : Gal(AlgebraicClosure F₀/F₀) := σ₀
    let σG : Gal(AlgebraicClosure F/F) :=
      { eBar.symm.trans (σ₀G.toRingEquiv.trans eBar) with
        commutes' := fun c ↦ by
          change eBar (σ₀G (eBar.symm (algebraMap F (AlgebraicClosure F) c))) = _
          rw [heBar_symm c, σ₀G.commutes (eF.symm c), heBar, eF.apply_symm_apply] }
    let σ : Field.absoluteGaloisGroup F := σG
    have hmk : unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀) := by
      ext y
      have h1 : ((unramifiedOutsideMk F S σ y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F) = σG y.1 := by
        rw [unramifiedOutsideMk_apply]
        exact σG.restrictNormal_commutes _ y
      have h2 : eBar ((unramifiedOutsideMk F₀ S₀ σ₀ (eClos.symm y) :
          ↥(unramifiedOutsideMaximalField F₀ S₀)) : AlgebraicClosure F₀) =
          eBar (σ₀G (eBar.symm y.1)) := by
        rw [unramifiedOutsideMk_apply]
        exact congrArg eBar (σ₀G.restrictNormal_commutes _ (eClos.symm y))
      exact h1.trans h2.symm
    rw [← hmk, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk,
      localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
    apply Units.ext
    refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ZMod.val_injective (ℓ ^ 0)
        ((Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt _)).trans
          (Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt _)).symm)
    · have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
      have _ : NeZero (ℓ ^ n) := ⟨hln_ne⟩
      obtain ⟨ζ₀, hζ₀⟩ :=
        HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F₀) (ℓ ^ n)
      have hζF : IsPrimitiveRoot (eBar ζ₀) (ℓ ^ n) := hζ₀.map_of_injective eBar.injective
      let c₀ := ((cyclotomicCharacter (AlgebraicClosure F₀) ℓ
        σ₀G.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
      let cF := ((cyclotomicCharacter (AlgebraicClosure F) ℓ
        σG.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
      have hs₀ := cyclotomicCharacter.spec ℓ σ₀G.toRingEquiv ζ₀ hζ₀.pow_eq_one
      have hsF := cyclotomicCharacter.spec ℓ σG.toRingEquiv (eBar ζ₀) hζF.pow_eq_one
      have hact : σG.toRingEquiv (eBar ζ₀) = eBar (σ₀G.toRingEquiv ζ₀) := by
        change eBar (σ₀G (eBar.symm (eBar ζ₀))) = _
        rw [eBar.symm_apply_apply]
        rfl
      have hpow : (eBar ζ₀) ^ cF.val = (eBar ζ₀) ^ c₀.val := by
        rw [← hsF, hact, hs₀, map_pow]
      exact ZMod.val_injective (ℓ ^ n) (hζF.pow_inj (ZMod.val_lt cF) (ZMod.val_lt c₀) hpow)
  exact ⟨padicTwistGaloisEquiv eG _ _ hχ_eq i⟩

/-- **Base-universe descent for arbitrary finite $S \supseteq S_\ell$**: every `(F, S)` in universe
`u` with `S.Finite` and `primesAboveSet F ℓ ⊆ S` admits a base-universe `(F₀, S₀)` with `S₀.Finite`,
`primesAboveSet F₀ ℓ ⊆ S₀`, and an additive isomorphism on degree-two `PadicTateTwist`
cohomology. -/
theorem exists_shrink_outside {ℓ : ℕ} [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (i : ℤ) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀) (S₀ : Set (HeightOneSpectrum (𝓞 F₀)))
      (_ : S₀.Finite) (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀),
      Nonempty
        (H2 (unramifiedOutsideGaloisGroup F₀ S₀)
          (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) i) ≃+
        H2 (unramifiedOutsideGaloisGroup F S)
          (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i)) := by
  obtain ⟨F₀, instF, instNF, eF, _, S₀, hS₀ℓ, eG, -, hS_bwd, _, -, hχ_eq⟩ :=
    exists_shrink_unramifiedOutsideEquiv F S hSℓ
  have hS₀_fin : S₀.Finite := by
    refine (hSfin.image (comapPlaceOfRingEquiv eF)).subset fun v₀ hv₀ ↦ ?_
    have hvS : comapPlaceOfRingEquiv eF.symm v₀ ∈ S := (hS_bwd v₀).mp hv₀
    refine ⟨comapPlaceOfRingEquiv eF.symm v₀, hvS, HeightOneSpectrum.ext (Ideal.ext fun r₀ ↦ ?_)⟩
    change (RingOfIntegers.mapRingEquiv eF.symm)
      ((RingOfIntegers.mapRingEquiv eF) r₀) ∈ v₀.asIdeal ↔ r₀ ∈ v₀.asIdeal
    have hr : (RingOfIntegers.mapRingEquiv eF.symm) ((RingOfIntegers.mapRingEquiv eF) r₀) = r₀ :=
      RingOfIntegers.ext (eF.symm_apply_apply r₀.1)
    rw [hr]
  exact ⟨F₀, instF, instNF, S₀, hS₀_fin, hS₀ℓ, ⟨padicTwistGaloisEquiv eG _ _ hχ_eq i⟩⟩

end ShrinkTransport

/-! ### 2. Local Tame Inertia Control on $H^1$ Away from $S_\ell$ -/

section TameInertiaBound

private theorem card_zmod_mul_eq_zero_le {m M : ℕ} [NeZero m] (hM : 0 < M) :
    Nat.card (AddMonoidHom.mulLeft (M : ZMod m)).ker ≤ M := by
  let toFin : (AddMonoidHom.mulLeft (M : ZMod m)).ker → Fin M := fun z ↦
    ⟨(M * z.1.val) / m, Nat.div_lt_of_lt_mul <| by
      rw [mul_comm m M]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z.1) hM⟩
  have hinj : Function.Injective toFin := fun z₁ z₂ heq ↦ by
    have hdvd : ∀ z : (AddMonoidHom.mulLeft (M : ZMod m)).ker, m ∣ M * z.1.val := fun z ↦ by
      rw [← ZMod.natCast_eq_zero_iff]
      have hz : (M : ZMod m) * z.1 = 0 := z.2
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
    have hdiv_eq : (M * z₁.1.val) / m = (M * z₂.1.val) / m := congrArg Fin.val heq
    have hmul_eq : M * z₁.1.val = M * z₂.1.val := by
      rw [← Nat.mul_div_cancel' (hdvd z₁), ← Nat.mul_div_cancel' (hdvd z₂), hdiv_eq]
    exact Subtype.ext (ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hM hmul_eq))
  exact (Nat.card_le_card_of_injective toFin hinj).trans (by simp)

private theorem wild_inertia_hom_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ}
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {n : ℕ}
    (f : TauCeti.inertiaSubgroup K →* Multiplicative (ZMod (ℓ ^ n))) (hf : Continuous f)
    {σ : Field.absoluteGaloisGroup K} (hσI : σ ∈ TauCeti.inertiaSubgroup K)
    (hσW : σ ∈ TauCeti.wildInertiaSubgroup K) :
    f ⟨σ, hσI⟩ = 1 := by
  let p : ℕ := ringChar 𝓀[K]
  have _ : CharP 𝓀[K] p := ringChar.charP 𝓀[K]
  have hProP : IsProP p (TauCeti.wildInertiaSubgroup K) := TauCeti.isProP_wildInertiaSubgroup K p
  let inc : TauCeti.wildInertiaSubgroup K →* TauCeti.inertiaSubgroup K :=
    Subgroup.inclusion (TauCeti.wildInertiaSubgroup_le_inertiaSubgroup K)
  have hinc_cont : Continuous inc :=
    continuous_inclusion (TauCeti.wildInertiaSubgroup_le_inertiaSubgroup K)
  let gn := f.comp inc
  have hgn_cont : Continuous gn := hf.comp hinc_cont
  have hker_open : IsOpen (gn.ker : Set (TauCeti.wildInertiaSubgroup K)) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod (ℓ ^ n))))).preimage hgn_cont
  have hp_range : IsPGroup p gn.range := hProP.isPGroup_range gn hker_open
  have hl_amb : IsPGroup ℓ (Multiplicative (ZMod (ℓ ^ n))) :=
    (ZModModule.isPGroup_multiplicative (n := ℓ ^ n) (G := ZMod (ℓ ^ n))).of_pow
  have hl_range : IsPGroup ℓ gn.range := hl_amb.to_subgroup gn.range
  have _ : Subsingleton gn.range := hl_range.subsingleton_of_coprime hp_range hcop
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨gn ⟨σ, hσW⟩, ⟨⟨σ, hσW⟩, rfl⟩⟩ : gn.range) 1)

private theorem local_tame_cocycle_frob_annihilator {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {n i : ℕ}
    (z : Z1 (Field.absoluteGaloisGroup K)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ K) (i : ℤ) n)) :
    (∀ τ : TauCeti.inertiaSubgroup K,
      ((Nat.card 𝓀[K] ^ i - Nat.card 𝓀[K] : ℕ) : ZMod (ℓ ^ n)) * (z.1 τ.1).val = 0) ∧
    ∀ τ₁ τ₂ : TauCeti.inertiaSubgroup K,
      (z.1 (τ₁.1 * τ₂.1)).val = (z.1 τ₁.1).val + (z.1 τ₂.1).val := by
  let χK := continuousLocalCyclotomicCharacter ℓ K
  obtain ⟨hz_cont, hz_coc⟩ := mem_Z1_iff.mp z.2
  have htrivI : ∀ (τ : TauCeti.inertiaSubgroup K)
      (m : ModPowTateTwist χK (i : ℤ) n), τ.1 • m = m := fun τ m ↦ by
    apply ModPowTateTwist.ext
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply]
    have h1 : χK τ.1 = 1 := by
      rw [continuousLocalCyclotomicCharacter_apply]
      exact TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hcop τ.2
    rw [h1, one_zpow, Units.val_one, map_one, one_mul]
  have haddI : ∀ τ₁ τ₂ : TauCeti.inertiaSubgroup K,
      (z.1 (τ₁.1 * τ₂.1)).val = (z.1 τ₁.1).val + (z.1 τ₂.1).val := fun τ₁ τ₂ ↦ by
    have hc := hz_coc τ₁.1 τ₂.1
    rw [htrivI τ₁ (z.1 τ₂.1), add_comm] at hc
    exact congrArg ModPowTateTwist.val hc
  let f : TauCeti.inertiaSubgroup K →* Multiplicative (ZMod (ℓ ^ n)) :=
    { toFun := fun τ ↦ Multiplicative.ofAdd (z.1 τ.1).val
      map_one' := by
        change Multiplicative.ofAdd (z.1 1).val = 1
        rw [map_one_of_mem_Z1 z.2]
        rfl
      map_mul' := fun τ₁ τ₂ ↦ by
        change Multiplicative.ofAdd (z.1 (τ₁.1 * τ₂.1)).val = _
        rw [haddI τ₁ τ₂, ofAdd_add] }
  have hf_cont : Continuous f :=
    continuous_ofAdd.comp
      ((continuous_of_discreteTopology (f := ModPowTateTwist.val)).comp
        (hz_cont.comp continuous_subtype_val))
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift K
  refine ⟨fun τ ↦ ?_, haddI⟩
  let q : ℕ := Nat.card 𝓀[K]
  let τ_conj : TauCeti.inertiaSubgroup K :=
    ⟨φ * τ.1 * φ⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem τ.1 τ.2 φ⟩
  have htame : TauCeti.toTameQuotient K τ_conj.1 = TauCeti.toTameQuotient K (τ.1 ^ q) := by
    change TauCeti.toTameQuotient K (φ * τ.1 * φ⁻¹) = TauCeti.toTameQuotient K (τ.1 ^ q)
    rw [map_mul, map_mul, map_inv, map_pow]
    exact hφ.toTameQuotient_mul_toTameQuotient_mul_inv τ.2
  have hdiff_wild : τ_conj.1 * (τ.1 ^ q)⁻¹ ∈ TauCeti.wildInertiaSubgroup K := by
    rw [← TauCeti.toTameQuotient_eq_one_iff, map_mul, map_inv, htame, mul_inv_cancel]
  have hdiff_in : τ_conj.1 * (τ.1 ^ q)⁻¹ ∈ TauCeti.inertiaSubgroup K :=
    TauCeti.wildInertiaSubgroup_le_inertiaSubgroup K hdiff_wild
  have hw1 := wild_inertia_hom_eq_one hcop f hf_cont hdiff_in hdiff_wild
  have hsub_eq : (⟨τ_conj.1 * (τ.1 ^ q)⁻¹, hdiff_in⟩ : TauCeti.inertiaSubgroup K) =
      τ_conj * (τ ^ q)⁻¹ := Subtype.ext rfl
  rw [hsub_eq, map_mul, map_inv, map_pow] at hw1
  have hf_frob : (z.1 τ_conj.1).val = (q : ZMod (ℓ ^ n)) * (z.1 τ.1).val := by
    have h0 : Multiplicative.toAdd (f τ_conj) - Multiplicative.toAdd ((f τ) ^ q) = 0 := by
      simpa only [toAdd_mul, toAdd_inv, toAdd_one, sub_eq_add_neg] using
        congrArg Multiplicative.toAdd hw1
    rw [toAdd_pow, nsmul_eq_mul] at h0
    exact sub_eq_zero.mp h0
  have hc1 := hz_coc φ τ.1
  have hc2 := hz_coc τ_conj.1 φ
  have hmul_eq : τ_conj.1 * φ = φ * τ.1 := by
    change φ * τ.1 * φ⁻¹ * φ = φ * τ.1
    rw [inv_mul_cancel_right]
  rw [hmul_eq, htrivI τ_conj (z.1 φ), add_comm] at hc2
  have hz_conj : z.1 τ_conj.1 = φ • z.1 τ.1 :=
    add_right_cancel (hc2.symm.trans hc1)
  have hfrob_cyc : ((localCyclotomicCharacter ℓ K φ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (q : ℤ_[ℓ]) :=
    hφ.coe_localCyclotomicCharacter ℓ hcop
  have hφ_smul : (φ • z.1 τ.1).val = ((q ^ i : ℕ) : ZMod (ℓ ^ n)) * (z.1 τ.1).val := by
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, zpow_natCast,
      Units.val_pow_eq_pow_val, continuousLocalCyclotomicCharacter_apply, hfrob_cyc,
      map_pow, map_natCast, Nat.cast_pow]
  have hval_conj : (z.1 τ_conj.1).val = ((q ^ i : ℕ) : ZMod (ℓ ^ n)) * (z.1 τ.1).val :=
    (congrArg ModPowTateTwist.val hz_conj).trans hφ_smul
  rcases eq_or_ne i 0 with rfl | hi0
  · have hq1 : 1 ≤ q := (Finite.one_lt_card (α := 𝓀[K])).le
    rw [pow_zero, Nat.sub_eq_zero_of_le hq1, Nat.cast_zero, zero_mul]
  · have hle : q ≤ q ^ i := Nat.le_self_pow hi0 q
    rw [Nat.cast_sub hle, sub_mul, ← hval_conj, ← hf_frob, sub_self]

private def subextGalEquiv {F : Type u} [Field F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hM : M₁ = M₂) : Gal(↥M₁/F) ≃ₜ* Gal(↥M₂/F) :=
  { toFun := subextResHom hM.symm.le
    invFun := subextResHom hM.le
    left_inv := fun g₁ ↦ by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g₁
      simp only [subextResHom_restrictNormal]
    right_inv := fun g₂ ↦ by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g₂
      simp only [subextResHom_restrictNormal]
    map_mul' := map_mul (subextResHom hM.symm.le)
    continuous_toFun := (subextResHom hM.symm.le).continuous
    continuous_invFun := (subextResHom hM.le).continuous }

private theorem finite_h1_modPow_outside {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSfin : S.Finite) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (r : ℤ) (n : ℕ) :
    Finite (H1 (unramifiedOutsideGaloisGroup E S)
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) r n)) := by
  let Sfin : Finset (HeightOneSpectrum (𝓞 E)) := hSfin.toFinset
  have hcoe : (Sfin : Set (HeightOneSpectrum (𝓞 E))) = S := hSfin.coe_toFinset
  have hSfinℓ : primesAboveSet E ℓ ⊆ (Sfin : Set (HeightOneSpectrum (𝓞 E))) :=
    hcoe.symm ▸ hSℓ
  have hM : unramifiedOutsideMaximalField E S =
      EtaleSelmer.maximalUnramifiedField E (Sfin : Set (HeightOneSpectrum (𝓞 E))) := by
    rw [hcoe]
    exact unramifiedMaxField_eq_etaleSelmer E S
  let eG := subextGalEquiv hM
  let χ₁ := unramifiedOutsideCyclotomicChar ℓ E S hSℓ
  let χ₂ := EtaleSelmer.sRamifiedCyclotomicChar ℓ E
    (Sfin : Set (HeightOneSpectrum (𝓞 E))) hSfinℓ
  have hχ : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup E Sfin,
      χ₁ (eG.symm g₂) = χ₂ g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := EtaleSelmer.surjective_sRamifiedMk E _ g₂
    let σG : Gal(AlgebraicClosure E/E) := σ
    have hs : eG.symm (EtaleSelmer.sRamifiedMk E _ σ) =
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E S) σG := by
      rw [EtaleSelmer.sRamifiedMk_apply]
      exact subextResHom_restrictNormal hM.le σG
    rw [hs, unramifiedOutsideChar_mk, EtaleSelmer.sRamifiedCyclotomicChar_mk]
  let eCoeff : ModPowTateTwist χ₁ r n ≃+ ModPowTateTwist χ₂ r n :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eH1 := explicitMap1Equiv (unramifiedOutsideGaloisGroup E S) _
    (EtaleSelmer.sRamifiedGaloisGroup E Sfin) _ eG.symm eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g₂ x ↦ ModPowTateTwist.ext <| by
      change (eG.symm g₂ • x).val = (g₂ • (⟨x.val⟩ : ModPowTateTwist χ₂ r n)).val
      rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
        charPow_apply, charPow_apply, hχ g₂])
  have _ : Finite (H1 (EtaleSelmer.sRamifiedGaloisGroup E Sfin)
      (ModPowTateTwist χ₂ r n)) :=
    EtaleSelmer.finite_h1_modPowTateTwist_unramifiedOutside ℓ E Sfin hSfinℓ r n
  exact Finite.of_equiv _ eH1.symm.toEquiv

private theorem local_inertia_vanish_of_gen {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {n i : ℕ}
    (τ₀ : TauCeti.inertiaSubgroup K)
    (hτ₀ : (Subgroup.zpowers (TauCeti.inertiaTameCharacter K τ₀)).topologicalClosure = ⊤)
    (z : Z1 (Field.absoluteGaloisGroup K)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ K) (i : ℤ) n))
    (hz₀ : (z.1 τ₀.1).val = 0)
    (τ : TauCeti.inertiaSubgroup K) :
    (z.1 τ.1).val = 0 := by
  let GK := Field.absoluteGaloisGroup K
  let χK := continuousLocalCyclotomicCharacter ℓ K
  let AK := ModPowTateTwist χK (i : ℤ) n
  obtain ⟨hz_cont, hz_coc⟩ := mem_Z1_iff.mp z.2
  obtain ⟨_, haddI⟩ := local_tame_cocycle_frob_annihilator hcop z
  let f : TauCeti.inertiaSubgroup K →* Multiplicative (ZMod (ℓ ^ n)) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (z.1 u.1).val
      map_one' := by
        change Multiplicative.ofAdd (z.1 1).val = 1
        rw [map_one_of_mem_Z1 z.2]
        rfl
      map_mul' := fun u₁ u₂ ↦ by
        change Multiplicative.ofAdd (z.1 (u₁.1 * u₂.1)).val = _
        rw [haddI u₁ u₂, ofAdd_add] }
  have hf_cont : Continuous f :=
    continuous_ofAdd.comp
      ((continuous_of_discreteTopology (f := ModPowTateTwist.val)).comp
        (hz_cont.comp continuous_subtype_val))
  have htrivI : ∀ (u : TauCeti.inertiaSubgroup K) (m : AK), u.1 • m = m := fun u m ↦ by
    apply ModPowTateTwist.ext
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply]
    have h1 : χK u.1 = 1 := by
      rw [continuousLocalCyclotomicCharacter_apply]
      exact TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hcop u.2
    rw [h1, one_zpow, Units.val_one, map_one, one_mul]
  let ZSub : Subgroup GK :=
    { carrier := {g : GK | g • (⟨1⟩ : AK) = ⟨1⟩ ∧ z.1 g = 0}
      one_mem' := ⟨one_smul GK _, map_one_of_mem_Z1 z.2⟩
      mul_mem' := fun {g₁ g₂} ⟨h₁s, h₁z⟩ ⟨h₂s, h₂z⟩ ↦
        ⟨by rw [mul_smul, h₂s, h₁s],
         by rw [hz_coc g₁ g₂, h₁z, h₂z, smul_zero, add_zero]⟩
      inv_mem' := fun {g} ⟨hs, hz⟩ ↦
        ⟨by
          have h := congrArg (g⁻¹ • ·) hs
          rwa [inv_smul_smul, eq_comm] at h,
         by
          have h1 := hz_coc g⁻¹ g
          rw [inv_mul_cancel, map_one_of_mem_Z1 z.2, hz, smul_zero, zero_add] at h1
          exact h1.symm⟩ }
  have hclosed : IsClosed (ZSub : Set GK) :=
    ((isClosed_discrete ({(⟨1⟩ : AK)} : Set AK)).preimage
      (continuous_id.smul continuous_const)).inter
      ((isClosed_discrete ({(0 : AK)} : Set AK)).preimage hz_cont)
  have hsub_top : TauCeti.inertiaSubgroup K ≤
      (Subgroup.zpowers τ₀.1 ⊔ TauCeti.wildInertiaSubgroup K).topologicalClosure := by
    rw [TauCeti.topologicalClosure_zpowers_sup_wildInertiaSubgroup hτ₀]
  have hle_Z : (Subgroup.zpowers τ₀.1 ⊔ TauCeti.wildInertiaSubgroup K).topologicalClosure ≤ ZSub :=
    Subgroup.topologicalClosure_minimal _
      (sup_le
        (Subgroup.zpowers_le.mpr ⟨htrivI τ₀ _, ModPowTateTwist.ext hz₀⟩)
        fun σ hσ ↦ by
          have hσI : σ ∈ TauCeti.inertiaSubgroup K :=
            TauCeti.wildInertiaSubgroup_le_inertiaSubgroup K hσ
          have hw1 := wild_inertia_hom_eq_one hcop f hf_cont hσI hσ
          exact ⟨htrivI ⟨σ, hσI⟩ _, ModPowTateTwist.ext (Multiplicative.toAdd.injective hw1)⟩)
      hclosed
  exact congrArg ModPowTateTwist.val (hle_Z (hsub_top τ.2)).2

private theorem inertia_mk_eq_one {E : Type} [Field E] [NumberField E]
    {U : Set (HeightOneSpectrum (𝓞 E))} {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ U)
    {τ : Field.absoluteGaloisGroup (v.adicCompletion E)}
    (hτ : τ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E)) :
    unramifiedOutsideMk E U
      (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ) = 1 := by
  have hEq := unramifiedMaxField_eq_etaleSelmer E U
  apply (subextGalEquiv hEq).injective
  rw [map_one]
  let σG : Gal(AlgebraicClosure E/E) :=
    Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ
  have hs : subextGalEquiv hEq
      (unramifiedOutsideMk E U
        (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ)) =
      EtaleSelmer.sRamifiedMk E U
        (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ) := by
    rw [unramifiedOutsideMk_apply, EtaleSelmer.sRamifiedMk_apply]
    exact subextResHom_restrictNormal hEq.symm.le σG
  rw [hs]
  exact EtaleSelmer.unramifiedOutsideMk_map_inertia_eq_one hv hτ

private theorem ker_zero_of_tame_inertia_vanish {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {S₁ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ : primesAboveSet E ℓ ⊆ S₁)
    (D : Finset (HeightOneSpectrum (𝓞 E)))
    {i n : ℕ}
    (hle_M : unramifiedOutsideMaximalField E S₁ ≤
      unramifiedOutsideMaximalField E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))))
    (c : Z1 (unramifiedOutsideGaloisGroup E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E))))
          (hS₁.trans Set.subset_union_left)) (i : ℤ) n))
    (hc_inertia : ∀ (v : D) (τ : TauCeti.inertiaSubgroup (v.1.adicCompletion E)),
      c.1 (unramifiedOutsideMk E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E))))
        (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) τ.1)) = 0) :
    ∀ k : unramifiedOutsideGaloisGroup E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))),
      subextResHom hle_M k = 1 → c.1 k = 0 := by
  let S₂ : Set (HeightOneSpectrum (𝓞 E)) := S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))
  let G₂ := unramifiedOutsideGaloisGroup E S₂
  let χ₁ := unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁
  let χ₂ := unramifiedOutsideCyclotomicChar ℓ E S₂ (hS₁.trans Set.subset_union_left)
  let A₂ := ModPowTateTwist χ₂ (i : ℤ) n
  let π : G₂ →ₜ* unramifiedOutsideGaloisGroup E S₁ := subextResHom hle_M
  have hπ_mk : ∀ σ : Field.absoluteGaloisGroup E,
      π (unramifiedOutsideMk E S₂ σ) = unramifiedOutsideMk E S₁ σ := fun σ ↦ by
    rw [unramifiedOutsideMk_apply, unramifiedOutsideMk_apply]
    exact subextResHom_restrictNormal hle_M (σ : Gal(AlgebraicClosure E/E))
  have hχ_π : ∀ g₂ : G₂, χ₁ (π g₂) = χ₂ g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₂ g₂
    rw [hπ_mk σ, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk]
  obtain ⟨hc_cont, hc_coc⟩ := mem_Z1_iff.mp c.2
  let Kker : Subgroup G₂ := π.toMonoidHom.ker
  have instNormK : Kker.Normal := π.toMonoidHom.normal_ker
  have hK_triv : ∀ k ∈ Kker, ∀ m : A₂, k • m = m := fun k hk m ↦ by
    apply ModPowTateTwist.ext
    have hπk : π k = 1 := hk
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, ← hχ_π k, hπk, map_one,
      one_zpow, Units.val_one, map_one, one_mul]
  let Nc : Subgroup G₂ :=
    { carrier := {k : G₂ | k ∈ Kker ∧ c.1 k = 0}
      one_mem' := ⟨Kker.one_mem, map_one_of_mem_Z1 c.2⟩
      mul_mem' := fun {k₁ k₂} ⟨h₁k, hc₁⟩ ⟨h₂k, hc₂⟩ ↦
        ⟨Kker.mul_mem h₁k h₂k, by rw [hc_coc k₁ k₂, hc₁, hc₂, smul_zero, add_zero]⟩
      inv_mem' := fun {k} ⟨hk, hck⟩ ↦ ⟨Kker.inv_mem hk, by
        have h1 := hc_coc k⁻¹ k
        rw [inv_mul_cancel, map_one_of_mem_Z1 c.2, hck, smul_zero, zero_add] at h1
        exact h1.symm⟩ }
  have _ : Nc.Normal := by
    refine ⟨fun k hk_nc g ↦ ?_⟩
    rcases hk_nc with ⟨hk, hck⟩
    refine ⟨instNormK.conj_mem k hk g, ?_⟩
    have hgk1 : c.1 (g * k) = c.1 g := by rw [hc_coc g k, hck, smul_zero, zero_add]
    have hk'_mem : g * k * g⁻¹ ∈ Kker := instNormK.conj_mem k hk g
    have hmul : (g * k * g⁻¹) * g = g * k := by group
    have hgk2 : c.1 (g * k) = c.1 g + c.1 (g * k * g⁻¹) := by
      have hlhs := hc_coc (g * k * g⁻¹) g
      rw [hmul, hK_triv (g * k * g⁻¹) hk'_mem (c.1 g)] at hlhs
      exact hlhs
    exact add_left_cancel ((hgk2.symm.trans hgk1).trans (add_zero (c.1 g)).symm)
  have hopen_zero : c.1 ⁻¹' ({0} : Set A₂) ∈ 𝓝 (1 : G₂) :=
    ((isOpen_discrete ({0} : Set A₂)).preimage hc_cont).mem_nhds (map_one_of_mem_Z1 c.2)
  rw [krullTopology_mem_nhds_one_iff] at hopen_zero
  obtain ⟨L₀, hFD_L₀, hL₀_sub⟩ := hopen_zero
  let _ := hFD_L₀
  let L_norm := IntermediateField.normalClosure E L₀ ↥(unramifiedOutsideMaximalField E S₂)
  have _ : FiniteDimensional E L_norm :=
    normalClosure.is_finiteDimensional E L₀ ↥(unramifiedOutsideMaximalField E S₂)
  have _ : IsGalois E L_norm :=
    { to_isSeparable := Algebra.IsSeparable.of_integral E L_norm
      to_normal := normalClosure.normal E L₀ ↥(unramifiedOutsideMaximalField E S₂) }
  let N₀ : Subgroup G₂ := L_norm.fixingSubgroup
  have hN₀_open : IsOpen (N₀ : Set G₂) := L_norm.fixingSubgroup_isOpen
  have _ : N₀.Normal := (InfiniteGalois.normal_iff_isGalois L_norm).mpr inferInstance
  have hN₀_zero : ∀ u ∈ N₀, c.1 u = 0 := fun u hu ↦
    hL₀_sub (IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure L₀) hu)
  let Hsub : Subgroup G₂ := Nc ⊔ N₀
  have instNormH : Hsub.Normal := Subgroup.sup_normal Nc N₀
  have hH_mul : (Hsub : Set G₂) = (Nc : Set G₂) * (N₀ : Set G₂) := Subgroup.mul_normal Nc N₀
  have hH_open : IsOpen (Hsub : Set G₂) := hH_mul ▸ hN₀_open.mul_left
  let E_H0 : IntermediateField E ↥(unramifiedOutsideMaximalField E S₂) :=
    IntermediateField.fixedField Hsub
  have hfix_H : E_H0.fixingSubgroup = Hsub :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Hsub, Hsub.isClosed_of_isOpen hH_open⟩
  have _ : FiniteDimensional E E_H0 :=
    (InfiniteGalois.isOpen_iff_finite E_H0).mp (hfix_H.symm ▸ hH_open)
  have _ : IsGalois E E_H0 :=
    (InfiniteGalois.normal_iff_isGalois E_H0).mp (hfix_H.symm ▸ instNormH)
  let E_H : IntermediateField E (AlgebraicClosure E) :=
    E_H0.map (unramifiedOutsideMaximalField E S₂).val
  let eEH : E_H0 ≃ₐ[E] E_H := E_H0.equivMap (unramifiedOutsideMaximalField E S₂).val
  have _ : FiniteDimensional E E_H := Module.Finite.equiv eEH.toLinearEquiv
  have _ : IsGalois E E_H := IsGalois.of_algEquiv eEH
  have hEH_le_S₁ : E_H ≤ unramifiedOutsideMaximalField E S₁ := by
    rw [Iwasawa.unramifiedOutsideMaximalField_def]
    refine le_sSup ⟨inferInstance, inferInstance, fun v hv₁ ↦ ?_⟩
    rw [EtaleSelmer.isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E_H v]
    intro τ hτ ⟨x, hx⟩
    obtain ⟨z, hzH0, rfl⟩ := (IntermediateField.mem_map _).mp hx
    let gτ : G₂ :=
      unramifiedOutsideMk E S₂ (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ)
    let στ : Gal(AlgebraicClosure E/E) :=
      Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ
    have hgτ_eq : gτ = AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E S₂) στ :=
      unramifiedOutsideMk_apply E S₂ _
    by_cases hv₂ : v ∈ S₂
    · have hvD : v ∈ D := by
        rcases hv₂ with hv_in₁ | hv_inD
        · exact (hv₁ hv_in₁).elim
        · exact Finset.mem_coe.mp hv_inD
      have hgτ_K : gτ ∈ Kker := by
        change π gτ = 1
        rw [hπ_mk]
        exact inertia_mk_eq_one hv₁ hτ
      have hgτ_zero : c.1 gτ = 0 := hc_inertia ⟨v, hvD⟩ ⟨τ, hτ⟩
      have hfix_z : gτ z = z := hzH0 ⟨gτ, (le_sup_left : Nc ≤ Nc ⊔ N₀) ⟨hgτ_K, hgτ_zero⟩⟩
      rw [hgτ_eq] at hfix_z
      exact (στ.restrictNormal_commutes (unramifiedOutsideMaximalField E S₂) z).symm.trans
        (congrArg Subtype.val hfix_z)
    · have hgτ1 : gτ = 1 := inertia_mk_eq_one hv₂ hτ
      have hfix_z : gτ z = z := by rw [hgτ1]; rfl
      rw [hgτ_eq] at hfix_z
      exact (στ.restrictNormal_commutes (unramifiedOutsideMaximalField E S₂) z).symm.trans
        (congrArg Subtype.val hfix_z)
  have hK_le_H : Kker ≤ Hsub := by
    rw [← hfix_H]
    intro k hk ⟨z, hz⟩
    have hz_S₁ : (z : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E S₁ :=
      hEH_le_S₁ ((IntermediateField.mem_map _).mpr ⟨z, hz, rfl⟩)
    obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₂ k
    have hπk : unramifiedOutsideMk E S₁ σ = 1 := by
      rw [← hπ_mk σ]
      exact hk
    let σG : Gal(AlgebraicClosure E/E) := σ
    have hcomm1 := σG.restrictNormal_commutes
      (unramifiedOutsideMaximalField E S₁) ⟨z.1, hz_S₁⟩
    have hcomm2 := σG.restrictNormal_commutes
      (unramifiedOutsideMaximalField E S₂) z
    have h1 : (AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E S₁) σG
        ⟨z.1, hz_S₁⟩ : AlgebraicClosure E) = z.1 := by
      rw [← unramifiedOutsideMk_apply, hπk]
      rfl
    apply Subtype.ext
    change (unramifiedOutsideMk E S₂ σ z : AlgebraicClosure E) = z.1
    rw [unramifiedOutsideMk_apply]
    exact hcomm2.trans (hcomm1.symm.trans h1)
  intro k hk
  have hkH : k ∈ (Nc : Set G₂) * (N₀ : Set G₂) := hH_mul ▸ (hK_le_H hk : k ∈ (Hsub : Set G₂))
  obtain ⟨nc, hnc, n₀, hn₀, rfl⟩ := Set.mem_mul.mp hkH
  rw [hc_coc nc n₀, hN₀_zero n₀ hn₀, smul_zero, zero_add, hnc.2]

/-- **Local tame-inertia $H^1$ enlargement bound**: adjoining a finite set `D` of places disjoint
from `S₁ ⊇ primesAboveSet E ℓ` multiplies the cardinality of
`H1 (unramifiedOutsideGaloisGroup E S) (ModPowTateTwist χ (i : ℤ) n)` (`2 ≤ i`) by at most
`∏ v ∈ D, (Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E])` uniformly across
all levels `n : ℕ`. -/
theorem card_enlargeFirst_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {S₁ : Set (HeightOneSpectrum (𝓞 E))} (hS₁fin : S₁.Finite)
    (hS₁ : primesAboveSet E ℓ ⊆ S₁)
    (D : Finset (HeightOneSpectrum (𝓞 E)))
    (hdisj : Disjoint S₁ (D : Set (HeightOneSpectrum (𝓞 E))))
    {i : ℕ} (hi : 2 ≤ i) (n : ℕ) :
    Nat.card (H1 (unramifiedOutsideGaloisGroup E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E))))
          (hS₁.trans Set.subset_union_left)) (i : ℤ) n)) ≤
    Nat.card (H1 (unramifiedOutsideGaloisGroup E S₁)
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁) (i : ℤ) n)) *
      ∏ v ∈ D, (Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E]) := by
  classical
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let S₂ : Set (HeightOneSpectrum (𝓞 E)) := S₁ ∪ (D : Set (HeightOneSpectrum (𝓞 E)))
  have hS₁₂ : S₁ ⊆ S₂ := Set.subset_union_left
  have hS₂ : primesAboveSet E ℓ ⊆ S₂ := hS₁.trans hS₁₂
  have hS₂fin : S₂.Finite := hS₁fin.union D.finite_toSet
  let G₁ := unramifiedOutsideGaloisGroup E S₁
  let G₂ := unramifiedOutsideGaloisGroup E S₂
  let χ₁ := unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁
  let χ₂ := unramifiedOutsideCyclotomicChar ℓ E S₂ hS₂
  let A₁ := ModPowTateTwist χ₁ (i : ℤ) n
  let A₂ := ModPowTateTwist χ₂ (i : ℤ) n
  have _ : Finite (H1 G₁ A₁) := finite_h1_modPow_outside hS₁fin hS₁ (i : ℤ) n
  have _ : Finite (H1 G₂ A₂) := finite_h1_modPow_outside hS₂fin hS₂ (i : ℤ) n
  have hle_M : unramifiedOutsideMaximalField E S₁ ≤ unramifiedOutsideMaximalField E S₂ := by
    rw [Iwasawa.unramifiedOutsideMaximalField_def, Iwasawa.unramifiedOutsideMaximalField_def]
    exact sSup_le_sSup fun _ ⟨hf, hg, hu⟩ ↦ ⟨hf, hg, fun v hv₂ ↦ hu v fun hv₁ ↦ hv₂ (hS₁₂ hv₁)⟩
  let π : G₂ →ₜ* G₁ := subextResHom hle_M
  have hπ_mk : ∀ σ : Field.absoluteGaloisGroup E,
      π (unramifiedOutsideMk E S₂ σ) = unramifiedOutsideMk E S₁ σ := fun σ ↦ by
    rw [unramifiedOutsideMk_apply, unramifiedOutsideMk_apply]
    exact subextResHom_restrictNormal hle_M (σ : Gal(AlgebraicClosure E/E))
  have hπ_surj : Function.Surjective π := fun g₁ ↦ by
    obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₁ g₁
    exact ⟨unramifiedOutsideMk E S₂ σ, hπ_mk σ⟩
  have hχ_π : ∀ g₂ : G₂, χ₁ (π g₂) = χ₂ g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₂ g₂
    rw [hπ_mk σ, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk]
  let cMap : A₁ ≃+ A₂ :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcMap_smul : ∀ (g₂ : G₂) (x : A₁),
      cMap.toAddMonoidHom (π g₂ • x) = g₂ • cMap.toAddMonoidHom x := fun g₂ x ↦
    ModPowTateTwist.ext (by
      change (π g₂ • x).val = (g₂ • (⟨x.val⟩ : A₂)).val
      rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
        charPow_apply, charPow_apply, hχ_π g₂])
  let infl₁ : H1 G₁ A₁ →+ H1 G₂ A₂ :=
    explicitMap1 G₁ A₁ G₂ A₂ π cMap.toAddMonoidHom continuous_of_discreteTopology hcMap_smul
  have hinfl_inj : Function.Injective infl₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      dsimp only [infl₁] at hx
      rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
      obtain ⟨m₂, hm₂⟩ := hx
      refine H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨cMap.symm m₂, fun g₁ ↦ ?_⟩)
      obtain ⟨g₂, rfl⟩ := hπ_surj g₁
      have hg₂ := hm₂ g₂
      rw [cocyclesMap1_apply] at hg₂
      apply cMap.injective
      have hsm : cMap (π g₂ • cMap.symm m₂) = g₂ • cMap (cMap.symm m₂) := hcMap_smul g₂ _
      rw [map_sub, hsm, cMap.apply_symm_apply]
      exact hg₂
  have hD_not_S₁ : ∀ v : D, v.1 ∉ S₁ := fun v hv₁ ↦
    Set.disjoint_left.mp hdisj hv₁ (Finset.mem_coe.mpr v.2)
  have hcopD : ∀ v : D, ℓ.Coprime (ringChar 𝓀[v.1.adicCompletion E]) := fun v ↦
    coprime_ringChar_adicCompletion (fun hm ↦ hD_not_S₁ v (hS₁ hm))
  let τGen (v : D) : TauCeti.inertiaSubgroup (v.1.adicCompletion E) :=
    Classical.choose
      (TauCeti.exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top
        (v.1.adicCompletion E))
  have hτGen (v : D) :
      (Subgroup.zpowers
        (TauCeti.inertiaTameCharacter (v.1.adicCompletion E) (τGen v))).topologicalClosure = ⊤ :=
    Classical.choose_spec
      (TauCeti.exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top
        (v.1.adicCompletion E))
  let locHom (v : HeightOneSpectrum (𝓞 E)) :
      Field.absoluteGaloisGroup (v.adicCompletion E) →ₜ* G₂ :=
    (unramifiedOutsideMk E S₂).comp
      (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)))
  let locCoc (v : HeightOneSpectrum (𝓞 E)) (z : Z1 G₂ A₂) :
      Z1 (Field.absoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) (i : ℤ) n) :=
    cocyclesMap1 G₂ A₂ (Field.absoluteGaloisGroup (v.adicCompletion E)) _ (locHom v)
      ({ toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      continuous_of_discreteTopology
      (fun h x ↦ ModPowTateTwist.ext <| by
        change (⟨(locHom v h • x).val⟩ : ModPowTateTwist _ _ _).val = _
        rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
          charPow_apply, charPow_apply]
        dsimp only [locHom, ContinuousMonoidHom.coe_comp, Function.comp_apply, χ₂]
        rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
          continuousLocalCyclotomicCharacter_apply]
        rfl) z
  have hlocCoc_val : ∀ (v : HeightOneSpectrum (𝓞 E)) (z : Z1 G₂ A₂)
      (h : Field.absoluteGaloisGroup (v.adicCompletion E)),
      ((locCoc v z).1 h).val = (z.1 (locHom v h)).val := fun v z h ↦
    congrArg ModPowTateTwist.val (cocyclesMap1_apply _ _ _ _ _ _ _ _ z h)
  let TargetSub (v : HeightOneSpectrum (𝓞 E)) : AddSubgroup (ZMod (ℓ ^ n)) :=
    (AddMonoidHom.mulLeft
      ((Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E] : ℕ) :
        ZMod (ℓ ^ n))).ker
  let Target := ∀ v : D, TargetSub v.1
  let evalZ : Z1 G₂ A₂ →+ Target :=
    { toFun := fun z v ↦ ⟨(z.1 (locHom v.1 (τGen v).1)).val, by
        change ((Nat.card 𝓀[v.1.adicCompletion E] ^ i - Nat.card 𝓀[v.1.adicCompletion E] : ℕ) :
          ZMod (ℓ ^ n)) * (z.1 (locHom v.1 (τGen v).1)).val = 0
        rw [← hlocCoc_val v.1 z (τGen v).1]
        exact (local_tame_cocycle_frob_annihilator (hcopD v) (locCoc v.1 z)).1 (τGen v)⟩
      map_zero' := funext fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have heval_B1 : (B1 G₂ A₂).addSubgroupOf (Z1 G₂ A₂) ≤ evalZ.ker := by
    intro z hz
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hz
    rw [AddMonoidHom.mem_ker]
    refine funext fun v ↦ Subtype.ext ?_
    have hm' : z.1 (locHom v.1 (τGen v).1) = locHom v.1 (τGen v).1 • m - m := (hm _).symm
    change (z.1 (locHom v.1 (τGen v).1)).val = 0
    rw [hm']
    have hχ1 : χ₂ (locHom v.1 (τGen v).1) = 1 := by
      dsimp only [locHom, ContinuousMonoidHom.coe_comp, Function.comp_apply, χ₂]
      rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map]
      exact TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ (hcopD v) (τGen v).2
    have hsm : locHom v.1 (τGen v).1 • m = m := by
      apply ModPowTateTwist.ext
      rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, hχ1, one_zpow, Units.val_one,
        map_one, one_mul]
    rw [hsm, sub_self]
    rfl
  let evalH : H1 G₂ A₂ →+ Target := QuotientAddGroup.lift _ evalZ heval_B1
  have hker_le_range : evalH.ker ≤ infl₁.range := by
    intro y hy
    induction y using QuotientAddGroup.induction_on with
    | H c =>
      have hc_ker : evalZ c = 0 := hy
      have hc_inertia : ∀ (v : D) (τ : TauCeti.inertiaSubgroup (v.1.adicCompletion E)),
          c.1 (locHom v.1 τ.1) = 0 := fun v τ ↦ by
        have hv0 : (locCoc v.1 c |>.1 (τGen v).1).val = 0 := by
          rw [hlocCoc_val]
          exact congrArg Subtype.val (congrFun hc_ker v)
        have hτ0 := local_inertia_vanish_of_gen (hcopD v) (τGen v) (hτGen v) (locCoc v.1 c) hv0 τ
        rw [hlocCoc_val] at hτ0
        exact ModPowTateTwist.ext hτ0
      have hK_zero : ∀ k : G₂, π k = 1 → c.1 k = 0 :=
        ker_zero_of_tame_inertia_vanish hS₁ D hle_M c hc_inertia
      obtain ⟨hc_cont, hc_coc⟩ := mem_Z1_iff.mp c.2
      have _ : T2Space G₁ := krullTopology_t2
      let f₁ : G₁ → A₁ := fun g₁ ↦ ⟨(c.1 (Classical.choose (hπ_surj g₁))).val⟩
      have hf₁_comp : ∀ g₂ : G₂, (f₁ (π g₂)).val = (c.1 g₂).val := fun g₂ ↦ by
        let g₂' := Classical.choose (hπ_surj (π g₂))
        have hg₂' : π g₂' = π g₂ := Classical.choose_spec (hπ_surj (π g₂))
        have hdiff_K : π (g₂⁻¹ * g₂') = 1 := by rw [map_mul, map_inv, hg₂', inv_mul_cancel]
        have hmul : g₂ * (g₂⁻¹ * g₂') = g₂' := by group
        have hc_eq : c.1 g₂' = c.1 g₂ := by
          rw [← hmul, hc_coc g₂ (g₂⁻¹ * g₂'), hK_zero _ hdiff_K, smul_zero, zero_add]
        exact congrArg ModPowTateTwist.val hc_eq
      have hf₁_cont : Continuous f₁ := continuous_iff_isClosed.mpr fun s _ ↦ by
        have himg : π '' (π ⁻¹' (f₁ ⁻¹' s)) = f₁ ⁻¹' s := Set.image_preimage_eq _ hπ_surj
        have hpre_eq : π ⁻¹' (f₁ ⁻¹' s) = (cMap.symm ∘ c.1) ⁻¹' s := by
          ext g₂
          change f₁ (π g₂) ∈ s ↔ cMap.symm (c.1 g₂) ∈ s
          rw [show f₁ (π g₂) = cMap.symm (c.1 g₂) from ModPowTateTwist.ext (hf₁_comp g₂)]
        have hclosed₂ : IsClosed (π ⁻¹' (f₁ ⁻¹' s)) := by
          rw [hpre_eq]
          exact (isClosed_discrete s).preimage (continuous_of_discreteTopology.comp hc_cont)
        rw [← himg]
        exact (hclosed₂.isCompact.image π.continuous).isClosed
      have hf₁_coc : groupCohomology.IsCocycle₁ f₁ := fun a₁ b₁ ↦ by
        obtain ⟨a₂, rfl⟩ := hπ_surj a₁
        obtain ⟨b₂, rfl⟩ := hπ_surj b₁
        apply ModPowTateTwist.ext
        have hcoc₂ := congrArg ModPowTateTwist.val (hc_coc a₂ b₂)
        rw [← map_mul π a₂ b₂, hf₁_comp, ModPowTateTwist.val_add, ModPowTateTwist.val_smul,
          charScalar_apply, charPow_apply, hχ_π a₂, hf₁_comp, hf₁_comp]
        rw [ModPowTateTwist.val_add, ModPowTateTwist.val_smul, charScalar_apply,
          charPow_apply] at hcoc₂
        exact hcoc₂
      let c₁ : Z1 G₁ A₁ := ⟨f₁, mem_Z1_iff.mpr ⟨hf₁_cont, hf₁_coc⟩⟩
      refine ⟨(c₁ : H1 G₁ A₁), ?_⟩
      dsimp only [infl₁]
      rw [explicitMap1_mk]
      exact congrArg (H1pi G₂ A₂) (Subtype.ext (funext fun g₂ ↦
        (cocyclesMap1_apply _ _ _ _ _ _ _ _ c₁ g₂).trans (ModPowTateTwist.ext (hf₁_comp g₂))))
  have hcard_target : Nat.card Target ≤
      ∏ v ∈ D, (Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E]) := by
    have _ : ∀ v : D, Finite (TargetSub v.1) := fun _ ↦ Subtype.finite
    rw [Nat.card_pi, Finset.univ_eq_attach,
      Finset.prod_attach D (fun v ↦ Nat.card (TargetSub v))]
    refine Finset.prod_le_prod fun v _ ↦ card_zmod_mul_eq_zero_le ?_
    have hq : 1 < Nat.card 𝓀[v.adicCompletion E] := Finite.one_lt_card
    have hlt : Nat.card 𝓀[v.adicCompletion E] ^ 1 < Nat.card 𝓀[v.adicCompletion E] ^ i :=
      Nat.pow_lt_pow_right hq (by omega)
    rw [pow_one] at hlt
    exact Nat.sub_pos_of_lt hlt
  have hquot_le : Nat.card (H1 G₂ A₂ ⧸ infl₁.range) ≤
      ∏ v ∈ D, (Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E]) := by
    have hquot_ker : Nat.card (H1 G₂ A₂ ⧸ evalH.ker) ≤ Nat.card Target := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange evalH).toEquiv]
      exact Nat.card_le_card_of_injective evalH.range.subtype Subtype.val_injective
    let qLift : (H1 G₂ A₂ ⧸ evalH.ker) →+ (H1 G₂ A₂ ⧸ infl₁.range) :=
      QuotientAddGroup.lift evalH.ker (QuotientAddGroup.mk' infl₁.range) fun x hx ↦
        (QuotientAddGroup.eq_zero_iff x).mpr (hker_le_range hx)
    have hqLift_surj : Function.Surjective qLift := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective infl₁.range q
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    have _ : ∀ v : D, Finite (TargetSub v.1) := fun _ ↦ Subtype.finite
    have _ : Finite Target := Pi.finite
    have _ : Finite (H1 G₂ A₂ ⧸ evalH.ker) :=
      Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange evalH).symm.toEquiv
    exact ((Nat.card_le_card_of_surjective qLift hqLift_surj).trans hquot_ker).trans hcard_target
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup infl₁.range, mul_comm,
    Nat.card_congr (AddMonoidHom.ofInjective hinfl_inj).toEquiv.symm]
  exact Nat.mul_le_mul_left _ hquot_le

/-- Closed ground instantiation of `card_enlargeFirst_le` over `ℚ` at `ℓ = 3`, `i = 2`, `n = 1`
with empty tame enlargement `D = ∅`. -/
theorem rat_enlargeFirst_empty :
    Nat.card (H1
      (unramifiedOutsideGaloisGroup ℚ
        (primesAboveSet ℚ 3 ∪ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set _)))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar 3 ℚ
          (primesAboveSet ℚ 3 ∪ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set _))
          (Set.Subset.rfl.trans Set.subset_union_left)) 2 1)) ≤
    Nat.card (H1 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 2 1)) := by
  have hfin : (primesAboveSet ℚ 3).Finite :=
    (EtaleSelmer.nonempty_and_finite_primesAboveSet ℚ 3).2
  simpa using card_enlargeFirst_le hfin Set.Subset.rfl ∅
    (by simp) (by decide : 2 ≤ 2) 1

end TameInertiaBound

end PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl

end
