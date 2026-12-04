/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.IsobaricPeriodFoundations

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# All-Rank Isobaric Cyclotomic--Kummer Polarized Galois Realizations and Compatible Systems

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`IsobaricPeriodFoundations` and `PolarizedGalois`, this module constructs across all ranks
$n \ge 1$ polarized regular $C$-algebraic $\ell$-adic Galois representations and Serre weakly
compatible systems over arbitrary CM number fields for all embedding-independent regular
$C$-algebraic weights, plus concrete `CyclotomicField 4 ℚ` witnesses at $n = 1, 2, 3$
(Clozel--Harris--Taylor 2008; Shin 2011; Fontaine 1994; Serre 1968), corresponding to
`IsobaricHeckeRealization.tex` (`\label{sec:pra-ihr-overview}`):
- `\label{def:pra-ihr-satake-galois}`: `kummerResidueSign`, `kummerResidueSign_one`,
  `isobaricKummerSatakeParam`, `isobaricKummerBotRep`, `isobaricKummerGalRep`, `ArithFrobChoice`.
- `\label{thm:pra-ihr-allrank-polarized}`: `isPolarizedAutomorphicGaloisRep_iff_pelLocalDecomp`,
  `kummerQuadSignChar_eq_one_of_mem_inertia`, `kummerQuadSignChar_eq_residueSign_of_isArithFrobAt`,
  `conjSelfDualSatake_isobaricKummer`, `isPolarizedAutomorphicGaloisRep_isobaricKummer`,
  `exists_polarizedGaloisRep_of_constRegularWeight`.
- `\label{thm:pra-ihr-compatible-ground}`: `isWeaklyCompatibleSystem_isobaricKummer`,
  `exists_isWeaklyCompatibleSystem_of_constRegularWeight`, `instIsCMFieldCyclotomicFour`,
  `cyclotomicFour_rankOne_kummerRealization`, `cyclotomicFour_rankTwo_regularRealization`,
  `cyclotomicFour_rankThree_regularRealization`.
-/

public noncomputable section

open Complex Ideal IsDedekindDomain Matrix NumberField Polynomial PaperLib.AutomorphicForm
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators ComplexConjugate PaperLib.FontaineTheory.DeRhamValuation
open scoped PaperLib.FontaineTheory.UnramifiedGaloisDescent MatrixGroups NumberField nonZeroDivisors
open scoped PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic
open scoped Pointwise TensorProduct Topology

namespace PaperLib

/-! ### 1. Polarized Local Decomposition Equivalence & Period-Action Comparison -/

section PolarizedLocalBridge

/-- Public characterization of `AutomorphicForm.IsPolarizedAutomorphicGaloisRep` in terms of
`pelLocalDecompGroup`, `pelLocalDecompToGlobal`, and `pelLocalDecompRep`. -/
theorem isPolarizedAutomorphicGaloisRep_iff_pelLocalDecomp
    {E : Type*} [Field E] [NumberField E] [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) :
    IsPolarizedAutomorphicGaloisRep ℓ i_inf i_ℓ a S α ρ ↔
      let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
        IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      Continuous (fun σ : Field.absoluteGaloisGroup E ↦
        (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (glToRepresentation ρ).IsSemisimpleRepresentation ∧
      Nonempty ((glToRepresentation (ρ.comp
          (TauCeti.absoluteGaloisGroupMapEquiv
            (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
        (Representation.tateTwist ℓ ((n : ℤ) - 1) (glToRepresentation ρ).dual)) ∧
      (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
        ∃ Qw : (AlgebraicClosure ℚ)[X],
          Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
            Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
            ∀ σ : Field.absoluteGaloisGroup E,
              IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
              (glToRepresentation ρ σ).projectiveCharpolyRev = Qw.map i_ℓ) ∧
      (∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
        ∃ ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L,
          (∀ σ : Field.absoluteGaloisGroup E,
            Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ) ∧
          ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
            (∀ w : HeightOneSpectrum (𝓞 E),
              (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
            let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
            let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
            ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
              PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
                (pelLocalDecompRep ℓ τ_ℓ ext_τ L ρ_L) ∧
              ∃ P : GL (Fin n) ℂ_[ℓ],
                ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
                  (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
                  ∀ hg : g ∈ pelLocalDecompGroup ℓ τ_ℓ,
                    Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                        (ρ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
                      Matrix.GeneralLinearGroup.map (padicComplexGalEquiv ℓ g).toRingHom P =
                    P * diagonalGL (fun k : Fin n ↦
                      Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
                        (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                          (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))) :=
  ⟨fun ⟨h1, h2, h3, h4, L, hL, ρ_L, h5⟩ ↦ ⟨h1, h2, h3, h4, L, hL, ρ_L, h5⟩,
    fun ⟨h1, h2, h3, h4, L, hL, ρ_L, h5⟩ ↦ ⟨h1, h2, h3, h4, L, hL, ρ_L, h5⟩⟩

private lemma wittInvPGalHom_eq_fontaine (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (z : AutomorphicForm.WittInvP ℓ) :
    AutomorphicForm.wittInvPGalHom ℓ g z =
      FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let pW : WittVector ℓ (PreTilt PB ℓ) := (ℓ : WittVector ℓ (PreTilt PB ℓ))
  obtain ⟨m, w, hzw⟩ := IsLocalization.Away.surj pW z
  have hu : IsUnit ((algebraMap (WittVector ℓ (PreTilt PB ℓ))
      (AutomorphicForm.WittInvP ℓ) pW) ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit (S := AutomorphicForm.WittInvP ℓ) pW).pow m
  have hp1 : AutomorphicForm.wittInvPGalHom ℓ g
      (algebraMap (WittVector ℓ (PreTilt PB ℓ)) (AutomorphicForm.WittInvP ℓ) pW) =
      algebraMap (WittVector ℓ (PreTilt PB ℓ)) (AutomorphicForm.WittInvP ℓ) pW := by
    rw [AutomorphicForm.wittInvPGalHom_algebraMap, map_natCast]
  have hp2 : FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g
        (algebraMap (WittVector ℓ (PreTilt PB ℓ)) (AutomorphicForm.WittInvP ℓ) pW) =
      algebraMap (WittVector ℓ (PreTilt PB ℓ)) (AutomorphicForm.WittInvP ℓ) pW := by
    rw [FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap, map_natCast]
  apply hu.mul_left_inj.mp
  have h1 := congrArg (AutomorphicForm.wittInvPGalHom ℓ g) hzw
  rw [map_mul, map_pow, hp1, AutomorphicForm.wittInvPGalHom_algebraMap] at h1
  have h2 := congrArg (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g) hzw
  rw [map_mul, map_pow, hp2,
    FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap] at h2
  exact h1.trans h2.symm

private lemma maximalIdeal_bDeRhamPlus_span_and_complete_gal (ℓ : ℕ) [hp : Fact ℓ.Prime] :
    (∃ ξ_inv : AutomorphicForm.WittInvP ℓ,
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        Ideal.span {(algebraMap (AutomorphicForm.WittInvP ℓ)
          (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) ξ_inv)}) ∧
    IsAdicComplete (IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let I := RingHom.ker (fontaineThetaInvertP PB ℓ)
  obtain ⟨ξ, hξ⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := ℓ) (A := PB)
  let ξ_inv : AutomorphicForm.WittInvP ℓ := algebraMap _ (AutomorphicForm.WittInvP ℓ) ξ
  have hI : I = Ideal.span {ξ_inv} := ker_fontaineThetaInvertP_eq_span hξ
  have hfg : I.FG := hI ▸ Submodule.fg_span_singleton _
  have hmax : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) =
      I.map (algebraMap _ (BDeRhamPlus PB ℓ)) := by
    rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])]
    have hker_eq :
        RingHom.ker (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])) =
          RingHom.ker (fontaineThetaDeRham PB ℓ) := by
      rw [IsPerfectoidField.fontaineThetaDeRhamField_def]
      exact Ideal.ext fun _ ↦ map_eq_zero_iff
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ]))
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).injective
    rw [hker_eq, ker_fontaineThetaDeRham_eq_span hξ, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have hspan : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) =
      Ideal.span {(algebraMap (AutomorphicForm.WittInvP ℓ) (BDeRhamPlus PB ℓ) ξ_inv)} := by
    rw [hmax, hI, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨ξ_inv, hspan⟩, hmax ▸ AdicCompletion.isAdicComplete_self I hfg⟩

private lemma exists_wittInvP_sub_mem_maximalIdeal_gal (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (u : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    ∃ z : AutomorphicForm.WittInvP ℓ,
      u - algebraMap (AutomorphicForm.WittInvP ℓ)
        (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) z ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  have hF : Function.Surjective (fun y : ModP (powerBoundedSubring ℂ_[ℓ]) ℓ ↦ y ^ ℓ) :=
    @IsIntegralPerfectoid.frobenius_surjective ℓ hp (powerBoundedSubring ℂ_[ℓ]) _ inferInstance
  obtain ⟨z, hz⟩ := surjective_fontaineThetaInvertP hF
    ((IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).symm
      (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) u))
  refine ⟨z, ?_⟩
  rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
    RingHom.mem_ker, map_sub,
    IsPerfectoidField.fontaineThetaDeRhamField_apply
      (x := algebraMap (AutomorphicForm.WittInvP ℓ) _ z),
    fontaineThetaDeRham_algebraMap, hz, RingEquiv.apply_symm_apply, sub_self]

private lemma map_mem_maximalIdeal_local_gal {S : Type*} [CommRing S] [IsLocalRing S]
    (e : S ≃+* S) {u : S} (hu : u ∈ IsLocalRing.maximalIdeal S) :
    e u ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu ⊢
  exact fun hunit ↦ hu (by
    have hs := hunit.map e.symm.toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at hs)

private lemma bDeRhamPlusGalEquiv_eq_fontaine (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamPlusGalEquiv ℓ g x =
      FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g x := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let S := BDeRhamPlus PB ℓ
  let J := IsLocalRing.maximalIdeal S
  let e₁ : S ≃+* S := bDeRhamPlusGalEquiv ℓ g
  let e₂ : S ≃+* S :=
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g
  obtain ⟨⟨ξ_inv, hJ_span⟩, hcomp⟩ := maximalIdeal_bDeRhamPlus_span_and_complete_gal ℓ
  let ϖ : S := algebraMap (AutomorphicForm.WittInvP ℓ) S ξ_inv
  have happrox : ∀ k : ℕ,
      ∃ z : AutomorphicForm.WittInvP ℓ,
        x - algebraMap (AutomorphicForm.WittInvP ℓ) S z ∈ J ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      dsimp only [J, S, PB] at hz
      rw [hJ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
      obtain ⟨u, hu⟩ := hz
      obtain ⟨w, hw⟩ := exists_wittInvP_sub_mem_maximalIdeal_gal ℓ u
      refine ⟨z + ξ_inv ^ k * w, ?_⟩
      have hdiff : x - algebraMap (AutomorphicForm.WittInvP ℓ) S (z + ξ_inv ^ k * w) =
          ϖ ^ k * (u - algebraMap (AutomorphicForm.WittInvP ℓ) S w) := by
        calc x - algebraMap (AutomorphicForm.WittInvP ℓ) S (z + ξ_inv ^ k * w)
            = (x - algebraMap (AutomorphicForm.WittInvP ℓ) S z) -
                algebraMap (AutomorphicForm.WittInvP ℓ) S (ξ_inv ^ k * w) := by
                rw [map_add, sub_sub]
          _ = ϖ ^ k * u - ϖ ^ k * algebraMap (AutomorphicForm.WittInvP ℓ) S w := by
                rw [hu, map_mul, map_pow]
          _ = ϖ ^ k * (u - algebraMap (AutomorphicForm.WittInvP ℓ) S w) :=
                (mul_sub (ϖ ^ k) u _).symm
      have hϖ_mem : ϖ ∈ J := by
        dsimp only [J, S, PB, ϖ]
        rw [hJ_span]
        exact Ideal.mem_span_singleton_self _
      rw [hdiff, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖ_mem k) hw
  have hmem_all : ∀ k : ℕ, e₁ x - e₂ x ∈ (J ^ k • ⊤ : Ideal S) := fun k ↦ by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    obtain ⟨z, hz⟩ := happrox k
    let x₀ : S := algebraMap (AutomorphicForm.WittInvP ℓ) S z
    have heq_z : e₁ x₀ = e₂ x₀ := by
      have h1 : e₁ x₀ = algebraMap (AutomorphicForm.WittInvP ℓ) S
          (AutomorphicForm.wittInvPGalHom ℓ g z) :=
        AutomorphicForm.bDeRhamPlusGalHom_algebraMap ℓ g z
      have h2 : e₂ x₀ =
          AdicCompletion.of (RingHom.ker (fontaineThetaInvertP PB ℓ)) _
            (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
              (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g z) :=
        FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g z
      rw [h1, h2, ← wittInvPGalHom_eq_fontaine]
      rfl
    have hx_split : e₁ x - e₂ x = e₁ (x - x₀) - e₂ (x - x₀) := by
      calc e₁ x - e₂ x
          = e₁ ((x - x₀) + x₀) - e₂ ((x - x₀) + x₀) := by rw [sub_add_cancel]
        _ = (e₁ (x - x₀) + e₁ x₀) - (e₂ (x - x₀) + e₂ x₀) := by rw [map_add, map_add]
        _ = e₁ (x - x₀) - e₂ (x - x₀) := by rw [heq_z, add_sub_add_right_eq_sub]
    rw [hx_split]
    exact (J ^ k).sub_mem
      (AutomorphicForm.ideal_pow_map_mem J e₁.toRingHom
        (fun _ ↦ map_mem_maximalIdeal_local_gal e₁) k hz)
      (AutomorphicForm.ideal_pow_map_mem J e₂.toRingHom
        (fun _ ↦ map_mem_maximalIdeal_local_gal e₂) k hz)
  have hbot : (⨅ k : ℕ, J ^ k • ⊤ : Ideal S) = ⊥ := hcomp.toIsHausdorff.iInf_pow_smul
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_iInf.mpr hmem_all))

private lemma bDeRhamGalEquiv_eq_fontaine (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamGalEquiv ℓ g z =
      FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  obtain ⟨⟨a, b⟩, hzb⟩ := IsLocalization.surj (BDeRhamPlus PB ℓ)⁰ z
  dsimp only at hzb
  have hub : IsUnit (bDeRhamGalEquiv ℓ g (algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) b)) :=
    (IsLocalization.map_units (BDeRham PB ℓ) b).map (bDeRhamGalEquiv ℓ g).toRingHom
  apply hub.mul_right_cancel
  have h1 := congrArg (bDeRhamGalEquiv ℓ g) hzb
  rw [map_mul, bDeRhamGalEquiv_algebraMap ℓ g a] at h1
  have h2 := congrArg (FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g) hzb
  rw [map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    ← bDeRhamPlusGalEquiv_eq_fontaine, ← bDeRhamPlusGalEquiv_eq_fontaine,
    ← bDeRhamGalEquiv_algebraMap ℓ g b] at h2
  exact h1.trans h2.symm

private lemma padicToBDeRham_algebraMap_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ]) :
    algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] a) =
      algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]) a) :=
  IsLocalization.lift_eq (AutomorphicForm.isUnit_padicIntToBDeRham_nonZeroDivisors ℓ) a

end PolarizedLocalBridge

/-! ### 2. Kummer Inertia, Residue Quadratic Character, & Conjugate-Self-Dual Satake Parameters -/

section KummerResidueAndSatake

private lemma four_mul_notMem_of_notMem_kummerRamifiedFinset {E : Type*} [Field E] [NumberField E]
    {d : ℤ} (hd : d ≠ 0) (hd1 : d ≠ 1) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ kummerRamifiedFinset E d) (Q : Ideal (𝓞 (AlgebraicClosure E)))
    [Q.LiesOver w.asIdeal] :
    (4 * d : 𝓞 (AlgebraicClosure E)) ∉ Q := by
  have hw_not : ((2 * d.natAbs : ℕ) : 𝓞 E) ∉ w.asIdeal :=
    (mem_kummerRamifiedFinset_iff hd hd1 w).not.mp hw
  intro hsqQ
  have hmem_abs : ((4 * d.natAbs : ℕ) : 𝓞 E) ∈ Q.under (𝓞 E) := by
    rw [Ideal.mem_under]
    rcases Int.natAbs_eq d with hpos | hneg
    · have hcast : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) ((4 * d.natAbs : ℕ) : 𝓞 E) =
          (4 * d : 𝓞 (AlgebraicClosure E)) := by
        rw [map_natCast, ← Int.cast_natCast, show ((4 * d.natAbs : ℕ) : ℤ) = 4 * d by omega]
        push_cast
        rfl
      rwa [hcast]
    · have hcast : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) ((4 * d.natAbs : ℕ) : 𝓞 E) =
          -(4 * d : 𝓞 (AlgebraicClosure E)) := by
        rw [map_natCast, ← Int.cast_natCast, show ((4 * d.natAbs : ℕ) : ℤ) = -(4 * d) by omega]
        push_cast
        rfl
      rw [hcast]
      exact Q.neg_mem hsqQ
  have hfac4 : ((4 * d.natAbs : ℕ) : 𝓞 E) = (2 : 𝓞 E) * ((2 * d.natAbs : ℕ) : 𝓞 E) := by
    push_cast
    ring
  rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), hfac4] at hmem_abs
  rcases w.isPrime.mem_or_mem hmem_abs with h2 | h2d
  · have h2d : ((2 * d.natAbs : ℕ) : 𝓞 E) ∈ w.asIdeal := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact w.asIdeal.mul_mem_right _ h2
    exact hw_not h2d
  · exact hw_not h2d

/-- Unramifiedness of `kummerQuadSignChar E d hd` on inertia at every place outside
`kummerRamifiedFinset E d`. -/
theorem kummerQuadSignChar_eq_one_of_mem_inertia {E : Type*} [Field E] [NumberField E]
    {d : ℤ} (hd : d ≠ 0) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ kummerRamifiedFinset E d)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hγ : γ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) :
    kummerQuadSignChar E d hd γ = 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    exact kummerQuadSignChar_one_eq_one γ
  rcases Int.units_eq_one_or (kummerQuadSignChar E d hd γ) with h1 | hm1
  · exact h1
  · exfalso
    obtain ⟨r_d, hr_sq_rat, hr_act⟩ := exists_root_kummerQuadSignChar E hd
    have hr_sq : r_d ^ 2 = (d : AlgebraicClosure E) := by
      rw [hr_sq_rat, eq_ratCast, Rat.cast_intCast]
    let rO : 𝓞 (AlgebraicClosure E) :=
      ⟨r_d, ⟨Polynomial.X ^ 2 - Polynomial.C d,
        Polynomial.monic_X_pow_sub_C d two_ne_zero, by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr_sq,
            eq_intCast, sub_self]⟩⟩
    have hγ_rO : γ • rO = -rO := by
      apply Subtype.ext
      let γ_abs : Field.absoluteGaloisGroup E := γ
      change AlgEquiv.toRingEquiv γ_abs r_d = -r_d
      have hspec := hr_act γ_abs
      rw [hm1] at hspec
      simpa using hspec
    have hmemQ : γ • rO - rO ∈ Q := Ideal.mem_inertia.mp hγ rO
    rw [hγ_rO] at hmemQ
    have hsqQ : (-rO - rO) * (-rO - rO) ∈ Q := Q.mul_mem_left _ hmemQ
    have hval4 : (-rO - rO) * (-rO - rO) = (4 * d : 𝓞 (AlgebraicClosure E)) := by
      apply Subtype.ext
      change (-r_d - r_d) * (-r_d - r_d) = (4 : AlgebraicClosure E) * (d : AlgebraicClosure E)
      calc (-r_d - r_d) * (-r_d - r_d)
          = 4 * r_d ^ 2 := by ring
        _ = 4 * (d : AlgebraicClosure E) := by rw [hr_sq]
    rw [hval4] at hsqQ
    exact four_mul_notMem_of_notMem_kummerRamifiedFinset hd hd1 hw Q hsqQ

/-- Residue quadratic character $\epsilon_w(d) \in \mathbb{Z}^\times = \{\pm 1\}$ testing whether
$d \bmod \mathfrak{p}_w$ is a square in $\mathcal{O}_E / \mathfrak{p}_w$ (with $\epsilon_w(1) = 1$
identically). -/
def kummerResidueSign {E : Type*} [Field E]
    (d : ℤ) (w : HeightOneSpectrum (𝓞 E)) : ℤˣ :=
  if d = 1 then 1
  else @ite ℤˣ (IsSquare (d : 𝓞 E ⧸ w.asIdeal)) (Classical.propDecidable _) 1 (-1)

/-- At $d = 1$, `kummerResidueSign 1 w = 1`. -/
@[simp]
theorem kummerResidueSign_one {E : Type*} [Field E]
    (w : HeightOneSpectrum (𝓞 E)) :
    kummerResidueSign 1 w = 1 := by
  simp [kummerResidueSign]

private lemma kummerResidueSign_conjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (d : ℤ) (w : HeightOneSpectrum (𝓞 E)) :
    kummerResidueSign d (conjPrime E w) = kummerResidueSign d w := by
  classical
  dsimp only [kummerResidueSign]
  split_ifs with hd1 hsq1 hsq2 hsq2'
  · rfl
  · rfl
  · exfalso
    obtain ⟨y, hy⟩ := hsq1
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine hsq2 ⟨Ideal.Quotient.mk w.asIdeal (IsCMField.ringOfIntegersComplexConj E x), ?_⟩
    rw [← map_mul]
    have hmem : x * x - (d : 𝓞 E) ∈ (conjPrime E w).asIdeal :=
      Ideal.Quotient.eq.mp hy.symm
    rw [mem_asIdeal_conjPrime_iff, map_sub, map_mul, map_intCast] at hmem
    exact (Ideal.Quotient.eq.mpr hmem).symm
  · exfalso
    obtain ⟨y, hy⟩ := hsq2'
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine hsq1 ⟨Ideal.Quotient.mk (conjPrime E w).asIdeal
      ((IsCMField.ringOfIntegersComplexConj E).symm x), ?_⟩
    rw [← map_mul]
    have hmem : x * x - (d : 𝓞 E) ∈ w.asIdeal := Ideal.Quotient.eq.mp hy.symm
    exact (Ideal.Quotient.eq.mpr (by
      rw [mem_asIdeal_conjPrime_iff, map_sub, map_mul, map_intCast,
        (IsCMField.ringOfIntegersComplexConj E).apply_symm_apply]
      exact hmem)).symm
  · rfl

/-- Agreement of `kummerQuadSignChar E d hd σ` with `kummerResidueSign d w` at every arithmetic
Frobenius $\sigma$ above an unramified place $w \notin \mathrm{kummerRamifiedFinset}\,E\,d$. -/
theorem kummerQuadSignChar_eq_residueSign_of_isArithFrobAt {E : Type*} [Field E] [NumberField E]
    {d : ℤ} (hd : d ≠ 0) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ kummerRamifiedFinset E d)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    kummerQuadSignChar E d hd σ = kummerResidueSign d w := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    rw [kummerQuadSignChar_one_eq_one, kummerResidueSign_one]
  obtain ⟨r_d, hr_sq_rat, hr_act⟩ := exists_root_kummerQuadSignChar E hd
  have hr_sq : r_d ^ 2 = (d : AlgebraicClosure E) := by
    rw [hr_sq_rat, eq_ratCast, Rat.cast_intCast]
  let rO : 𝓞 (AlgebraicClosure E) :=
    ⟨r_d, ⟨Polynomial.X ^ 2 - Polynomial.C d,
      Polynomial.monic_X_pow_sub_C d two_ne_zero, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr_sq,
          eq_intCast, sub_self]⟩⟩
  have hrO_sq : rO * rO = (d : 𝓞 (AlgebraicClosure E)) := by
    apply Subtype.ext
    change r_d * r_d = (d : AlgebraicClosure E)
    rw [← sq, hr_sq]
  have h2r_notMem : (2 : 𝓞 (AlgebraicClosure E)) * rO ∉ Q := by
    intro h2r
    have h4 : ((2 : 𝓞 (AlgebraicClosure E)) * rO) * ((2 : 𝓞 (AlgebraicClosure E)) * rO) ∈ Q :=
      Q.mul_mem_left _ h2r
    have h4eq : ((2 : 𝓞 (AlgebraicClosure E)) * rO) * ((2 : 𝓞 (AlgebraicClosure E)) * rO) =
        (4 * d : 𝓞 (AlgebraicClosure E)) := by
      calc ((2 : 𝓞 (AlgebraicClosure E)) * rO) * ((2 : 𝓞 (AlgebraicClosure E)) * rO)
          = 4 * (rO * rO) := by ring
        _ = (4 * d : 𝓞 (AlgebraicClosure E)) := by rw [hrO_sq]
    rw [h4eq] at h4
    exact four_mul_notMem_of_notMem_kummerRamifiedFinset hd hd1 hw Q h4
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  have hσ_alg : (MulSemiringAction.toAlgHom (𝓞 E) (𝓞 (AlgebraicClosure E)) σ').IsArithFrobAt Q :=
    hσ
  let Kw := 𝓞 E ⧸ w.asIdeal
  have hmax_w : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field Kw := Ideal.Quotient.field w.asIdeal
  have hunder : Q.under (𝓞 E) = w.asIdeal := (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).symm
  have hfin_w : Finite (𝓞 E ⧸ w.asIdeal) := hunder ▸ hσ_alg.finite_quotient
  let _ : Fintype Kw := @Fintype.ofFinite Kw hfin_w
  let q := Nat.card Kw
  have hq_card : q = Fintype.card Kw := Nat.card_eq_fintype_card
  let ι : Kw →+* (𝓞 (AlgebraicClosure E) ⧸ Q) :=
    Ideal.quotientMap Q (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E))) hunder.ge
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) (a - b) ∈ Q := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hxy
    have hmem_w : a - b ∈ w.asIdeal := by
      rw [← hunder, Ideal.mem_under]
      exact hmem
    exact Ideal.Quotient.eq.mpr hmem_w
  have hσ_mk : Ideal.Quotient.mk Q (σ' • rO) = (Ideal.Quotient.mk Q rO) ^ q := by
    simpa only [MulSemiringAction.toAlgHom_apply, q, Kw, hunder] using hσ_alg.mk_apply rO
  dsimp only [kummerResidueSign]
  simp only [hd1, ↓reduceIte]
  split_ifs with hsq
  · rcases Int.units_eq_one_or (kummerQuadSignChar E d hd σ) with h1 | hm1
    · exact h1
    · exfalso
      obtain ⟨y, hy⟩ := hsq
      have h_eq_sq : (Ideal.Quotient.mk Q rO) ^ 2 = (ι y) ^ 2 := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [sq, ← map_mul, hrO_sq, sq, ← map_mul, ← map_mul]
        dsimp only [ι]
        rw [Ideal.quotientMap_mk]
        have hbw : b * b - (d : 𝓞 E) ∈ w.asIdeal := Ideal.Quotient.eq.mp hy.symm
        apply Ideal.Quotient.eq.mpr
        have hmap_bw : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) (b * b - (d : 𝓞 E)) ∈ Q := by
          rw [← Ideal.mem_under, hunder]
          exact hbw
        rw [map_sub, map_intCast] at hmap_bw
        exact neg_sub (algebraMap (𝓞 E) _ (b * b)) (d : 𝓞 (AlgebraicClosure E)) ▸
          Q.neg_mem hmap_bw
      have h_or : Ideal.Quotient.mk Q rO = ι y ∨ Ideal.Quotient.mk Q rO = ι (-y) := by
        rw [map_neg]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp h_eq_sq
      have hpow_fix : (Ideal.Quotient.mk Q rO) ^ q = Ideal.Quotient.mk Q rO := by
        rcases h_or with hz | hz <;>
          rw [hz, ← map_pow, hq_card, FiniteField.pow_card]
      have hσ_rO : σ' • rO = -rO := by
        apply Subtype.ext
        change AlgEquiv.toRingEquiv σ r_d = -r_d
        have hspec := hr_act σ
        rw [hm1] at hspec
        simpa using hspec
      rw [hσ_rO, map_neg, hpow_fix] at hσ_mk
      have hsum0 : Ideal.Quotient.mk Q ((2 : 𝓞 (AlgebraicClosure E)) * rO) = 0 := by
        rw [map_mul, map_ofNat]
        linear_combination -hσ_mk
      exact h2r_notMem (Ideal.Quotient.eq_zero_iff_mem.mp hsum0)
  · rcases Int.units_eq_one_or (kummerQuadSignChar E d hd σ) with h1 | hm1
    · exfalso
      have hσ_rO : σ' • rO = rO := by
        apply Subtype.ext
        change AlgEquiv.toRingEquiv σ r_d = r_d
        have hspec := hr_act σ
        rw [h1] at hspec
        simpa using hspec
      rw [hσ_rO] at hσ_mk
      let KQ := FractionRing (𝓞 (AlgebraicClosure E) ⧸ Q)
      let jF : (𝓞 (AlgebraicClosure E) ⧸ Q) →+* KQ :=
        algebraMap (𝓞 (AlgebraicClosure E) ⧸ Q) KQ
      have hjF_inj : Function.Injective jF :=
        IsFractionRing.injective (𝓞 (AlgebraicClosure E) ⧸ Q) KQ
      let φK : Kw →+* KQ := jF.comp ι
      have hφK_inj : Function.Injective φK := hjF_inj.comp hι_inj
      have hq1 : 1 < q := by
        rw [hq_card]
        exact Fintype.one_lt_card
      let P_poly : KQ[X] := X ^ q - X
      have hP_ne : P_poly ≠ 0 := X_pow_sub_X_ne_zero hq1
      have hP_deg : P_poly.natDegree = q := by
        dsimp only [P_poly]
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow q
        · rw [natDegree_X, natDegree_X_pow]
          exact hq1
      let imgFin : Finset KQ := Finset.univ.image φK
      have himg_card : imgFin.card = q := by
        rw [Finset.card_image_of_injective _ hφK_inj, Finset.card_univ, hq_card]
      have himg_roots : ∀ z ∈ imgFin, z ∈ P_poly.roots := by
        intro z hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_roots hP_ne, IsRoot.def]
        dsimp only [P_poly, φK, RingHom.comp_apply]
        rw [eval_sub, eval_pow, eval_X, ← map_pow, ← map_pow, hq_card, FiniteField.pow_card,
          sub_self]
      let rK : KQ := jF (Ideal.Quotient.mk Q rO)
      have hrK_root : rK ∈ P_poly.roots := by
        rw [mem_roots hP_ne, IsRoot.def]
        dsimp only [P_poly, rK]
        rw [eval_sub, eval_pow, eval_X, ← map_pow, ← hσ_mk, sub_self]
      have hrK_mem : rK ∈ imgFin := by
        by_contra hnot
        let sBig : Finset KQ := insert rK imgFin
        have hle_roots : sBig.val ≤ P_poly.roots := by
          rw [Multiset.le_iff_subset sBig.nodup]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hrK_root
          · exact himg_roots z hz'
        have hcard_lt : q < P_poly.natDegree := by
          calc q < q + 1 := Nat.lt_succ_self q
            _ = sBig.card := by rw [Finset.card_insert_of_notMem hnot, himg_card]
            _ ≤ P_poly.roots.card := Multiset.card_le_card hle_roots
            _ ≤ P_poly.natDegree := card_roots' P_poly
        omega
      obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp hrK_mem
      have hy_quot : ι y = Ideal.Quotient.mk Q rO := hjF_inj hy_eq
      refine hsq ⟨y, hι_inj ?_⟩
      rw [map_mul, hy_quot, ← map_mul, hrO_sq]
      rfl
    · exact hm1

/-- Unramified Satake parameter tuple $\alpha_{w, j} = \epsilon_w(d)\, N(w)^{w_j - (n - 1)/2} \in
\mathbb{C}^\times$ attached to a quadratic Kummer parameter $d \in \mathbb{Z} \setminus \{0\}$ and
shifted Hodge--Tate weight tuple $w_{\mathrm{wt}} : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
def isobaricKummerSatakeParam (E : Type*) [Field E] [NumberField E] {n : ℕ}
    (d : ℤ) (w_wt : Fin n → ℤ) (w : HeightOneSpectrum (𝓞 E)) : Fin n → ℂˣ :=
  let s_w : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (kummerResidueSign d w)
  fun j : Fin n ↦
    let hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
    let qh : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ ((w_wt j : ℝ) - ((n : ℝ) - 1) / 2)
    let u_q : ℂˣ := Units.mk0 (qh : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne')
    s_w * u_q

/-- Conjugate-self-duality (`ConjSelfDualSatake`) of `isobaricKummerSatakeParam` whenever
$w_{\mathrm{wt}}(n - 1 - j) + w_{\mathrm{wt}}(j) = n - 1$. -/
theorem conjSelfDualSatake_isobaricKummer {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (d : ℤ) {w_wt : Fin n → ℤ}
    (hw_rev : ∀ j : Fin n, w_wt j.rev + w_wt j = (n : ℤ) - 1)
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ConjSelfDualSatake S (isobaricKummerSatakeParam E d w_wt) := by
  rw [conjSelfDualSatake_iff]
  intro w _ _
  have hconj_eq : (conjPrime E w).asIdeal =
      Ideal.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv w.asIdeal :=
    Ideal.ext fun x ↦ mem_asIdeal_conjPrime_iff E w x
  have hnorm_conj : Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
    rw [hconj_eq]
    exact Ideal.absNorm_comap_of_ringEquiv
      (IsCMField.ringOfIntegersComplexConj E).toRingEquiv w.asIdeal
  have hsign_inv : kummerResidueSign d (conjPrime E w) = (kummerResidueSign d w)⁻¹ := by
    rw [kummerResidueSign_conjPrime, Int.units_inv_eq_self]
  have hpt : ∀ j : Fin n,
      (isobaricKummerSatakeParam E d w_wt (conjPrime E w) j : ℂ) =
        (((isobaricKummerSatakeParam E d w_wt w j.rev)⁻¹ : ℂˣ) : ℂ) := fun j ↦ by
    dsimp only [isobaricKummerSatakeParam]
    rw [_root_.mul_inv, ← map_inv (Units.map (Int.castRingHom ℂ).toMonoidHom),
      ← hsign_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.val_mk0]
    congr 1
    rw [hnorm_conj]
    have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
    rw [← Complex.ofReal_inv, ← Real.rpow_neg hN_pos.le]
    congr 2
    have hrev_r : (w_wt j.rev : ℝ) + (w_wt j : ℝ) = (n : ℝ) - 1 := by
      exact_mod_cast hw_rev j
    linarith
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def]
  simp_rw [hpt]
  exact Equiv.prod_comp Fin.revPerm (fun j : Fin n ↦
    (1 - C (((isobaricKummerSatakeParam E d w_wt w j)⁻¹ : ℂˣ) : ℂ) * X))

end KummerResidueAndSatake

/-! ### 3. All-Rank Isobaric Cyclotomic--Kummer Polarized Realizations & Compatible Systems -/

section IsobaricKummerPolarizedRealizations

/-- $\mathbb{Q}_\ell$-rational diagonal Galois model
$\rho_L : G_E \to \mathrm{GL}_n(\perp \subseteq \overline{\mathbb{Q}}_\ell)$ for $(w_{\mathrm{wt}},
d)$. -/
def isobaricKummerBotRep (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (w_wt : Fin n → ℤ) (d : ℤ) (hd : d ≠ 0) :
    Field.absoluteGaloisGroup E →*
      GL (Fin n) (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :=
  let eBot := (IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)).symm
  pelDiagUnitsHom (fun k : Fin n ↦
    (Units.map eBot.toRingHom.toMonoidHom).comp
      (((Units.map (Int.castRingHom ℚ_[ℓ]).toMonoidHom).comp (kummerQuadSignChar E d hd)) *
        TauCeti.cyclotomicCharacterPow ℓ E ℚ_[ℓ] (w_wt k)))

private def isobaricKummerAlgChar (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {n : ℕ} (w_wt : Fin n → ℤ) (d : ℤ) (hd : d ≠ 0) (k : Fin n) :
    Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ :=
  ((Units.map (Int.castRingHom (PadicAlgCl ℓ)).toMonoidHom).comp (kummerQuadSignChar E d hd)) *
    TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k)

/-- Explicit $\overline{\mathbb{Q}}_\ell$-valued diagonal Galois representation
$\rho : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ attached to $(w_{\mathrm{wt}}, d)$. -/
def isobaricKummerGalRep (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {n : ℕ} (w_wt : Fin n → ℤ) (d : ℤ) (hd : d ≠ 0) :
    Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.map
    (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)).val.toRingHom).comp
    (isobaricKummerBotRep E ℓ w_wt d hd)

private lemma isobaricKummerGalRep_eq_diag (E : Type*) [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (w_wt : Fin n → ℤ) (d : ℤ) (hd : d ≠ 0) :
    isobaricKummerGalRep E ℓ w_wt d hd =
      pelDiagUnitsHom (isobaricKummerAlgChar E ℓ w_wt d hd) := by
  let eBot := (IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)).symm
  ext σ i j
  change ((Matrix.GeneralLinearGroup.map
    (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)).val.toRingHom
      (isobaricKummerBotRep E ℓ w_wt d hd σ)).val) i j =
    (diagonalGL (fun k ↦ isobaricKummerAlgChar E ℓ w_wt d hd k σ)).val i j
  rw [show isobaricKummerBotRep E ℓ w_wt d hd σ = diagonalGL (fun k ↦
    Units.map eBot.toRingHom.toMonoidHom
      ((((Units.map (Int.castRingHom ℚ_[ℓ]).toMonoidHom).comp (kummerQuadSignChar E d hd)) *
        TauCeti.cyclotomicCharacterPow ℓ E ℚ_[ℓ] (w_wt k)) σ)) from rfl, map_diagonalGL_units]
  by_cases hij : i = j
  · subst hij
    simp only [coe_diagonalGL, Matrix.diagonal_apply_eq]
    change ((eBot ((((kummerQuadSignChar E d hd σ : ℤ) : ℚ_[ℓ]) *
        (TauCeti.cyclotomicCharacterPow ℓ E ℚ_[ℓ] (w_wt i) σ : ℚ_[ℓ]))) :
      (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) : PadicAlgCl ℓ) =
      ((kummerQuadSignChar E d hd σ : ℤ) : PadicAlgCl ℓ) *
        (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt i) σ : PadicAlgCl ℓ)
    have heBot : ∀ q : ℚ_[ℓ],
        ((eBot q : (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) : PadicAlgCl ℓ) =
          algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) q := fun q ↦ by
      have hq : eBot q = algebraMap ℚ_[ℓ] (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) q :=
        eBot.commutes q
      rw [hq]
      rfl
    rw [heBot, map_mul, map_intCast,
      TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply]
    congr 1
  · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]

/-- Explicit anti-diagonal linear equivalence $(K^n) \simeq_K (K^n)^*$ sending $u$ to
$v \mapsto \sum_k u_k v_{n - 1 - k}$, realizing $\rho^c \simeq \rho^\vee \otimes
\varepsilon_\ell^{n - 1}$ across all ranks $n$. -/
private def antiDiagDualLinearEquiv (K : Type*) [CommRing K] (n : ℕ) :
    (Fin n → K) ≃ₗ[K] Module.Dual K (Fin n → K) where
  toFun u :=
    { toFun := fun v ↦ ∑ k : Fin n, u k * v k.rev
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' r u := LinearMap.ext fun v ↦ by
    change (∑ k : Fin n, (r * u k) * v k.rev) = r * ∑ k : Fin n, u k * v k.rev
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc r (u k) (v k.rev)
  invFun f k := f (Pi.single k.rev (1 : K))
  left_inv u := funext fun k ↦ by
    change ∑ j : Fin n, u j * (Pi.single k.rev (1 : K) : Fin n → K) j.rev = u k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hrev_ne : j.rev ≠ k.rev := fun hr ↦ hjk (Fin.rev_injective hr)
      simp [Pi.single_eq_of_ne hrev_ne]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  right_inv f := LinearMap.ext fun v ↦ by
    change (∑ k : Fin n, f (Pi.single k.rev (1 : K)) * v k.rev) = f v
    have hv : v = ∑ k : Fin n, v k.rev • (Pi.single k.rev (1 : K) : Fin n → K) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i.rev]
      · simp
      · intro k _ hki
        have hne : i ≠ k.rev := fun h ↦ hki (by rw [h, Fin.rev_rev])
        simp [Pi.single_eq_of_ne hne]
      · exact fun hi ↦ absurd (Finset.mem_univ i.rev) hi
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

private lemma antiDiagDualLinearEquiv_apply {K : Type*} [CommRing K] {n : ℕ}
    (u v : Fin n → K) :
    antiDiagDualLinearEquiv K n u v = ∑ k : Fin n, u k * v k.rev :=
  rfl

/-- **All-Rank Isobaric Cyclotomic--Kummer Polarized Galois Realization Theorem**: for every CM
number field $E$, rational prime $\ell$, embeddings $i_\infty : \overline{\mathbb{Q}} \to+*
\mathbb{C}$ and $i_\ell : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$, quadratic
parameter $d \in \mathbb{Z} \setminus \{0\}$, and embedding-independent regular $C$-algebraic
weight $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$ (`∀ τ, a τ = a₀` and
`IsRegularCAlgebraicWeight a`), `isobaricKummerGalRep` satisfies
`AutomorphicForm.IsPolarizedAutomorphicGaloisRep` with conjugate-self-dual Satake parameters
`isobaricKummerSatakeParam` outside any $S \supseteq \mathrm{kummerRamifiedFinset}\,E\,d$ (in
particular $S = \emptyset$ when $d = 1$). -/
theorem isPolarizedAutomorphicGaloisRep_isobaricKummer
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [hp : Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {a : (E →+* ℂ) → Fin n → ℤ} {a₀ : Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (hconst : ∀ τ : E →+* ℂ, a τ = a₀)
    (d : ℤ) (hd : d ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : kummerRamifiedFinset E d ⊆ S) :
    let w_wt : Fin n → ℤ := fun k ↦ a₀ k + ((n : ℤ) - 1 - (k.1 : ℤ))
    ConjSelfDualSatake S (isobaricKummerSatakeParam E d w_wt) ∧
    IsPolarizedAutomorphicGaloisRep ℓ i_inf i_ℓ a S
      (isobaricKummerSatakeParam E d w_wt) (isobaricKummerGalRep E ℓ w_wt d hd) := by
  intro w_wt
  have hw_wt : ∀ τ : E →+* ℂ, labeledHodgeWeight a τ = w_wt := fun τ ↦ by
    funext k
    rw [labeledHodgeWeight_apply, congrFun (hconst τ) k]
  have hw_rev : ∀ j : Fin n, w_wt j.rev + w_wt j = (n : ℤ) - 1 := by
    let τ_ref : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    intro j
    rw [← congrFun (hw_wt ((starRingEnd ℂ).comp τ_ref)) j.rev, ← congrFun (hw_wt τ_ref) j]
    exact labeledHodgeWeight_conj_rev_add ha τ_ref j
  have hcsd : ConjSelfDualSatake S (isobaricKummerSatakeParam E d w_wt) :=
    conjSelfDualSatake_isobaricKummer d hw_rev S
  refine ⟨hcsd, ?_⟩
  rw [isPolarizedAutomorphicGaloisRep_iff_pelLocalDecomp]
  let ρ := isobaricKummerGalRep E ℓ w_wt d hd
  let c_alg := isobaricKummerAlgChar E ℓ w_wt d hd
  have hρ_eq : ρ = pelDiagUnitsHom c_alg := isobaricKummerGalRep_eq_diag E ℓ w_wt d hd
  refine ⟨?_, ?_, ?_, ?_, ⊥, inferInstance, isobaricKummerBotRep E ℓ w_wt d hd,
    fun _ ↦ rfl, ?_⟩
  · -- Clause 1a: Continuity
    have hcont_c : ∀ k : Fin n, Continuous (fun σ : Field.absoluteGaloisGroup E ↦
        (c_alg k σ : PadicAlgCl ℓ)) := fun k ↦ by
      have h1 : Continuous (fun σ : Field.absoluteGaloisGroup E ↦
          ((kummerQuadSignChar E d hd σ : ℤ) : PadicAlgCl ℓ)) :=
        continuous_kummerQuadSignChar hd (fun u ↦ ((u : ℤ) : PadicAlgCl ℓ))
      have hiso_norm : Isometry (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
        rw [AddMonoidHomClass.isometry_iff_norm]
        intro x
        exact (congrArg norm (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ]
          (PadicAlgCl ℓ) x)).trans (PadicAlgCl.norm_extends ℓ (x : ℚ_[ℓ]))
      have h2 : Continuous (fun σ : Field.absoluteGaloisGroup E ↦
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k) σ : PadicAlgCl ℓ)) :=
        Units.continuous_val.comp
          (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) hiso_norm.continuous
            (w_wt k))
      exact h1.mul h2
    change Continuous (fun σ : Field.absoluteGaloisGroup E ↦
      (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    rw [hρ_eq]
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [pelDiagUnitsHom_apply, coe_diagonalGL] using hcont_c i
    · simpa [pelDiagUnitsHom_apply, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij] using
        continuous_const
  · -- Clause 1b: Semisimplicity
    change (pelMatrixRep ρ).IsSemisimpleRepresentation
    rw [hρ_eq]
    exact isSemisimple_pelDiagUnitsHom c_alg
  · -- Clause 2: Explicit Polarization Equivalence ρ^c ≅ ρ^∨ ⊗ ε_ℓ^{n - 1}
    refine ⟨Representation.Equiv.mk (antiDiagDualLinearEquiv (PadicAlgCl ℓ) n) fun σ ↦ ?_⟩
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    let c_map := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
    have hcyc_conj : ∀ m : ℤ,
        TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m (c_map σ) =
          TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m σ := fun m ↦ by
      rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
      exact TauCeti.cyclotomicCharacterPow_map ℓ (PadicAlgCl ℓ)
        (IsCMField.complexConj E).toRingEquiv.toRingHom m σ
    have hcalg_dual : ∀ k : Fin n,
        (c_alg k (c_map σ) : PadicAlgCl ℓ) =
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ : PadicAlgCl ℓ) *
            (c_alg k.rev σ⁻¹ : PadicAlgCl ℓ) := fun k ↦ by
      rw [← Units.val_mul]
      congr 1
      dsimp only [c_alg, isobaricKummerAlgChar]
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
        kummerQuadSignChar_cmConj hd σ, map_inv, Int.units_inv_eq_self, hcyc_conj (w_wt k),
        map_inv]
      have hexp : w_wt k + w_wt k.rev = (n : ℤ) - 1 := by
        have h := hw_rev k
        linarith
      have hcyc_inv : TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ *
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k.rev) σ)⁻¹ =
          TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k) σ := by
        rw [← hexp, TauCeti.cyclotomicCharacterPow_add, MonoidHom.mul_apply, mul_inv_cancel_right]
      rw [← mul_assoc,
        mul_comm (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ),
        mul_assoc, hcyc_inv]
    have hcomp_u : glToRepresentation (ρ.comp c_map.toMonoidHom) σ u =
        glToRepresentation ρ (c_map σ) u := by
      rw [glToRepresentation_apply, MonoidHom.comp_apply, ← glToRepresentation_apply]
      rfl
    have hdual_v : (((glToRepresentation ρ).dual σ)
        (antiDiagDualLinearEquiv (PadicAlgCl ℓ) n u)) v =
        (antiDiagDualLinearEquiv (PadicAlgCl ℓ) n u) (glToRepresentation ρ σ⁻¹ v) := rfl
    change (antiDiagDualLinearEquiv (PadicAlgCl ℓ) n
        (glToRepresentation (ρ.comp c_map.toMonoidHom) σ u)) v =
      (Representation.tateTwist ℓ ((n : ℤ) - 1) (glToRepresentation ρ).dual σ
        (antiDiagDualLinearEquiv (PadicAlgCl ℓ) n u)) v
    rw [hcomp_u, Representation.tateTwist_apply_apply, LinearMap.smul_apply, smul_eq_mul,
      hdual_v, antiDiagDualLinearEquiv_apply, antiDiagDualLinearEquiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hl : (glToRepresentation ρ (c_map σ) u) k = (c_alg k (c_map σ) : PadicAlgCl ℓ) * u k := by
      rw [hρ_eq]
      simp [glToRepresentation_apply, pelDiagUnitsHom_apply, coe_diagonalGL, Matrix.mulVec_diagonal]
    have hr : (glToRepresentation ρ σ⁻¹ v) k.rev = (c_alg k.rev σ⁻¹ : PadicAlgCl ℓ) * v k.rev := by
      rw [hρ_eq]
      simp [glToRepresentation_apply, pelDiagUnitsHom_apply, coe_diagonalGL, Matrix.mulVec_diagonal]
    rw [hl, hr, hcalg_dual k]
    ring
  · -- Clause 3: Unramified Frobenius Characteristic Polynomial Away from S and ℓ
    intro w hwS hℓw
    have hw_not_kum : w ∉ kummerRamifiedFinset E d := fun h ↦ hwS (hS h)
    have hN_ne : (Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
    let uN : (AlgebraicClosure ℚ)ˣ := Units.mk0 (Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) hN_ne
    let s_alg : (AlgebraicClosure ℚ)ˣ :=
      Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom (kummerResidueSign d w)
    let βw : Fin n → (AlgebraicClosure ℚ)ˣ := fun j ↦ s_alg * uN ^ (w_wt j)
    let Qw : (AlgebraicClosure ℚ)[X] := ∏ j : Fin n, (1 - C (βw j : AlgebraicClosure ℚ) * X)
    refine ⟨Qw, ?_, fun Q _ _ ↦ ⟨?_, fun σ hσ ↦ ?_⟩⟩
    · rw [Polynomial.map_prod, unramifiedSatakeInvPoly_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
      congr 2
      dsimp only [βw, s_alg, uN, isobaricKummerSatakeParam]
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul, map_zpow₀,
        map_natCast, Units.val_mul, Units.val_mk0]
      have hsign_inf : i_inf ((Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom
          (kummerResidueSign d w) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) =
          ((Units.map (Int.castRingHom ℂ).toMonoidHom (kummerResidueSign d w) : ℂˣ) : ℂ) :=
        map_intCast i_inf (kummerResidueSign d w : ℤ)
      have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
      have hcpow : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) =
          (((Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
        have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by
          norm_cast
        rw [hcast, ← Complex.ofReal_cpow hN_pos.le]
      rw [hsign_inf, hcpow, ← mul_assoc,
        mul_comm (((Ideal.absNorm w.asIdeal : ℝ) ^ _ : ℝ) : ℂ), mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.rpow_add hN_pos]
      have hexp : ((n : ℝ) - 1) / 2 + ((w_wt j : ℝ) - ((n : ℝ) - 1) / 2) = (w_wt j : ℝ) := by
        ring
      rw [hexp, Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
    · intro γ hγ
      let γ_abs : Field.absoluteGaloisGroup E := γ
      change ρ γ_abs = 1
      rw [hρ_eq]
      have hkum1 : kummerQuadSignChar E d hd γ_abs = 1 :=
        kummerQuadSignChar_eq_one_of_mem_inertia hd hw_not_kum Q hγ
      have hcyc1 : TauCeti.localCyclotomicCharacter ℓ E γ_abs = 1 :=
        inertia_le_ker_localCyclotomicCharacter ℓ hℓw Q hγ
      have hcalg1 : ∀ k : Fin n, c_alg k γ_abs = 1 := fun k ↦ by
        dsimp only [c_alg, isobaricKummerAlgChar]
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, hkum1, map_one, one_mul,
          TauCeti.cyclotomicCharacterPow_apply, hcyc1, _root_.one_zpow, map_one]
      apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [pelDiagUnitsHom_apply, coe_diagonalGL, hcalg1 i]
      · simp [pelDiagUnitsHom_apply, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij,
          Matrix.one_apply_ne hij]
    · rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun (PadicAlgCl ℓ) (Fin n))]
      have hmat : LinearMap.toMatrix (Pi.basisFun (PadicAlgCl ℓ) (Fin n))
          (Pi.basisFun (PadicAlgCl ℓ) (Fin n)) (glToRepresentation ρ σ) =
          Matrix.diagonal (fun j : Fin n ↦ (c_alg j σ : PadicAlgCl ℓ)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
          glToRepresentation_apply, hρ_eq, pelDiagUnitsHom_apply, coe_diagonalGL,
          Matrix.mulVec_diagonal, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      rw [hmat, Matrix.charpolyRev_diagonal, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
      congr 2
      apply congrArg C
      dsimp only [c_alg, isobaricKummerAlgChar, βw, s_alg, uN]
      rw [MonoidHom.mul_apply, Units.val_mul, Units.val_mul, map_mul]
      congr 1
      · rw [MonoidHom.comp_apply,
          kummerQuadSignChar_eq_residueSign_of_isArithFrobAt hd hw_not_kum Q hσ]
        exact (map_intCast i_ℓ (kummerResidueSign d w : ℤ)).symm
      · rw [coe_cyclotomicCharacterPow_of_isArithFrobAt ℓ (w_wt j) hℓw Q hσ,
          Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast]
  · -- Clause 4: Fontaine B_dR-Admissibility and C_ℓ-Hodge-Tate Basis
    intro τ₀ _ τ_ℓ _ ext_τ
    let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    let bBot := IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)
    let eBot := bBot.symm
    obtain ⟨_, u_t, _, _, _, hut_act⟩ := exists_padicBDeRham_cyclotomic_unit ℓ
      (padicComplexGalEquiv ℓ) (padicComplexGalEquiv_coe ℓ) (fun _ _ ↦ rfl)
      (padicToBDeRham_algebraMap_padicInt ℓ) (bDeRhamGalEquiv_eq_fontaine ℓ)
    have hd_rat : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    obtain ⟨r_q, hr_sq_rat, hr_spec⟩ := exists_root_kummerQuadSignChar E hd
    obtain ⟨c_q, v_q, hc_act, hv_act⟩ := exists_bDeRham_rat_quadratic_kummer_unit ℓ
      (padicComplexGalEquiv ℓ) (padicComplexGalEquiv_coe ℓ) (fun _ _ ↦ rfl)
      (bDeRhamGalEquiv_eq_fontaine ℓ) τ_ℓ ext_τ
      hd_rat r_q hr_sq_rat (kummerQuadSignChar E d hd) hr_spec
    let c_char : Fin n → Field.absoluteGaloisGroup E →* ℚ_[ℓ]ˣ := fun k ↦
      ((Units.map (Int.castRingHom ℚ_[ℓ]).toMonoidHom).comp (kummerQuadSignChar E d hd)) *
        TauCeti.cyclotomicCharacterPow ℓ E ℚ_[ℓ] (w_wt k)
    let c_loc : Fin n → pelLocalDecompGroup ℓ τ_ℓ →* ℚ_[ℓ]ˣ := fun k ↦
      (c_char k).comp (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ)
    have hc_diag : ∀ g : pelLocalDecompGroup ℓ τ_ℓ,
        Matrix.GeneralLinearGroup.map bBot.toRingHom
          (isobaricKummerBotRep E ℓ w_wt d hd (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)) =
        diagonalGL (fun k : Fin n ↦ c_loc k g) := fun g ↦ by
      rw [show isobaricKummerBotRep E ℓ w_wt d hd (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) =
        diagonalGL (fun k ↦ Units.map eBot.toRingHom.toMonoidHom
          (c_char k (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g))) from rfl, map_diagonalGL_units]
      congr 1
      funext k
      exact Units.ext (bBot.apply_symm_apply _)
    have hu_prod : ∀ (k : Fin n) (g : pelLocalDecompGroup ℓ τ_ℓ),
        g.1 • ((v_q * u_t ^ (w_wt k) : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
            BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
          algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (c_loc k g : ℚ_[ℓ]) *
            ((v_q * u_t ^ (w_wt k) : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
              BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := fun k g ↦ by
      rw [Units.val_mul, smul_mul', hv_act g, hut_act g.1 (w_wt k)]
      have hcloc_eq : algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (c_loc k g : ℚ_[ℓ]) =
          ((kummerQuadSignChar E d hd (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : ℤ) :
            BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) *
          algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g.1 : ℚ_[ℓ]) := by
        dsimp only [c_loc, c_char]
        rw [MonoidHom.comp_apply, MonoidHom.mul_apply, Units.val_mul, map_mul,
          cyclotomicCharacterPow_pelLocalDecompToGlobal]
        congr 1
        exact map_intCast (algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)) _
      rw [hcloc_eq]
      ring
    have hadm := isPeriodAdmissible_pelLocalDecompRep_of_diagUnits ℓ τ_ℓ ext_τ
      (isobaricKummerBotRep E ℓ w_wt d hd) c_loc hc_diag (fun k ↦ v_q * u_t ^ (w_wt k)) hu_prod
    refine ⟨hadm, diagonalGL (fun _ : Fin n ↦ c_q⁻¹), fun g _ hg ↦ ?_⟩
    have hgal_g : ρ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
        diagonalGL (fun k ↦ c_alg k (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) := by
      rw [hρ_eq, pelDiagUnitsHom_apply]
    rw [hgal_g, map_diagonalGL_units, map_diagonalGL_units, diagonalGL_mul_units,
      diagonalGL_mul_units]
    congr 1
    funext k
    have hwt_eq : a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ)) = w_wt k := by
      rw [← labeledHodgeWeight_apply, congrFun (hw_wt (i_inf.comp τ₀)) k]
    rw [hwt_eq]
    let s_z := kummerQuadSignChar E d hd (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)
    have hgu : Units.map (padicComplexGalEquiv ℓ g).toRingHom.toMonoidHom c_q =
        Units.map (Int.castRingHom ℂ_[ℓ]).toMonoidHom s_z * c_q :=
      Units.ext (hc_act ⟨g, hg⟩)
    have hgu_inv : Units.map (padicComplexGalEquiv ℓ g).toRingHom.toMonoidHom (c_q⁻¹) =
        Units.map (Int.castRingHom ℂ_[ℓ]).toMonoidHom s_z * c_q⁻¹ := by
      rw [map_inv, hgu, _root_.mul_inv,
        ← map_inv (Units.map (Int.castRingHom ℂ_[ℓ]).toMonoidHom), Int.units_inv_eq_self]
    rw [hgu_inv]
    apply Units.ext
    have hcyc_C : algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k)
          (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : PadicAlgCl ℓ) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ]
          (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g : ℚ_[ℓ]) := by
      rw [cyclotomicCharacterPow_pelLocalDecompToGlobal ℓ τ_ℓ ext_τ (w_wt k) ⟨g, hg⟩,
        TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply]
      let u_cyc : ℤ_[ℓ] := ((TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g ^ w_wt k : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
      change algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u_cyc) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] u_cyc)
      rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) u_cyc,
        ← IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]]
    change algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        (((s_z : ℤ) : PadicAlgCl ℓ) *
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (w_wt k)
            (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : PadicAlgCl ℓ)) *
        (((s_z : ℤ) : ℂ_[ℓ]) * ((c_q⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ])) =
      ((c_q⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) *
        algebraMap ℚ_[ℓ] ℂ_[ℓ]
          (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g : ℚ_[ℓ])
    rw [map_mul, map_intCast, hcyc_C]
    have hs_sq : ((s_z : ℤ) : ℂ_[ℓ]) * ((s_z : ℤ) : ℂ_[ℓ]) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    calc (((s_z : ℤ) : ℂ_[ℓ]) *
            algebraMap ℚ_[ℓ] ℂ_[ℓ]
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g : ℚ_[ℓ])) *
          (((s_z : ℤ) : ℂ_[ℓ]) * ((c_q⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]))
        = (((s_z : ℤ) : ℂ_[ℓ]) * ((s_z : ℤ) : ℂ_[ℓ])) *
            (((c_q⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) *
              algebraMap ℚ_[ℓ] ℂ_[ℓ]
                (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g : ℚ_[ℓ])) := by ring
      _ = ((c_q⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) *
            algebraMap ℚ_[ℓ] ℂ_[ℓ]
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_wt k) g : ℚ_[ℓ]) := by
            rw [hs_sq, one_mul]

/-- **Everywhere-Unramified All-Rank Polarized Realization for Embedding-Independent Regular
Weights**: for every CM number field $E$, prime $\ell$, embeddings $(i_\infty, i_\ell)$, and
embedding-independent regular $C$-algebraic weight $a$ (`∀ τ, a τ = a₀`), there exist an explicit
everywhere-unramified ($S = \emptyset$) conjugate-self-dual Satake system $\alpha$ and an explicit
Galois representation $\rho : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ satisfying
`AutomorphicForm.IsPolarizedAutomorphicGaloisRep`. -/
theorem exists_polarizedGaloisRep_of_constRegularWeight
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {a : (E →+* ℂ) → Fin n → ℤ} {a₀ : Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (hconst : ∀ τ : E →+* ℂ, a τ = a₀) :
    ∃ (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
      (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)),
      ConjSelfDualSatake ∅ α ∧
      IsPolarizedAutomorphicGaloisRep ℓ i_inf i_ℓ a ∅ α ρ := by
  have hS : kummerRamifiedFinset E 1 ⊆ ∅ := by simp
  have hmain := isPolarizedAutomorphicGaloisRep_isobaricKummer ℓ i_inf i_ℓ ha hconst 1 one_ne_zero
    ∅ hS
  exact ⟨_, _, hmain.1, hmain.2⟩

/-- System of arithmetic Frobenius lifts $(Q_w, \sigma_w)$ above all finite places $w$ of $E$. -/
abbrev ArithFrobChoice (E : Type*) [Field E] :=
  ∀ w : HeightOneSpectrum (𝓞 E),
    { p : Ideal (𝓞 (AlgebraicClosure E)) × Field.absoluteGaloisGroup E //
      p.1.IsPrime ∧ p.1.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) p.2 p.1 }

/-- **Companion Serre Weakly Compatible System Theorem**: across all `PadicPrimeIndex` pairs
$(\ell, i_\ell)$, the all-rank Kummer--cyclotomic polarized Galois representations
`isobaricKummerGalRep` form a genuine `Representation.IsWeaklyCompatibleSystem` over
`AlgebraicClosure ℚ`. -/
theorem isWeaklyCompatibleSystem_isobaricKummer
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    {a : (E →+* ℂ) → Fin n → ℤ} {a₀ : Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (hconst : ∀ τ : E →+* ℂ, a τ = a₀)
    (d : ℤ) (hd : d ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : kummerRamifiedFinset E d ⊆ S)
    (frobOf : ArithFrobChoice E) :
    let w_wt : Fin n → ℤ := fun k ↦ a₀ k + ((n : ℤ) - 1 - (k.1 : ℤ))
    let α := isobaricKummerSatakeParam E d w_wt
    let ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup E →* GL (Fin n) idx.CoeffField :=
      fun idx ↦ isobaricKummerGalRep E idx.prime w_wt d hd
    ConjSelfDualSatake S α ∧
    (∀ idx : PadicPrimeIndex,
      IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a S α (ρ_sys idx)) ∧
    Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
      (fun w ↦ ConjClasses.mk (frobOf w).1.2)
      (fun idx ↦ { w | w ∈ S ∨ (idx.prime : 𝓞 E) ∈ w.asIdeal })
      (fun idx ↦ glToRepresentation (ρ_sys idx)) := by
  intro w_wt α ρ_sys
  have hw_wt : ∀ τ : E →+* ℂ, labeledHodgeWeight a τ = w_wt := fun τ ↦ by
    funext k
    rw [labeledHodgeWeight_apply, congrFun (hconst τ) k]
  have hw_rev : ∀ j : Fin n, w_wt j.rev + w_wt j = (n : ℤ) - 1 := by
    let τ_ref : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    intro j
    rw [← congrFun (hw_wt ((starRingEnd ℂ).comp τ_ref)) j.rev, ← congrFun (hw_wt τ_ref) j]
    exact labeledHodgeWeight_conj_rev_add ha τ_ref j
  have hcsd : ConjSelfDualSatake S α := conjSelfDualSatake_isobaricKummer d hw_rev S
  have hpol : ∀ idx : PadicPrimeIndex,
      IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a S α (ρ_sys idx) := fun idx ↦
    (isPolarizedAutomorphicGaloisRep_isobaricKummer idx.prime i_inf idx.embedding ha hconst
      d hd S hS).2
  refine ⟨hcsd, hpol, ?_⟩
  rw [Representation.isWeaklyCompatibleSystem_def]
  intro w
  by_cases hwS : w ∈ S
  · exact ⟨1, fun _ hp ↦ absurd (Or.inl hwS) hp⟩
  · have hex_prime : ∃ ℓ₀ : ℕ, ℓ₀.Prime ∧ (ℓ₀ : 𝓞 E) ∉ w.asIdeal := by
      by_cases h2 : (2 : 𝓞 E) ∈ w.asIdeal
      · refine ⟨3, Nat.prime_three, fun h3 ↦ ?_⟩
        have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
          have hsub : (3 : 𝓞 E) - (2 : 𝓞 E) = 1 := by norm_num
          exact hsub ▸ w.asIdeal.sub_mem h3 h2
        exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)
      · exact ⟨2, Nat.prime_two, h2⟩
    obtain ⟨ℓ₀, hℓ₀, hℓ₀w⟩ := hex_prime
    let idx₀ : PadicPrimeIndex :=
      { prime := ℓ₀
        isPrime := hℓ₀
        embedding :=
          let _ : Fact ℓ₀.Prime := ⟨hℓ₀⟩
          (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl ℓ₀)).toRingHom }
    let _ : Fact idx₀.prime.Prime := ⟨hℓ₀⟩
    obtain ⟨Qw, hQw_inf, _⟩ :=
      ((isPolarizedAutomorphicGaloisRep_iff_pelLocalDecomp idx₀.prime i_inf idx₀.embedding a S α
        (ρ_sys idx₀)).mp (hpol idx₀)).2.2.2.1 w hwS hℓ₀w
    refine ⟨Qw, fun idx hp ↦ ?_⟩
    have hw_not_S : w ∉ S := fun h ↦ hp (Or.inl h)
    have h_not_mem : (idx.prime : 𝓞 E) ∉ w.asIdeal := fun h ↦ hp (Or.inr h)
    obtain ⟨Qw', hQw'_inf, hQw'_frob⟩ :=
      ((isPolarizedAutomorphicGaloisRep_iff_pelLocalDecomp idx.prime i_inf idx.embedding a S α
        (ρ_sys idx)).mp (hpol idx)).2.2.2.1 w hw_not_S h_not_mem
    have hQ_eq : Qw = Qw' :=
      Polynomial.map_injective i_inf i_inf.injective (hQw_inf.trans hQw'_inf.symm)
    subst hQ_eq
    obtain ⟨hQprime, hQlies, hQfrob⟩ := (frobOf w).2
    have _ : (frobOf w).1.1.IsPrime := hQprime
    have _ : (frobOf w).1.1.LiesOver w.asIdeal := hQlies
    rw [Representation.conjEulerPoly_mk]
    exact ((hQw'_frob (frobOf w).1.1).2 (frobOf w).1.2 hQfrob).symm

/-- Existential weak compatible-system corollary for any embedding-independent regular
$C$-algebraic weight $a$ (`∀ τ, a τ = a₀`) with $S = \emptyset$. -/
theorem exists_isWeaklyCompatibleSystem_of_constRegularWeight
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    {a : (E →+* ℂ) → Fin n → ℤ} {a₀ : Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (hconst : ∀ τ : E →+* ℂ, a τ = a₀)
    (frobOf : ArithFrobChoice E) :
    ∃ (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
      (ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup E →* GL (Fin n) idx.CoeffField),
      ConjSelfDualSatake ∅ α ∧
      (∀ idx : PadicPrimeIndex,
        IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a ∅ α (ρ_sys idx)) ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (frobOf w).1.2)
        (fun idx ↦ { w | w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 E))) ∨
          (idx.prime : 𝓞 E) ∈ w.asIdeal })
        (fun idx ↦ glToRepresentation (ρ_sys idx)) := by
  have hS : kummerRamifiedFinset E 1 ⊆ ∅ := by simp
  have hsys := isWeaklyCompatibleSystem_isobaricKummer i_inf ha hconst 1 one_ne_zero ∅ hS frobOf
  exact ⟨_, _, hsys.1, hsys.2.1, hsys.2.2⟩

end IsobaricKummerPolarizedRealizations

/-! ### 4. Concrete Ground Witnesses over `CyclotomicField 4 ℚ` at Ranks $n = 1, 2, 3$ -/

section CyclotomicFourGroundWitnesses

private local instance instCyclotomicFourExt :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 4 ℚ

/-- Canonical CM-field structure on `CyclotomicField 4 ℚ` ($\mathbb{Q}(\zeta_4)$). -/
scoped instance instIsCMFieldCyclotomicFour : IsCMField (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ)
    ⟨4, Set.mem_singleton 4, by decide⟩

private lemma not_sq_two_cyclotomicFour (z : CyclotomicField 4 ℚ) :
    z ^ 2 ≠ (2 : CyclotomicField 4 ℚ) := by
  let E4 := CyclotomicField 4 ℚ
  let ζ : E4 := IsCyclotomicExtension.zeta 4 ℚ E4
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ E4
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
      calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
        _ = 0 := by rw [hζ.pow_eq_one, sub_self]
    have hne1 : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr
      (hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by decide : 2 < 4))
    exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp h4).resolve_left hne1)
  have hadj : Algebra.adjoin ℚ ({ζ} : Set E4) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hq_not_sq : ∀ q : ℚ, q ^ 2 ≠ 2 := fun q hq ↦ by
    let a : ℕ := q.num.natAbs
    let b : ℕ := q.den
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum : (q.num : ℚ) ^ 2 = 2 * (b : ℚ) ^ 2 := by
      have h1 : ((q.num : ℚ) / (b : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den q]
      rwa [div_pow, div_eq_iff (pow_ne_zero 2 hb_ne)] at h1
    have hint : q.num ^ 2 = 2 * (b : ℤ) ^ 2 := by exact_mod_cast hnum
    have hnat : a ^ 2 = 2 * b ^ 2 := by
      have ha_sq : ((a ^ 2 : ℕ) : ℤ) = ((2 * b ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq q.num, hint]
        push_cast
        rfl
      exact Nat.cast_injective ha_sq
    have hcop : Nat.Coprime (b ^ 2) (a ^ 2) := (q.reduced.symm.pow_left 2).pow_right 2
    have hb1 : b ^ 2 = 1 := hcop.eq_one_of_dvd ⟨2, by rw [hnat, mul_comm]⟩
    rw [hb1, mul_one] at hnat
    have hle1 : a ≤ 1 ∨ 2 ≤ a := by omega
    rcases hle1 with h1 | h2
    · interval_cases a <;> omega
    · nlinarith
  have hspan : ∃ a b : ℚ, z = algebraMap ℚ E4 a + algebraMap ℚ E4 b * ζ := by
    have hz_mem : z ∈ Algebra.adjoin ℚ ({ζ} : Set E4) := hadj.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz_mem
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨0, 1, by simp⟩
    · exact fun q ↦ ⟨q, 0, by simp⟩
    · rintro x₁ x₂ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [map_add, map_add]
      ring
    · rintro x₁ x₂ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
      calc (algebraMap ℚ E4 a₁ + algebraMap ℚ E4 b₁ * ζ) *
            (algebraMap ℚ E4 a₂ + algebraMap ℚ E4 b₂ * ζ)
          = (algebraMap ℚ E4 a₁ * algebraMap ℚ E4 a₂ +
              algebraMap ℚ E4 b₁ * algebraMap ℚ E4 b₂ * ζ ^ 2) +
            (algebraMap ℚ E4 a₁ * algebraMap ℚ E4 b₂ +
              algebraMap ℚ E4 b₁ * algebraMap ℚ E4 a₂) * ζ := by ring
        _ = algebraMap ℚ E4 (a₁ * a₂ - b₁ * b₂) +
              algebraMap ℚ E4 (a₁ * b₂ + b₁ * a₂) * ζ := by
            rw [hζ_sq, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
            ring
  intro hz_sq
  obtain ⟨a, b, rfl⟩ := hspan
  have hexp : (algebraMap ℚ E4 a + algebraMap ℚ E4 b * ζ) ^ 2 =
      algebraMap ℚ E4 (a ^ 2 - b ^ 2) + algebraMap ℚ E4 (2 * a * b) * ζ := by
    calc (algebraMap ℚ E4 a + algebraMap ℚ E4 b * ζ) ^ 2
        = algebraMap ℚ E4 a ^ 2 + algebraMap ℚ E4 b ^ 2 * ζ ^ 2 +
            2 * algebraMap ℚ E4 a * algebraMap ℚ E4 b * ζ := by ring
      _ = algebraMap ℚ E4 (a ^ 2 - b ^ 2) + algebraMap ℚ E4 (2 * a * b) * ζ := by
          rw [hζ_sq, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat]
          ring
  rw [hexp] at hz_sq
  by_cases hab : 2 * a * b = 0
  · rw [hab, map_zero, zero_mul, add_zero] at hz_sq
    have hrat_eq : a ^ 2 - b ^ 2 = 2 :=
      (algebraMap ℚ E4).injective (hz_sq.trans (map_ofNat (algebraMap ℚ E4) 2).symm)
    rcases mul_eq_zero.mp hab with h2a | hb0
    · have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left two_ne_zero
      rw [ha0] at hrat_eq
      nlinarith [sq_nonneg b]
    · rw [hb0, zero_pow two_ne_zero, sub_zero] at hrat_eq
      exact hq_not_sq a hrat_eq
  · have hζ_rat : ζ = algebraMap ℚ E4 ((2 - (a ^ 2 - b ^ 2)) / (2 * a * b)) := by
      have hmul : algebraMap ℚ E4 (2 * a * b) * ζ = algebraMap ℚ E4 (2 - (a ^ 2 - b ^ 2)) := by
        rw [map_sub, map_ofNat]
        exact eq_sub_of_add_eq' hz_sq
      have hne_E : algebraMap ℚ E4 (2 * a * b) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ E4) (algebraMap ℚ E4).injective).mpr hab
      rw [map_div₀, eq_div_iff hne_E, mul_comm]
      exact hmul
    have hsq_neg1 : algebraMap ℚ E4 (((2 - (a ^ 2 - b ^ 2)) / (2 * a * b)) ^ 2) =
        algebraMap ℚ E4 (-1) := by
      rw [map_pow, ← hζ_rat, hζ_sq, map_neg, map_one]
    have hrat_neg1 : ((2 - (a ^ 2 - b ^ 2)) / (2 * a * b)) ^ 2 = -1 :=
      (algebraMap ℚ E4).injective hsq_neg1
    linarith [sq_nonneg ((2 - (a ^ 2 - b ^ 2)) / (2 * a * b))]

private def e4ArchEmb : AlgebraicClosure ℚ →+* ℂ :=
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)

private def e4Padic5Emb :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    AlgebraicClosure ℚ →+* PadicAlgCl 5 :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl 5)

/-- **Concrete Rank-$1$ Ground Witness over $\mathbb{Q}(\zeta_4)$**: nontrivial quadratic-Kummer
($d = 2$, $\rho \neq 1$) polarized $5$-adic Galois representation and weak compatible system for
`symmetricLadderWeight (CyclotomicField 4 ℚ) 1 m` ($m \ge 1$). -/
theorem cyclotomicFour_rankOne_kummerRealization {m : ℕ} (_hm : 1 ≤ m)
    (frobOf : ArithFrobChoice (CyclotomicField 4 ℚ)) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    let i_5 : AlgebraicClosure ℚ →+* PadicAlgCl 5 :=
      (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl 5)
    let a := symmetricLadderWeight (CyclotomicField 4 ℚ) 1 m
    let S := kummerRamifiedFinset (CyclotomicField 4 ℚ) 2
    ∃ (α : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) → Fin 1 → ℂˣ)
      (ρ : Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 1) (PadicAlgCl 5))
      (ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 1) idx.CoeffField),
      IsRegularCAlgebraicWeight a ∧
      ρ ≠ 1 ∧
      ConjSelfDualSatake S α ∧
      IsPolarizedAutomorphicGaloisRep 5 i_inf i_5 a S α ρ ∧
      (∀ idx : PadicPrimeIndex,
        IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a S α (ρ_sys idx)) ∧
      ρ_sys ⟨5, by decide, i_5⟩ = ρ ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (frobOf w).1.2)
        (fun idx ↦ { w | w ∈ S ∨ (idx.prime : 𝓞 (CyclotomicField 4 ℚ)) ∈ w.asIdeal })
        (fun idx ↦ glToRepresentation (ρ_sys idx)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E4 := CyclotomicField 4 ℚ
  let a := symmetricLadderWeight E4 1 m
  let a₀ : Fin 1 → ℤ := fun k ↦ (m : ℤ) * ((1 : ℤ) - 1 - 2 * (k.1 : ℤ))
  have ha : IsRegularCAlgebraicWeight a := isRegularCAlgebraicWeight_symmetricLadderWeight E4 1 m
  have hconst : ∀ τ : E4 →+* ℂ, a τ = a₀ := fun _ ↦ funext fun _ ↦ symmetricLadderWeight_apply ..
  let S := kummerRamifiedFinset E4 2
  let w_wt : Fin 1 → ℤ := fun k ↦ a₀ k + ((1 : ℤ) - 1 - (k.1 : ℤ))
  have h5 := isPolarizedAutomorphicGaloisRep_isobaricKummer 5 e4ArchEmb e4Padic5Emb ha hconst
    2 two_ne_zero S (Finset.Subset.refl _)
  have hsys := isWeaklyCompatibleSystem_isobaricKummer e4ArchEmb ha hconst 2 two_ne_zero
    S (Finset.Subset.refl _) frobOf
  refine ⟨isobaricKummerSatakeParam E4 2 w_wt, isobaricKummerGalRep E4 5 w_wt 2 two_ne_zero,
    fun idx ↦ isobaricKummerGalRep E4 idx.prime w_wt 2 two_ne_zero,
    ha, ?_, h5.1, h5.2, hsys.2.1, rfl, hsys.2.2⟩
  intro hρ1
  obtain ⟨r₂, hr₂_sq, hψ₂⟩ := exists_root_kummerQuadSignChar E4 two_ne_zero
  have hfix : ∀ f : AlgebraicClosure E4 ≃ₐ[E4] AlgebraicClosure E4, f r₂ = r₂ := by
    intro σ
    let σ_abs : Field.absoluteGaloisGroup E4 := σ
    have h00 := congrArg (fun M : GL (Fin 1) (PadicAlgCl 5) ↦ M.val 0 0)
      (congrFun (congrArg DFunLike.coe hρ1) σ_abs)
    rw [isobaricKummerGalRep_eq_diag E4 5 w_wt 2 two_ne_zero] at h00
    have hw0 : w_wt 0 = 0 := by
      dsimp [w_wt, a₀]
      ring
    simp only [pelDiagUnitsHom_apply, coe_diagonalGL, Matrix.diagonal_apply_eq,
      isobaricKummerAlgChar, MonoidHom.mul_apply, MonoidHom.comp_apply, hw0,
      TauCeti.cyclotomicCharacterPow_zero, MonoidHom.one_apply, mul_one] at h00
    have hsign1 : (kummerQuadSignChar E4 2 two_ne_zero σ_abs : ℤ) = 1 :=
      Int.cast_injective (α := PadicAlgCl 5) (by simpa using h00)
    have hact := hψ₂ σ_abs
    rw [hsign1, Int.cast_one, one_mul] at hact
    exact hact
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r₂).mpr hfix
  have hz_sq : algebraMap E4 (AlgebraicClosure E4) (z ^ 2) =
      algebraMap E4 (AlgebraicClosure E4) (2 : E4) := by
    rw [map_pow, hz, hr₂_sq, map_intCast, Int.cast_ofNat, map_ofNat]
  exact not_sq_two_cyclotomicFour z ((algebraMap E4 (AlgebraicClosure E4)).injective hz_sq)

private lemma symmetricLadderWeight_cyclotomicFour_ne_zero {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    symmetricLadderWeight (CyclotomicField 4 ℚ) n m ≠ 0 := by
  intro h0
  let τ₀ : CyclotomicField 4 ℚ →+* ℂ := (IsAlgClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] ℂ).toRingHom
  let j₀ : Fin n := ⟨0, by omega⟩
  have hev : symmetricLadderWeight (CyclotomicField 4 ℚ) n m τ₀ j₀ = 0 := by rw [h0]; rfl
  rw [symmetricLadderWeight_apply] at hev
  change (m : ℤ) * ((n : ℤ) - 1 - 2 * 0) = 0 at hev
  nlinarith [Int.ofNat_le.mpr hm, Int.ofNat_le.mpr hn]

/-- **Concrete Rank-$2$ Ground Witness over $\mathbb{Q}(\zeta_4)$**: everywhere-unramified ($S =
\emptyset$) polarized $5$-adic Galois representation and weak compatible system for the strictly
regular non-zero weight `symmetricLadderWeight (CyclotomicField 4 ℚ) 2 m` ($m \ge 1$). -/
theorem cyclotomicFour_rankTwo_regularRealization {m : ℕ} (hm : 1 ≤ m)
    (frobOf : ArithFrobChoice (CyclotomicField 4 ℚ)) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    let i_5 : AlgebraicClosure ℚ →+* PadicAlgCl 5 :=
      (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl 5)
    let a := symmetricLadderWeight (CyclotomicField 4 ℚ) 2 m
    ∃ (α : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) → Fin 2 → ℂˣ)
      (ρ : Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 2) (PadicAlgCl 5))
      (ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 2) idx.CoeffField),
      IsRegularCAlgebraicWeight a ∧ a ≠ 0 ∧
      (∀ τ : CyclotomicField 4 ℚ →+* ℂ, StrictAnti (a τ)) ∧
      ConjSelfDualSatake ∅ α ∧ IsPolarizedAutomorphicGaloisRep 5 i_inf i_5 a ∅ α ρ ∧
      (∀ idx : PadicPrimeIndex,
        IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a ∅ α (ρ_sys idx)) ∧
      ρ_sys ⟨5, by decide, i_5⟩ = ρ ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (frobOf w).1.2)
        (fun idx ↦ { w | w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)))) ∨
          (idx.prime : 𝓞 (CyclotomicField 4 ℚ)) ∈ w.asIdeal })
        (fun idx ↦ glToRepresentation (ρ_sys idx)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ha := isRegularCAlgebraicWeight_symmetricLadderWeight (CyclotomicField 4 ℚ) 2 m
  have hconst : ∀ τ : CyclotomicField 4 ℚ →+* ℂ, symmetricLadderWeight (CyclotomicField 4 ℚ) 2 m τ =
      fun k : Fin 2 ↦ (m : ℤ) * ((2 : ℤ) - 1 - 2 * (k.1 : ℤ)) :=
    fun _ ↦ funext fun _ ↦ symmetricLadderWeight_apply ..
  have hS : kummerRamifiedFinset (CyclotomicField 4 ℚ) 1 ⊆ ∅ := by simp
  have h5 := isPolarizedAutomorphicGaloisRep_isobaricKummer 5 e4ArchEmb e4Padic5Emb ha hconst
    1 one_ne_zero ∅ hS
  have hsys := isWeaklyCompatibleSystem_isobaricKummer e4ArchEmb ha hconst 1 one_ne_zero ∅ hS frobOf
  exact ⟨_, _, _, ha, symmetricLadderWeight_cyclotomicFour_ne_zero (by decide) hm,
    strictAnti_symmetricLadderWeight (CyclotomicField 4 ℚ) 2 hm, h5.1, h5.2, hsys.2.1, rfl,
    hsys.2.2⟩

/-- **Concrete Rank-$3$ Ground Witness over $\mathbb{Q}(\zeta_4)$**: everywhere-unramified ($S =
\emptyset$) polarized $5$-adic Galois representation and weak compatible system for the strictly
regular non-zero weight `symmetricLadderWeight (CyclotomicField 4 ℚ) 3 m` ($m \ge 1$). -/
theorem cyclotomicFour_rankThree_regularRealization {m : ℕ} (hm : 1 ≤ m)
    (frobOf : ArithFrobChoice (CyclotomicField 4 ℚ)) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    let i_5 : AlgebraicClosure ℚ →+* PadicAlgCl 5 :=
      (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl 5)
    let a := symmetricLadderWeight (CyclotomicField 4 ℚ) 3 m
    ∃ (α : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) → Fin 3 → ℂˣ)
      (ρ : Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 3) (PadicAlgCl 5))
      (ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 3) idx.CoeffField),
      IsRegularCAlgebraicWeight a ∧ a ≠ 0 ∧
      (∀ τ : CyclotomicField 4 ℚ →+* ℂ, StrictAnti (a τ)) ∧
      ConjSelfDualSatake ∅ α ∧ IsPolarizedAutomorphicGaloisRep 5 i_inf i_5 a ∅ α ρ ∧
      (∀ idx : PadicPrimeIndex,
        IsPolarizedAutomorphicGaloisRep idx.prime i_inf idx.embedding a ∅ α (ρ_sys idx)) ∧
      ρ_sys ⟨5, by decide, i_5⟩ = ρ ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (frobOf w).1.2)
        (fun idx ↦ { w | w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)))) ∨
          (idx.prime : 𝓞 (CyclotomicField 4 ℚ)) ∈ w.asIdeal })
        (fun idx ↦ glToRepresentation (ρ_sys idx)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ha := isRegularCAlgebraicWeight_symmetricLadderWeight (CyclotomicField 4 ℚ) 3 m
  have hconst : ∀ τ : CyclotomicField 4 ℚ →+* ℂ, symmetricLadderWeight (CyclotomicField 4 ℚ) 3 m τ =
      fun k : Fin 3 ↦ (m : ℤ) * ((3 : ℤ) - 1 - 2 * (k.1 : ℤ)) :=
    fun _ ↦ funext fun _ ↦ symmetricLadderWeight_apply ..
  have hS : kummerRamifiedFinset (CyclotomicField 4 ℚ) 1 ⊆ ∅ := by simp
  have h5 := isPolarizedAutomorphicGaloisRep_isobaricKummer 5 e4ArchEmb e4Padic5Emb ha hconst
    1 one_ne_zero ∅ hS
  have hsys := isWeaklyCompatibleSystem_isobaricKummer e4ArchEmb ha hconst 1 one_ne_zero ∅ hS frobOf
  exact ⟨_, _, _, ha, symmetricLadderWeight_cyclotomicFour_ne_zero (by decide) hm,
    strictAnti_symmetricLadderWeight (CyclotomicField 4 ℚ) 3 hm, h5.1, h5.2, hsys.2.1, rfl,
    hsys.2.2⟩

end CyclotomicFourGroundWitnesses

end PaperLib
