/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.ComplexHeckeCompare
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.PicardHeckeBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDivisorAction
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Commutation

/-!
# Unconditional Igusa–Kronecker Congruence and Newform Galois Representations

This module closes the Eichler–Shimura / Igusa–Kronecker congruence on `Pic⁰(Y₁(L)_{ℚ̄})[n]` for
every level `L ≥ 5` and good prime `ℓ ∤ L * p` (including `p = 2, 3` and `ℓ = 2, 3`), assembles
the unconditional weight-two `p^s`-torsion realization via the cyclotomic-diamond twisted Galois
action, and constructs `𝔭`-adic Galois representations attached to arbitrary weight `k ≥ 2`
cuspidal newforms strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Picard-side Eichler–Shimura congruence (`T₂₁`)** (`redPicZero_heckeSpan₂₁`): combining the
   characteristic-zero transpose identity `y1HeckePicEnd_eq_diamond_mul` (`ComplexHeckeCompare`)
   with the direct good-reduction `T₁₂` congruence `redPicZero_heckeSpan₁₂` (`PicardHeckeBridge`),
   we prove `redPicZero Q (y1HeckePicEnd t) = y1FrobPicEnd (redPicZero Q t) +
   y1VerPicEnd (⟨ℓ⟩ (redPicZero Q t))` directly on `Pic⁰(Y₁(L)_{k_Q})`.
2. **Cyclotomic-diamond twisted Galois action and Igusa–Kronecker congruence**
   (`modCycloCharHom`, `y1TwistedGaloisAction`, `y1TwistedGaloisAction_igusa`): twisting
   `galoisActionPicZeroTorsion` by the modulo-`L` cyclotomic character yields an action that is
   unramified at every good prime `ℓ ∤ L * p`, commutes with Hecke and diamond operators, and
   satisfies `ρ(σ)² - T_ℓ ∘ ρ(σ) + ℓ • ⟨ℓ⟩ = 0` on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`.
3. **Unconditional weight-two torsion realization and newform Galois representations**
   (`hasWeightTwoTorsionRealization_unconditional`,
   `exists_galoisRep_adicCompletion_unconditional`): assembles
   `ModularSymbolFreeness.HasWeightTwoTorsionRealization L s p` with zero extra hypotheses and
   invokes `ModularSymbolFreeness.exists_galoisRep_adicCompletion_of_galoisPicZero_data`.
4. **Ground instantiations and drop-one sharpness counterexamples**: closed ground witnesses at
   `(L, s, p) ∈ {(5, 1, 2), (5, 1, 3), (11, 2, 5)}` and sharpness counterexamples for the
   cyclotomic-diamond twist (`δ ≠ 1`), bad characteristic (`ℓ ∣ p`), and bad level (`ℓ ∣ L`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan **11**, Princeton University Press (1971), Ch. 7–8.
* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 12–13.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 8–9.
-/

public noncomputable section

open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent CastelnuovoCorrespondence ConstantExtensionPlaces
  CorrSpanFunctoriality ModularCurveDescent ModularCurveReduction ModularDivisorReduction
  ModularFiberIntegrality ModularInertiaTriviality ModularInfinitySmooth ModularPicardReduction
  ModularProperModel ModularSymbolFreeness RationalBaseModel RationalHeckeBase RationalHeckeModel
  RationalModularModel SpanDivisorAction
open TauCeti
open scoped IntermediateField NumberField Polynomial TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

/-! ### 1. Picard-Side Eichler–Shimura Congruence (`T₂₁`) -/

section PicardEichlerShimura

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private theorem spanPicZeroEnd_congr_abstract {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    {ι₁ ι₁' ι₂ ι₂' : F →ₐ[K] E}
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₁'.fieldRange E]
    [FiniteDimensional ι₂.fieldRange E] [FiniteDimensional ι₂'.fieldRange E]
    (h₁ : ι₁ = ι₁') (h₂ : ι₂ = ι₂') (x : (Divisor.degreeClass hF).ker) :
    spanPicZeroEnd hF hE ι₁ ι₂ x = spanPicZeroEnd hF hE ι₁' ι₂' x := by
  subst h₁; subst h₂; rfl

private theorem degreeZeroClassGroupEquivOfAlgEquiv_one_apply {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F) (he : e = 1)
    (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF e x = x := by
  subst he
  let _ := finiteDimensional_algEquiv_fieldRange (1 : F ≃ₐ[K] F)
  let _ := finiteDimensional_id_fieldRange K F
  have hid : (1 : F ≃ₐ[K] F).toAlgHom = AlgHom.id K F := rfl
  exact (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF (1 : F ≃ₐ[K] F)) x).symm.trans <|
    (DFunLike.congr_fun (algHomConormPicZero_congr hF hF hid) x).trans
      (DFunLike.congr_fun (algHomConormPicZero_id hF) x)

private theorem degreeZeroClassGroupEquivOfAlgEquiv_mul_apply {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (e₁ e₂ e₁₂ : F ≃ₐ[K] F) (hcomp : e₁₂ = e₁ * e₂)
    (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁₂ x =
      degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂ x) := by
  subst hcomp
  let _ := finiteDimensional_algEquiv_fieldRange (e₁ * e₂)
  let _ := finiteDimensional_algEquiv_fieldRange e₁
  let _ := finiteDimensional_algEquiv_fieldRange e₂
  have heq : (e₁ * e₂).toAlgHom = e₁.toAlgHom.comp e₂.toAlgHom := rfl
  have _ : FiniteDimensional (e₁.toAlgHom.comp e₂.toAlgHom).fieldRange F :=
    heq ▸ finiteDimensional_algEquiv_fieldRange (e₁ * e₂)
  have h12 := (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF (e₁ * e₂)) x).symm
  have h1 := (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF e₁)
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂ x)).symm
  have h2 := (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF e₂) x).symm
  have hc := DFunLike.congr_fun (algHomConormPicZero_comp hF hF hF e₂.toAlgHom e₁.toAlgHom) x
  exact h12.trans (((DFunLike.congr_fun (algHomConormPicZero_congr hF hF heq) x).trans hc).trans
    ((congrArg (algHomConormPicZero hF hF e₁.toAlgHom) h2.symm).trans h1.symm))

private theorem degreeZeroClassGroupEquivOfAlgEquiv_eq_span_abstract {K F : Type*}
    [Field K] [Field F] [Algebra K F] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F)
    [FiniteDimensional e.toAlgHom.fieldRange F] [FiniteDimensional (AlgHom.id K F).fieldRange F]
    (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF e x =
      spanPicZeroEnd hF hF e.toAlgHom (AlgHom.id K F) x := by
  rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, algHomConormPicZero_algEquiv,
    AddMonoidHom.id_comp]; rfl

/-- **Picard-side Eichler–Shimura congruence on `Pic⁰(Y₁(L)_{ℚ̄})[n]`**: for every level `L ≥ 5`,
prime `ℓ ∤ L`, `n ≥ 1`, and maximal ideal `Q ∣ (ℓ)` in `𝓞 (AlgebraicClosure ℚ)` with residue field
`k_Q = ResidueFieldAt Q`, `redPicZero Q` intertwines the Hecke span `y1HeckePicEnd L ℓ n` with
`y1FrobPicEnd + y1VerPicEnd ∘ ⟨ℓ⟩` directly on `Pic⁰(Y₁(L)_{k_Q})`. -/
theorem redPicZero_heckeSpan₂₁ (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hn : 1 ≤ n)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing ℚ L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    let hcop : Nat.Coprime ℓ L := hℓ.out.coprime_iff_not_dvd.mpr hℓL
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
    redPicZero L ℓ h4 hℓL Q hFΩ hFk (y1HeckePicEnd L ℓ n hL h4 hℓ.out hcop t).1 =
      y1FrobPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk t.1) +
        y1VerPicEnd L ℓ h4 Q hFk
          (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
            (localDiamondFuncAut (ResidueFieldAt Q) L h4 u_ℓ)
            (redPicZero L ℓ h4 hℓL Q hFΩ hFk t.1)) := by
  intro hFΩ hcop u_ℓ
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le) := isDomain_y1EllRatCoordRing hL hℓ.out hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ.out hcop) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ.out hcop
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ.out hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₁ hL hℓ.out hcop)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₂ hL hℓ.out hcop)
  let _ := finiteDimensional_comp_algEquiv_fieldRange
    (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ.out hcop))
    (y1RatTensorAlgClosureEquiv L hL).symm
  let _ := finiteDimensional_comp_algEquiv_fieldRange
    (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ.out hcop))
    (y1RatTensorAlgClosureEquiv L hL).symm
  let _ := finiteDimensional_y1HeckeComap₁Ω L ℓ hL hℓ.out hcop
  let _ := finiteDimensional_y1HeckeComap₂Ω L ℓ hL hℓ.out hcop
  let hE_alg := isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
    (isFunctionField_y1EllRatFunctionField hL hℓ.out hcop)
  let red := redPicZero L ℓ h4 hℓL Q hFΩ hFk
  let dPic (u : (ZMod L)ˣ) := degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
    (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
  let y := red t.1
  have h1 : red (y1HeckePicEnd L ℓ n hL h4 hℓ.out hcop t).1 =
      dPic u_ℓ (red (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ.out hcop t).1) :=
    (congrArg (fun z ↦ red z.1) (y1HeckePicEnd_eq_diamond_mul L ℓ n hL h4 hℓ.out hcop hn t)).trans
      ((congrArg red (coe_y1DiamondPicAut_apply L n h4 u_ℓ _)).trans
        (redPicZero_diamondAut L ℓ h4 hℓL Q hFΩ hFk u_ℓ _))
  have h12_val : (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ.out hcop t).1 =
      spanPicZeroEnd hFΩ hE_alg (y1HeckeComap₁Ω L ℓ hL hℓ.out hcop)
        (y1HeckeComap₂Ω L ℓ hL hℓ.out hcop) t.1 :=
    (coe_y1HeckePicEnd₁₂_apply L ℓ n hL h4 hℓ.out hcop t).trans
      (spanPicZeroEnd_congr_abstract hFΩ hE_alg (y1HeckeComap₁Ω_eq L ℓ hL hℓ.out hcop).symm
        (y1HeckeComap₂Ω_eq L ℓ hL hℓ.out hcop).symm t.1)
  have h12 : red (y1HeckePicEnd₁₂ L ℓ n hL h4 hℓ.out hcop t).1 =
      y1VerPicEnd L ℓ h4 Q hFk y + y1FrobPicEnd L ℓ h4 Q hFk (dPic u_ℓ⁻¹ y) :=
    (congrArg red h12_val).trans (redPicZero_heckeSpan₁₂ L ℓ hL h4 hℓL hcop Q hFk t.1)
  have hinv : dPic u_ℓ (dPic u_ℓ⁻¹ y) = y :=
    (degreeZeroClassGroupEquivOfAlgEquiv_mul_apply hFk _ _
      (localDiamondFuncAut (ResidueFieldAt Q) L h4 (u_ℓ * u_ℓ⁻¹))
      (localDiamondFuncAut_mul (ResidueFieldAt Q) L h4 u_ℓ u_ℓ⁻¹) y).symm.trans <|
      degreeZeroClassGroupEquivOfAlgEquiv_one_apply hFk _
        ((congrArg (localDiamondFuncAut (ResidueFieldAt Q) L h4) (mul_inv_cancel u_ℓ)).trans
          (localDiamondFuncAut_one (ResidueFieldAt Q) L h4)) y
  have hcomm_v : dPic u_ℓ (y1VerPicEnd L ℓ h4 Q hFk y) = y1VerPicEnd L ℓ h4 Q hFk (dPic u_ℓ y) :=
    y1DiamondPicEnd_comm_y1VerPicEnd L ℓ h4 hℓL Q hFk u_ℓ y
  have hcomm_f : dPic u_ℓ (y1FrobPicEnd L ℓ h4 Q hFk (dPic u_ℓ⁻¹ y)) =
      y1FrobPicEnd L ℓ h4 Q hFk y :=
    (y1DiamondPicEnd_comm_y1FrobPicEnd L ℓ h4 hℓL Q hFk u_ℓ (dPic u_ℓ⁻¹ y)).trans
      (congrArg (y1FrobPicEnd L ℓ h4 Q hFk) hinv)
  exact h1.trans <| (congrArg (dPic u_ℓ) h12).trans <|
    (map_add (dPic u_ℓ) _ _).trans <|
      (congrArg₂ (· + ·) hcomm_v hcomm_f).trans (add_comm _ _)

private theorem y1GaloisAction_comm_span_abstract {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁ ι₂ : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁.fieldRange E_alg] [FiniteDimensional ι₂.fieldRange E_alg]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (σE : E_alg ≃+* E_alg)
    (hσE : ∀ c : AlgebraicClosure ℚ, σE (algebraMap (AlgebraicClosure ℚ) E_alg c) =
      algebraMap (AlgebraicClosure ℚ) E_alg (g c))
    (hcomm₁ : ∀ z, σE (ι₁ z) = ι₁ (galoisActionY1FunctionField L h4 g z))
    (hcomm₂ : ∀ z, σE (ι₂ z) = ι₂ (galoisActionY1FunctionField L h4 g z))
    (x : (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    (Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZero L h4 hFΩ g)
      (spanPicZeroEnd hFΩ hE_alg ι₂ ι₁ x)) =
      spanPicZeroEnd hFΩ hE_alg ι₂ ι₁
        (Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZero L h4 hFΩ g) x) := by
  intro hFΩ
  apply Subtype.ext
  exact (ModularInertiaTriviality.coe_galoisActionPicZero_apply L h4 hFΩ g _).trans <|
    (classGroupEquivOfRingEquiv_spanPicZeroEnd hFΩ hE_alg ι₂ ι₁ g.toRingEquiv
      (galoisActionY1FunctionField L h4 g) σE (galoisActionY1FunctionField_const L h4 g) hσE
      hcomm₂ hcomm₁ x).trans <|
      congrArg (fun z ↦ (spanPicZeroEnd hFΩ hE_alg ι₂ ι₁ z).1)
        (Subtype.ext (ModularInertiaTriviality.coe_galoisActionPicZero_apply L h4 hFΩ g x).symm)

private theorem y1GaloisAction_comm_hecke (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
        (n : ℤ) g) (y1HeckePicEnd L ℓ n hL h4 hℓ hcop t) =
      y1HeckePicEnd L ℓ n hL h4 hℓ hcop
        (Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
          (n : ℤ) g) t) := by
  intro hFΩ
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₁ hL hℓ hcop)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₂ hL hℓ hcop)
  let _ := finiteDimensional_comp_algEquiv_fieldRange
    (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop))
    (y1RatTensorAlgClosureEquiv L hL).symm
  let _ := finiteDimensional_comp_algEquiv_fieldRange
    (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop))
    (y1RatTensorAlgClosureEquiv L hL).symm
  let _ := finiteDimensional_y1HeckeComap₁Ω L ℓ hL hℓ hcop
  let _ := finiteDimensional_y1HeckeComap₂Ω L ℓ hL hℓ hcop
  let hE_alg := isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  let ι₁Ω := y1HeckeComap₁Ω L ℓ hL hℓ hcop
  let ι₂Ω := y1HeckeComap₂Ω L ℓ hL hℓ hcop
  have hsymm_g : ∀ z, eΩ.symm (galoisActionY1FunctionField L h4 g z) =
      autConstExt (F := Y1RatFunctionField L) g (eΩ.symm z) := fun z ↦
    eΩ.injective (by
      rw [eΩ.apply_symm_apply, y1RatTensorAlgClosureEquiv_galoisAction L hL h4 g,
        eΩ.apply_symm_apply])
  have hcomm₁ : ∀ z, autConstExt (F := Y1EllRatFunctionField hL hℓ.two_le) g (ι₁Ω z) =
      ι₁Ω (galoisActionY1FunctionField L h4 g z) := fun z ↦ by
    rw [show ι₁Ω = _ from y1HeckeComap₁Ω_eq L ℓ hL hℓ hcop]
    change autConstExt g (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)
      (eΩ.symm z)) = constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)
      (eΩ.symm (galoisActionY1FunctionField L h4 g z))
    rw [autConstExt_comp_constExtAlgHom, hsymm_g]
  have hcomm₂ : ∀ z, autConstExt (F := Y1EllRatFunctionField hL hℓ.two_le) g (ι₂Ω z) =
      ι₂Ω (galoisActionY1FunctionField L h4 g z) := fun z ↦ by
    rw [show ι₂Ω = _ from y1HeckeComap₂Ω_eq L ℓ hL hℓ hcop]
    change autConstExt g (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)
      (eΩ.symm z)) = constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)
      (eΩ.symm (galoisActionY1FunctionField L h4 g z))
    rw [autConstExt_comp_constExtAlgHom, hsymm_g]
  have hval : ∀ s, (y1HeckePicEnd L ℓ n hL h4 hℓ hcop s).1 =
      spanPicZeroEnd hFΩ hE_alg ι₂Ω ι₁Ω s.1 := fun s ↦
    (coe_y1HeckePicEnd_apply L ℓ n hL h4 hℓ hcop s).trans
      (spanPicZeroEnd_congr_abstract hFΩ hE_alg (y1HeckeComap₂Ω_eq L ℓ hL hℓ hcop).symm
        (y1HeckeComap₁Ω_eq L ℓ hL hℓ hcop).symm s.1)
  have hgal_t := ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ (n : ℤ) g t
  exact Subtype.ext <|
    (ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ (n : ℤ) g _).trans <|
      (congrArg (fun z ↦ Multiplicative.toAdd
          (ModularInertiaTriviality.galoisActionPicZero L h4 hFΩ g) z)
        (hval t)).trans <|
        (y1GaloisAction_comm_span_abstract L h4 hE_alg ι₁Ω ι₂Ω g
          (autConstExt (F := Y1EllRatFunctionField hL hℓ.two_le) g).toRingEquiv
          (autConstExt_algebraMap_const (F := Y1EllRatFunctionField hL hℓ.two_le) g)
          hcomm₁ hcomm₂ t.1).trans <|
          (congrArg (spanPicZeroEnd hFΩ hE_alg ι₂Ω ι₁Ω) hgal_t.symm).trans (hval _).symm

private theorem exists_fixingSubgroup_place_constExt {F₀ FΩ : Type} [Field F₀] [Field FΩ]
    [Algebra ℚ F₀] [Algebra (AlgebraicClosure ℚ) FΩ]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    (hF₀ : IsFunctionField ℚ F₀)
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ)
    (act : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → FΩ ≃+* FΩ)
    (hact_const : ∀ σ (c : AlgebraicClosure ℚ),
      act σ (algebraMap (AlgebraicClosure ℚ) FΩ c) = algebraMap (AlgebraicClosure ℚ) FΩ (σ c))
    (hact_eΩ : ∀ σ z, act σ (eΩ z) = eΩ (autConstExt (F := F₀) σ z))
    (Q : Place (AlgebraicClosure ℚ) FΩ) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ K ∧
      ∀ σ ∈ K.fixingSubgroup,
        Place.equivOfRingEquiv σ.toRingEquiv (act σ) (hact_const σ) Q = Q := by
  classical
  let F_alg := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  let gPlace (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    Place.equivOfRingEquiv σ.toRingEquiv (act σ) (hact_const σ)
  let aPlace (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    Place.equivOfRingEquiv σ.toRingEquiv (autConstExt (F := F₀) σ).toRingEquiv
      (autConstExt_algebraMap_const (F := F₀) σ)
  have hcomp : constantCompositum F₀ (AlgebraicClosure ℚ) F_alg = ⊤ := by
    rw [constantCompositum_def]
    exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := ℚ)
  have _ : Algebra.IsAlgebraic F₀ F_alg := isAlgebraic_of_constantCompositum_eq_top (k := ℚ) hcomp
  have hinter (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (P : Place (AlgebraicClosure ℚ) F_alg) :
      gPlace σ (placeEquivOfAlgEquiv eΩ P) = placeEquivOfAlgEquiv eΩ (aPlace σ P) := by
    refine Place.ext (Valuation.ext fun z ↦ ?_)
    dsimp only [gPlace, aPlace]
    rw [Place.valuation_equivOfRingEquiv, placeEquivOfAlgEquiv_valuation,
      placeEquivOfAlgEquiv_valuation, Place.valuation_equivOfRingEquiv]
    change P.valuation (eΩ.symm ((act σ).symm z)) =
      P.valuation ((autConstExt (F := F₀) σ).symm (eΩ.symm z))
    congr 1
    apply (autConstExt (F := F₀) σ).injective; apply eΩ.injective
    rw [← hact_eΩ σ, eΩ.apply_symm_apply, RingEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, eΩ.apply_symm_apply]
  let P := (placeEquivOfAlgEquiv eΩ).symm Q
  have hPQ : placeEquivOfAlgEquiv eΩ P = Q := Equiv.apply_symm_apply _ Q
  have hres_aut : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (aPlace σ P).restrict ℚ F₀ = P.restrict ℚ F₀ := fun σ ↦
    (Place.restrict_eq_iff_integers_le ℚ F₀ _ _).mpr fun x hx ↦ by
      rw [Place.mem_integers_iff]; dsimp only [aPlace]; rw [Place.valuation_equivOfRingEquiv]
      change P.valuation ((autConstExt (F := F₀) σ).symm (algebraMap F₀ _ x)) ≤ 1
      rw [AlgEquiv.commutes]
      exact P.mem_integers_iff.mp ((Place.mem_integers_restrict_iff ℚ F₀ P x).mp hx)
  have hfib_fin :=
    Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF₀ hcomp (P.restrict ℚ F₀)
  let S := hfib_fin.toFinset.erase P
  have hsep : ∀ P' : Place (AlgebraicClosure ℚ) F_alg,
      ∃ z : F_alg, P' ≠ P → z ∈ P.integers ∧ z ∉ P'.integers := fun P' ↦
    if h : P' = P then ⟨0, fun hne ↦ (hne h).elim⟩ else
      let ⟨z, h₁, h₂⟩ := Place.exists_mem_integers_notMem_integers (Ne.symm h)
      ⟨z, fun _ ↦ ⟨h₁, h₂⟩⟩
  choose z hz using hsep
  obtain ⟨K, hK_fin, hzK⟩ :=
    exists_finiteDimensional_constantSubfield_of_finset_subset_constantCompositum
      (k := ℚ) (F := F₀) (S.image z) (fun _ _ ↦ hcomp ▸ IntermediateField.mem_top)
  refine ⟨K, hK_fin, fun σ hσ ↦ ?_⟩
  rw [← hPQ, hinter σ P]; congr 1
  let eqIF : IntermediateField F₀ F_alg :=
    { carrier := {y | autConstExt (F := F₀) σ y = y}
      mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
      one_mem' := map_one _
      add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
      zero_mem' := map_zero _
      inv_mem' := fun _ ha ↦ by rw [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
      algebraMap_mem' := fun f ↦ (autConstExt (F := F₀) σ).commutes f }
  have hfix_comp : constantCompositum F₀ K F_alg ≤ eqIF := by
    rw [constantCompositum_def, IntermediateField.adjoin_le_iff]; rintro _ ⟨a, rfl⟩
    change autConstExt (F := F₀) σ (algebraMap K _ a) = algebraMap K _ a
    rw [IsScalarTower.algebraMap_apply K (AlgebraicClosure ℚ) _, autConstExt_algebraMap_const]
    exact congrArg (algebraMap (AlgebraicClosure ℚ) _)
      ((IntermediateField.mem_fixingSubgroup_iff K σ).mp hσ a a.2)
  by_contra hne
  have hmemS : aPlace σ P ∈ S :=
    Finset.mem_erase.mpr ⟨hne, hfib_fin.mem_toFinset.mpr (hres_aut σ)⟩
  have hz_pair := hz (aPlace σ P) hne
  refine hz_pair.2 ?_
  rw [Place.mem_integers_iff]; dsimp only [aPlace]; rw [Place.valuation_equivOfRingEquiv]
  change P.valuation ((autConstExt (F := F₀) σ).symm (z (aPlace σ P))) ≤ 1
  have hinv : (autConstExt (F := F₀) σ).symm (z (aPlace σ P)) = z (aPlace σ P) :=
    (autConstExt (F := F₀) σ).injective <| by
      rw [AlgEquiv.apply_symm_apply, hfix_comp (hzK _ (Finset.mem_image_of_mem z hmemS))]
  rw [hinv]; exact P.mem_integers_iff.mp hz_pair.1

private theorem exists_fixingSubgroup_y1Place (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (Q : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ K ∧
      ∀ σ ∈ K.fixingSubgroup,
        Place.equivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
          (galoisActionY1FunctionField_const L h4 σ) Q = Q :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  exists_fixingSubgroup_place_constExt (isFunctionField_y1RatFunctionField hL)
    (y1RatTensorAlgClosureEquiv L hL) (galoisActionY1FunctionField L h4)
    (galoisActionY1FunctionField_const L h4)
    (fun σ z ↦ (y1RatTensorAlgClosureEquiv_galoisAction L hL h4 σ z).symm) Q

end PicardEichlerShimura

/-! ### 2. Unconditional Weight-Two Torsion Realization and Newform Galois Representations -/

section UnconditionalTorsionAndGalois

/-- The modulo-`L` cyclotomic character `Gal(ℚ̄/ℚ) →* (ZMod L)ˣ` recording the Galois action on
`L`-th roots of unity in `AlgebraicClosure ℚ`. -/
def modCycloCharHom (L : ℕ) [NeZero L] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (ZMod L)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) L)).comp
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Evaluation of `modCycloCharHom` via `modularCyclotomicCharacter`. -/
@[simp]
theorem modCycloCharHom_apply (L : ℕ) [NeZero L]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    modCycloCharHom L σ = modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) L) σ.toRingEquiv := by
  rfl

private theorem modCycloCharHom_eq_of_apply_primRoot {L : ℕ} [NeZero L]
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ L)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {m : ℕ} (hσ : σ ζ = ζ ^ m) :
    (modCycloCharHom L σ : ZMod L) = (m : ZMod L) := by
  let hn := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) L
  let u := modCycloCharHom L σ
  let ζu : (AlgebraicClosure ℚ)ˣ := (hζ.isUnit (NeZero.ne L)).unit
  have hmem : ζu ∈ rootsOfUnity L (AlgebraicClosure ℚ) := by
    rw [mem_rootsOfUnity]; ext; exact hζ.pow_eq_one
  have hspec : σ ζ = ζ ^ (u : ZMod L).val := by
    simpa [ζu, u, modCycloCharHom_apply] using
      modularCyclotomicCharacter.spec (AlgebraicClosure ℚ) hn σ.toRingEquiv hmem
  have hm_mod : ζ ^ m = ζ ^ (m % L) := by
    conv_lhs => rw [← Nat.div_add_mod m L]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, _root_.one_mul]
  have hval := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt m (NeZero.pos L))
    (hspec.symm.trans (hσ.trans hm_mod))
  have hcast : (((u : ZMod L).val : ℕ) : ZMod L) = ((m % L : ℕ) : ZMod L) :=
    congrArg Nat.cast hval
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_mod] at hcast

private theorem isOpen_ker_modCycloCharHom (L : ℕ) [NeZero L] :
    IsOpen ((modCycloCharHom L).ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) L
  have _ : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) (IntermediateField.fixingSubgroup_isOpen ℚ⟮ζ⟯)
  rw [MonoidHom.mem_ker]; apply Units.ext
  have hfix : σ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff ℚ⟮ζ⟯ σ).mp hσ ζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  simpa using modCycloCharHom_eq_of_apply_primRoot hζ σ hfix

private theorem eq_of_pow_eq_one_of_sub_mem {L ℓ : ℕ} [NeZero L] (hℓL : ¬ ℓ ∣ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {x y : 𝓞 (AlgebraicClosure ℚ)} (hx : x ^ L = 1) (hy : y ^ L = 1) (hxy : x - y ∈ Q) :
    x = y := by
  have hy_inv : y * y ^ (L - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos L), hy]
  let z : 𝓞 (AlgebraicClosure ℚ) := x * y ^ (L - 1)
  have hzy : z * y = x := by
    calc z * y = x * (y * y ^ (L - 1)) := by ring
      _ = x := by rw [hy_inv, _root_.mul_one]
  have hz_pow : z ^ L = 1 := by
    dsimp only [z]; rw [mul_pow, ← pow_mul, mul_comm (L - 1) L, pow_mul, hx, hy, one_pow,
      _root_.mul_one]
  have hz_mod : z - 1 ∈ Q := by
    have hmul := Q.mul_mem_right (y ^ (L - 1)) hxy
    rwa [show (x - y) * y ^ (L - 1) = z - 1 by rw [sub_mul, hy_inv]] at hmul
  rcases mul_eq_zero.mp (show (∑ i ∈ Finset.range L, z ^ i) * (z - 1) = 0 by
      rw [geom_sum_mul, hz_pow, sub_self]) with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range L, z ^ i) =
        (L : 𝓞 (AlgebraicClosure ℚ) ⧸ Q) := by simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemZ : (L : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.mem_under, map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}),
      Ideal.mem_span_singleton] at hmemZ
    exact hℓL (Int.natCast_dvd_natCast.mp hmemZ)
  · rw [← hzy, sub_eq_zero.mp hz1, _root_.one_mul]

private theorem inertia_le_ker_modCycloCharHom {L ℓ : ℕ} [NeZero L] (hℓL : ¬ ℓ ∣ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ (modCycloCharHom L).ker := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) L
  let ζO : 𝓞 (AlgebraicClosure ℚ) :=
    ⟨ζ, ⟨Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne L),
      by simp [hζ.pow_eq_one]⟩⟩
  have hζO_pow : ζO ^ L = 1 := Subtype.ext hζ.pow_eq_one
  intro τ hτ
  rw [MonoidHom.mem_ker]; apply Units.ext
  have hτO_pow : (τ • ζO) ^ L = 1 := Subtype.ext <| by
    change (τ ζ) ^ L = 1; rw [← map_pow, hζ.pow_eq_one, map_one]
  have hfix : τ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_eq_one_of_sub_mem hℓL Q hτO_pow hζO_pow (Ideal.mem_inertia.mp hτ ζO))
  simpa using modCycloCharHom_eq_of_apply_primRoot hζ τ hfix

private theorem modCycloCharHom_isArithFrobAt {L ℓ : ℕ} [NeZero L] (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    modCycloCharHom L σ = ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) L
  let ζO : 𝓞 (AlgebraicClosure ℚ) :=
    ⟨ζ, ⟨Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne L),
      by simp [hζ.pow_eq_one]⟩⟩
  have hζO_pow : ζO ^ L = 1 := Subtype.ext hζ.pow_eq_one
  have hζO_ℓ_pow : (ζO ^ ℓ) ^ L = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]
  have hσO_pow : (σ • ζO) ^ L = 1 := Subtype.ext <| by
    change (σ ζ) ^ L = 1; rw [← map_pow, hζ.pow_eq_one, map_one]
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
  have hmem : σ • ζO - ζO ^ ℓ ∈ Q := by
    have h := hσ ζO; rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have hσζ : σ ζ = ζ ^ ℓ :=
    congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_eq_one_of_sub_mem hℓL Q hσO_pow hζO_ℓ_pow hmem)
  apply Units.ext
  simpa [ZMod.coe_unitOfCoprime] using modCycloCharHom_eq_of_apply_primRoot hζ σ hσζ

private theorem y1GaloisAction_comm_diamond (L n : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
        (n : ℤ) g) (y1DiamondPicAut L n h4 u t) =
      y1DiamondPicAut L n h4 u
        (Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
          (n : ℤ) g) t) := by
  intro hFΩ
  let dΩ := localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u
  let _ := finiteDimensional_algEquiv_fieldRange dΩ
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure ℚ)
    (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
  have hcomm_d : ∀ z, galoisActionY1FunctionField L h4 g (dΩ z) =
      dΩ (galoisActionY1FunctionField L h4 g z) := by
    let lhs : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →+*
        ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
      (galoisActionY1FunctionField L h4 g).toRingHom.comp dΩ.toRingHom
    let rhs : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →+*
        ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
      dΩ.toRingHom.comp (galoisActionY1FunctionField L h4 g).toRingHom
    suffices h : lhs = rhs from fun z ↦ RingHom.congr_fun h z
    refine IsFractionRing.ringHom_ext (A := Y1CoordRing (AlgebraicClosure ℚ) L) fun a ↦ ?_
    change galoisActionY1FunctionField L h4 g (dΩ (algebraMap _ _ a)) =
      dΩ (galoisActionY1FunctionField L h4 g (algebraMap _ _ a))
    rw [localDiamondFuncAut_algebraMap, galoisActionY1FunctionField_algebraMap,
      galoisActionY1FunctionField_algebraMap, localDiamondFuncAut_algebraMap,
      galoisActionY1CoordRing_apply, galoisActionY1CoordRing_apply,
      localDiamondCoordAut_y1CoordRingMap]
  have hval : ∀ s, (y1DiamondPicAut L n h4 u s).1 =
      spanPicZeroEnd hFΩ hFΩ dΩ.toAlgHom (AlgHom.id _ _) s.1 := fun s ↦
    (coe_y1DiamondPicAut_apply L n h4 u s).trans
      (degreeZeroClassGroupEquivOfAlgEquiv_eq_span_abstract hFΩ dΩ s.1)
  have hgal_t := ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ (n : ℤ) g t
  exact Subtype.ext <|
    (ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ (n : ℤ) g _).trans <|
      (congrArg (fun z ↦ Multiplicative.toAdd
          (ModularInertiaTriviality.galoisActionPicZero L h4 hFΩ g) z)
        (hval t)).trans <|
        (y1GaloisAction_comm_span_abstract L h4 hFΩ (AlgHom.id _ _) dΩ.toAlgHom g
          (galoisActionY1FunctionField L h4 g) (galoisActionY1FunctionField_const L h4 g)
          (fun _ ↦ rfl) hcomm_d t.1).trans <|
          (congrArg (spanPicZeroEnd hFΩ hFΩ dΩ.toAlgHom (AlgHom.id _ _)) hgal_t.symm).trans
            (hval _).symm

private theorem isOpen_ker_y1GaloisActionPicZeroTorsion (L n : ℕ) [NeZero L] (hL : 5 ≤ L)
    (h4 : 4 ≤ L) (hn : 1 ≤ n) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    IsOpen ((ModularInertiaTriviality.galoisActionPicZeroTorsion L h4
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) (n : ℤ)).ker :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  classical
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let gPlace (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    Place.equivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
      (galoisActionY1FunctionField_const L h4 σ)
  have hfin_sup : ∀ {α : Type} (s : Finset α) (f : α → IntermediateField ℚ (AlgebraicClosure ℚ)),
      (∀ a ∈ s, FiniteDimensional ℚ (f a)) →
      FiniteDimensional ℚ (s.sup f : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; infer_instance
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      have _ := hf a (Finset.mem_insert_self a s)
      have _ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      exact IntermediateField.finiteDimensional_sup (f a) (s.sup f)
  let _ := finite_picZeroY1_torsionBy L n hL h4 hn
  let _ : Fintype (AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker (n : ℤ)) :=
    Fintype.ofFinite _
  have hclass_open : ∀ t : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker (n : ℤ),
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ K ∧
        ∀ σ ∈ K.fixingSubgroup,
          Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
            (n : ℤ) σ) t = t := by
    intro t
    refine ((Place.orderSystem hFΩ).divisorClass_surjective t.1.1).elim fun D hD ↦ ?_
    choose LQ hLQ_fin hLQ_fix using exists_fixingSubgroup_y1Place L hL h4
    refine ⟨D.support.sup LQ, hfin_sup D.support LQ fun Q _ ↦ hLQ_fin Q, fun σ hσ ↦ ?_⟩
    have hfixD : Finsupp.domCongr (gPlace σ) D = D := Finsupp.ext fun R ↦ by
      have hfixQ : ∀ Q ∈ D.support, gPlace σ Q = Q := fun Q hQ ↦
        hLQ_fix Q σ (IntermediateField.fixingSubgroup_antitone (Finset.le_sup hQ) hσ)
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      by_cases hR : R ∈ D.support
      · rw [(gPlace σ).symm_apply_eq.mpr (hfixQ R hR).symm]
      · have hinv : (gPlace σ).symm R ∉ D.support := fun hm ↦ by
          have h1 := hfixQ _ hm; rw [Equiv.apply_symm_apply] at h1; exact hR (h1 ▸ hm)
        rw [Finsupp.notMem_support_iff.mp hR, Finsupp.notMem_support_iff.mp hinv]
    apply Subtype.ext; apply Subtype.ext
    rw [ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply,
      ModularInertiaTriviality.coe_galoisActionPicZero_apply, ← hD,
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    exact congrArg (Place.orderSystem hFΩ).divisorClass hfixD
  choose Lc hLc_fin hLc_fix using hclass_open
  have _ : FiniteDimensional ℚ (Finset.univ.sup Lc : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    hfin_sup Finset.univ Lc fun t _ ↦ hLc_fin t
  exact Subgroup.isOpen_mono (fun σ hσ ↦ by
    rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
    exact hLc_fix t σ
      (IntermediateField.fixingSubgroup_antitone (Finset.le_sup (Finset.mem_univ t)) hσ))
    (Finset.univ.sup Lc : IntermediateField ℚ (AlgebraicClosure ℚ)).fixingSubgroup_isOpen

private theorem y1DiamondPicAut_one (L n : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
      IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
    ∀ (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)),
    y1DiamondPicAut L n h4 1 t = t :=
  let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
    IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
  fun t ↦ Subtype.ext <| (coe_y1DiamondPicAut_apply L n h4 1 t).trans <|
    degreeZeroClassGroupEquivOfAlgEquiv_one_apply
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) _
      (localDiamondFuncAut_one (AlgebraicClosure ℚ) L h4) t.1

private theorem y1DiamondPicAut_mul (L n : ℕ) [NeZero L] (h4 : 4 ≤ L) (u v : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
      IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
    ∀ (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)),
    y1DiamondPicAut L n h4 (u * v) t =
      y1DiamondPicAut L n h4 u (y1DiamondPicAut L n h4 v t) :=
  let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
    IgusaCongruenceClosure.isDomain_y1CoordRing_algClosure L h4
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  fun t ↦ Subtype.ext <| (coe_y1DiamondPicAut_apply L n h4 (u * v) t).trans <|
    (degreeZeroClassGroupEquivOfAlgEquiv_mul_apply hFΩ _ _ _
      (localDiamondFuncAut_mul (AlgebraicClosure ℚ) L h4 u v) t.1).trans <|
      (congrArg (degreeZeroClassGroupEquivOfAlgEquiv hFΩ hFΩ
        (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u))
        (coe_y1DiamondPicAut_apply L n h4 v t).symm).trans
        (coe_y1DiamondPicAut_apply L n h4 u (y1DiamondPicAut L n h4 v t)).symm

private theorem y1Diamond_comm_hecke (L ℓ n : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (hn : 1 ≤ n) (u : (ZMod L)ˣ)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    y1DiamondPicAut L n h4 u (y1HeckePicEnd L ℓ n hL h4 hℓ (hℓ.coprime_iff_not_dvd.mpr hℓL) t) =
      y1HeckePicEnd L ℓ n hL h4 hℓ (hℓ.coprime_iff_not_dvd.mpr hℓL)
        (y1DiamondPicAut L n h4 u t) := by
  let e := picZeroY1EquivDualSymbols L n hL h4 hn
  apply e.injective
  have h1 := (picZeroY1EquivDualSymbols_diamond L n hL h4 hn u _).trans
    (congrArg (cuspidalDiamondDual L n u)
      (picZeroY1EquivDualSymbols_hecke L ℓ n hL h4 hℓ hℓL hn t))
  have h2 := (picZeroY1EquivDualSymbols_hecke L ℓ n hL h4 hℓ hℓL hn _).trans
    (congrArg (cuspidalHeckeTDual L ℓ n)
      (picZeroY1EquivDualSymbols_diamond L n hL h4 hn u t))
  refine h1.trans (AddMonoidHom.ext (fun x ↦ ?_) |>.trans h2.symm)
  simp only [ModularSymbolFreeness.cuspidalDiamondDual_apply,
    ModularSymbolFreeness.cuspidalHeckeTDual_apply]
  congr 1; apply Subtype.ext
  rw [ModularSymbolFreeness.coe_kerHeckeT_apply, ModularSymbolFreeness.coe_kerDiamond_apply,
    ModularSymbolFreeness.coe_kerDiamond_apply, ModularSymbolFreeness.coe_kerHeckeT_apply]
  exact LinearMap.congr_fun
    (TauCeti.ModularSymbols.commute_heckeTSymbol_diamondSymbol (R := ℤ) (w := 0) (N := L) ℓ u)
    x.1

/-- **Cyclotomic-diamond twisted Galois action on `Pic⁰(Y₁(L)_{ℚ̄})[n]`**: sends `g : Gal(ℚ̄/ℚ)` to
`ρ₀(g) ∘ ⟨χ_L(g)⟩` on `Pic⁰(Y₁(L)_{ℚ̄})[n]`, reflecting the `μ_L`-model descent of `X₁(L)`. -/
def y1TwistedGaloisAction (L n : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Multiplicative (AddAut (AddSubgroup.torsionBy
        (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
        (n : ℤ))) :=
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let ρ₀ := ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ (n : ℤ)
  { toFun := fun g ↦
      Multiplicative.ofAdd ((y1DiamondPicAut L n h4 (modCycloCharHom L g)).trans
        (Multiplicative.toAdd (ρ₀ g)))
    map_one' := by
      apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
      simp only [toAdd_ofAdd, map_one, AddEquiv.trans_apply, toAdd_one, AddAut.zero_apply]
      exact y1DiamondPicAut_one L n h4 t
    map_mul' := fun g₁ g₂ ↦ by
      apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
      simp only [toAdd_mul, toAdd_ofAdd, AddAut.add_apply, AddEquiv.trans_apply, map_mul]
      exact congrArg (fun z ↦ Multiplicative.toAdd (ρ₀ g₁) z) <|
        (congrArg (fun z ↦ Multiplicative.toAdd (ρ₀ g₂) z)
          (y1DiamondPicAut_mul L n h4 (modCycloCharHom L g₁) (modCycloCharHom L g₂) t)).trans
          (y1GaloisAction_comm_diamond L n h4 (modCycloCharHom L g₁) g₂ _) }

/-- Pointwise evaluation of `y1TwistedGaloisAction`. -/
@[simp]
theorem y1TwistedGaloisAction_apply (L n : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker
      (n : ℤ)) :
    Multiplicative.toAdd (y1TwistedGaloisAction L n h4 g) t =
      Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4
        (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) (n : ℤ) g)
        (y1DiamondPicAut L n h4 (modCycloCharHom L g) t) := by
  rfl

private theorem igusa_quadratic_red_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (red : G →+ H) (V F D : H →+ H) (ℓ : ℕ) (hFV : ∀ y, F (V y) = ℓ • y)
    {a b c : G} {y : H} (ha : red a = V (D (V (D y))))
    (hb : red b = F (V (D y)) + V (D (V (D y)))) (hc : red c = D y) :
    red (a - b + ℓ • c) = 0 := by
  rw [map_add, map_sub, map_nsmul, ha, hb, hc, hFV (D y)]; abel

/-- **Unconditional Igusa–Kronecker congruence on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`**: for every level
`L ≥ 5`, prime `p`, exponent `s`, prime `ℓ ∤ L * p`, prime ideal `Q ∣ (ℓ)` in `𝓞 ℚ̄`, and
arithmetic Frobenius `σ` at `Q`, the twisted Galois action `ρ := y1TwistedGaloisAction L (p^s) h4`
is unramified at `Q` and satisfies `ρ(σ)² - T_ℓ ∘ ρ(σ) + ℓ • ⟨ℓ⟩ = 0` on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`. -/
theorem y1TwistedGaloisAction_igusa (L s p ℓ : ℕ) [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hp : p.Prime) (hℓLp : ¬ ℓ ∣ L * p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] :
    have hcop : Nat.Coprime ℓ L :=
      hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
    let ρ := y1TwistedGaloisAction L (p ^ s) h4
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
        ∀ t, Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ σ) t) -
            y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ.out hcop (Multiplicative.toAdd (ρ σ) t) +
            ℓ • y1DiamondPicAut L (p ^ s) h4 (ZMod.unitOfCoprime ℓ hcop) t = 0 := by
  intro hcop ρ
  have hℓL : ¬ ℓ ∣ L := fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  let _ : IsDomain (Y1CoordRing ℚ L) := ModularProperModel.isDomain_y1CoordRing_rat L h4
  let _ : Q.IsMaximal := isMaximal_of_liesOver_prime (ℓ := ℓ) Q hℓ.out
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : IsDomain (Y1CoordRing (ResidueFieldAt Q) L) :=
    isDomain_y1CoordRing_residueFieldAt h4 hℓL Q
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let hFk := isFunctionField_y1FunctionField_of_charP (ResidueFieldAt Q) h4 hℓL
  let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
  let red := redPicZero L ℓ h4 hℓL Q hFΩ hFk
  let V := y1VerPicEnd L ℓ h4 Q hFk
  let F := y1FrobPicEnd L ℓ h4 Q hFk
  let D := (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
    (localDiamondFuncAut (ResidueFieldAt Q) L h4 u_ℓ)).toAddMonoidHom
  constructor
  · intro τ hτ
    rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
    have h1 : modCycloCharHom L τ = 1 := inertia_le_ker_modCycloCharHom hℓL Q hτ
    have h2 : ∀ x : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker ((p ^ s : ℕ) : ℤ),
        Multiplicative.toAdd (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
          ((p ^ s : ℕ) : ℤ) τ) x = x := fun x ↦ by
      have h := MonoidHom.mem_ker.mp
        (inertia_le_ker_galoisActionPicZeroTorsion_good L ℓ h4 Q p s hℓLp hτ)
      let x' : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker ((p : ℤ) ^ s) :=
        ⟨x.1, Nat.cast_pow (α := ℤ) p s ▸ x.2⟩
      have hx' := AddEquiv.congr_fun (congrArg Multiplicative.toAdd h) x'
      exact Subtype.ext <|
        (ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ _ τ x).trans <|
          (ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ _ τ x').symm.trans
            (congrArg Subtype.val hx')
    exact (y1TwistedGaloisAction_apply L (p ^ s) h4 τ t).trans <|
      (congrArg (fun z ↦ Multiplicative.toAdd
          (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ ((p ^ s : ℕ) : ℤ) τ) z)
        ((congrArg (fun u ↦ y1DiamondPicAut L (p ^ s) h4 u t) h1).trans
          (y1DiamondPicAut_one L (p ^ s) h4 t))).trans (h2 t)
  · intro σ hσ t
    have hρσ : ∀ x, red (Multiplicative.toAdd (ρ σ) x).1 = V (D (red x.1)) := fun x ↦
      (congrArg (fun z ↦ red z.1) (y1TwistedGaloisAction_apply L (p ^ s) h4 σ x)).trans <|
        (congrArg red (ModularInertiaTriviality.coe_galoisActionPicZeroTorsion_apply L h4 hFΩ
          ((p ^ s : ℕ) : ℤ) σ _)).trans <|
          (redPicZero_galoisAction_of_isArithFrob L ℓ h4 Q hℓL hFΩ hFk σ hσ _).trans <|
            congrArg V <|
              (congrArg (fun u ↦ red (y1DiamondPicAut L (p ^ s) h4 u x).1)
                (modCycloCharHom_isArithFrobAt hℓ.out hℓL Q hσ)).trans <|
                (congrArg red (coe_y1DiamondPicAut_apply L (p ^ s) h4 u_ℓ x)).trans
                  (redPicZero_diamondAut L ℓ h4 hℓL Q hFΩ hFk u_ℓ x.1)
    have ha : red (Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ σ) t)).1 =
        V (D (V (D (red t.1)))) :=
      (hρσ _).trans (congrArg (fun z ↦ V (D z)) (hρσ t))
    have hb : red (y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ.out hcop (Multiplicative.toAdd (ρ σ) t)).1 =
        F (V (D (red t.1))) + V (D (V (D (red t.1)))) :=
      (redPicZero_heckeSpan₂₁ L ℓ (p ^ s) hL h4 hℓL hps Q hFk _).trans
        (congrArg₂ (· + ·) (congrArg F (hρσ t)) (congrArg (fun z ↦ V (D z)) (hρσ t)))
    have hc : red (y1DiamondPicAut L (p ^ s) h4 u_ℓ t).1 = D (red t.1) :=
      (congrArg red (coe_y1DiamondPicAut_apply L (p ^ s) h4 u_ℓ t)).trans
        (redPicZero_diamondAut L ℓ h4 hℓL Q hFΩ hFk u_ℓ t.1)
    have hzero : red (Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ σ) t) -
          y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ.out hcop (Multiplicative.toAdd (ρ σ) t) +
          ℓ • y1DiamondPicAut L (p ^ s) h4 u_ℓ t).1 =
        red (0 : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker ((p ^ s : ℕ) : ℤ)).1 :=
      (igusa_quadratic_red_zero red V F D ℓ
        (fun z ↦ (y1FrobPicEnd_comp_y1VerPicEnd L ℓ h4 Q hFk z).1) ha hb hc).trans
        (map_zero red).symm
    exact redPicZero_primePow_torsion_injective_good L ℓ h4 Q hℓL hFΩ hFk p s hℓLp hzero

private def addEquivActionToZModLinearEquiv {G T : Type*} [Group G] [AddCommGroup T]
    (n : ℕ) [NeZero n] [Module (ZMod n) T] (ρ : G →* Multiplicative (AddAut T)) :
    G →* (T ≃ₗ[ZMod n] T) where
  toFun g := ModularSymbolFreeness.addEquivToZModLinearEquiv n (Multiplicative.toAdd (ρ g))
  map_one' := by
    apply LinearEquiv.ext; intro t
    exact (ModularSymbolFreeness.addEquivToZModLinearEquiv_apply n _ t).trans
      (by rw [map_one]; rfl)
  map_mul' g₁ g₂ := by
    apply LinearEquiv.ext; intro t
    rw [ModularSymbolFreeness.addEquivToZModLinearEquiv_apply, mul_apply_eq_comp,
      ModularSymbolFreeness.addEquivToZModLinearEquiv_apply,
      ModularSymbolFreeness.addEquivToZModLinearEquiv_apply, map_mul]; rfl

private theorem ker_addEquivActionToZModLinearEquiv {G T : Type*} [Group G] [AddCommGroup T]
    (n : ℕ) [NeZero n] [Module (ZMod n) T] (ρ : G →* Multiplicative (AddAut T)) :
    (addEquivActionToZModLinearEquiv n ρ).ker = ρ.ker := by
  ext g; simp only [MonoidHom.mem_ker]
  constructor
  · intro hg
    apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
    have ht := LinearEquiv.congr_fun hg t
    exact (ModularSymbolFreeness.addEquivToZModLinearEquiv_apply n _ t).symm.trans ht
  · intro hg
    apply LinearEquiv.ext; intro t
    exact (ModularSymbolFreeness.addEquivToZModLinearEquiv_apply n _ t).trans (by rw [hg]; rfl)

/-- **Unconditional weight-two `p^s`-torsion Galois–Hecke–Igusa realization**: for every level
`L ≥ 5`, exponent `s`, and prime `p`, the `p^s`-torsion `Pic⁰(Y₁(L)_{ℚ̄})[p^s]` equipped with the
cyclotomic-diamond twisted Galois action `y1TwistedGaloisAction`, the Hecke span `y1HeckePicEnd`,
and the diamond automorphisms `y1DiamondPicAut` satisfies
`ModularSymbolFreeness.HasWeightTwoTorsionRealization L s p` with zero extra hypotheses under
standard Lean axioms. -/
theorem hasWeightTwoTorsionRealization_unconditional (L s p : ℕ) [NeZero L] (hL : 5 ≤ L)
    (hp : p.Prime) :
    ModularSymbolFreeness.HasWeightTwoTorsionRealization L s p := by
  have h4 : 4 ≤ L := by omega
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  have _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) := isDomain_y1CoordRing_algClosure L h4
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let T := AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker ((p ^ s : ℕ) : ℤ)
  let _ : Module (ZMod (p ^ s)) T := ModularCurveDescent.zmodModuleTorsionBy (p ^ s)
  let _ : Finite T := finite_picZeroY1_torsionBy L (p ^ s) hL h4 hps
  let ρ_tw := y1TwistedGaloisAction L (p ^ s) h4
  let ρ_T : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (T ≃ₗ[ZMod (p ^ s)] T) :=
    addEquivActionToZModLinearEquiv (p ^ s) ρ_tw
  have hρT (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : T) :
      ρ_T g x = Multiplicative.toAdd (ρ_tw g) x :=
    ModularSymbolFreeness.addEquivToZModLinearEquiv_apply (p ^ s) (Multiplicative.toAdd (ρ_tw g)) x
  have hker_eq : ρ_T.ker = ρ_tw.ker := ker_addEquivActionToZModLinearEquiv (p ^ s) ρ_tw
  have hopen : IsOpen (ρ_T.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    rw [hker_eq]
    have hle : (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
        ((p ^ s : ℕ) : ℤ)).ker ⊓ (modCycloCharHom L).ker ≤ ρ_tw.ker := by
      intro g hg
      have h1 : ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ
          ((p ^ s : ℕ) : ℤ) g = 1 := MonoidHom.mem_ker.mp hg.1
      have h2 : modCycloCharHom L g = 1 := MonoidHom.mem_ker.mp hg.2
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
      exact (y1TwistedGaloisAction_apply L (p ^ s) h4 g t).trans <|
        (congrArg (fun z ↦ Multiplicative.toAdd
            (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ ((p ^ s : ℕ) : ℤ) g) z)
          ((congrArg (fun u ↦ y1DiamondPicAut L (p ^ s) h4 u t) h2).trans
            (y1DiamondPicAut_one L (p ^ s) h4 t))).trans
          (congrArg (fun f : Multiplicative (AddAut _) ↦ Multiplicative.toAdd f t) h1)
    exact Subgroup.isOpen_mono hle
      ((isOpen_ker_y1GaloisActionPicZeroTorsion L (p ^ s) hL h4 hps).inter
        (isOpen_ker_modCycloCharHom L))
  refine ⟨T, inferInstance, inferInstance, inferInstance,
    picZeroY1EquivDualSymbols L (p ^ s) hL h4 hps, ρ_T,
    fun ℓ hℓ hℓLp ↦
      have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
      y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ
        (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)),
    fun ℓ hℓ hℓLp ↦
      (y1DiamondPicAut L (p ^ s) h4
        (ZMod.unitOfCoprime ℓ
          (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)))).toAddMonoidHom,
    hopen, fun ℓ hℓ hℓLp ↦ ?_⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓL : ¬ ℓ ∣ L := fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  refine ⟨picZeroY1EquivDualSymbols_hecke L ℓ (p ^ s) hL h4 hℓ hℓL hps,
    picZeroY1EquivDualSymbols_diamond L (p ^ s) hL h4 hps (ZMod.unitOfCoprime ℓ hcop),
    fun g t ↦
      (hρT g _).trans <|
        (y1TwistedGaloisAction_apply L (p ^ s) h4 g _).trans <|
          (congrArg (fun z ↦ Multiplicative.toAdd
              (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ ((p ^ s : ℕ) : ℤ) g) z)
            (y1Diamond_comm_hecke L ℓ (p ^ s) hL h4 hℓ hℓL hps (modCycloCharHom L g) t)).trans <|
            (y1GaloisAction_comm_hecke L ℓ (p ^ s) hL h4 hℓ hcop g _).trans <|
              congrArg (y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ hcop)
                ((y1TwistedGaloisAction_apply L (p ^ s) h4 g t).symm.trans (hρT g t).symm),
    fun g t ↦
      (hρT g _).trans <|
        (y1TwistedGaloisAction_apply L (p ^ s) h4 g _).trans <|
          (congrArg (fun z ↦ Multiplicative.toAdd
              (ModularInertiaTriviality.galoisActionPicZeroTorsion L h4 hFΩ ((p ^ s : ℕ) : ℤ) g) z)
            ((y1DiamondPicAut_mul L (p ^ s) h4 _ _ t).symm.trans <|
              (congrArg (fun u ↦ y1DiamondPicAut L (p ^ s) h4 u t)
                (mul_comm (modCycloCharHom L g) _)).trans
                (y1DiamondPicAut_mul L (p ^ s) h4 _ _ t))).trans <|
            (y1GaloisAction_comm_diamond L (p ^ s) h4 _ g _).trans <|
              congrArg (y1DiamondPicAut L (p ^ s) h4 (ZMod.unitOfCoprime ℓ hcop))
                ((y1TwistedGaloisAction_apply L (p ^ s) h4 g t).symm.trans (hρT g t).symm),
    fun Q _ _ ↦ ?_⟩
  have hig := y1TwistedGaloisAction_igusa L s p ℓ hL h4 hp hℓLp Q
  refine ⟨hker_eq.symm ▸ hig.1, fun σ hσ t ↦ ?_⟩
  have h1 : ρ_T σ (ρ_T σ t) =
      Multiplicative.toAdd (ρ_tw σ) (Multiplicative.toAdd (ρ_tw σ) t) :=
    (hρT σ _).trans (congrArg (fun z ↦ Multiplicative.toAdd (ρ_tw σ) z) (hρT σ t))
  have h2 : y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ hcop (ρ_T σ t) =
      y1HeckePicEnd L ℓ (p ^ s) hL h4 hℓ hcop (Multiplicative.toAdd (ρ_tw σ) t) :=
    congrArg _ (hρT σ t)
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) h1 h2) rfl).trans (hig.2 σ hσ t)

/-- **Unconditional `𝔭`-adic Galois representations attached to weight `k ≥ 2` cuspidal newforms**:
for every level `N ≥ 1`, weight `k ≥ 2`, cuspidal newform `f` of level `N` and weight `k`, and
height-one prime `𝔭` of `𝓞 K_f`, there exists an entrywise continuous, totally odd, absolutely
irreducible Galois representation `ρ : Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})` unramified outside `N` and `𝔭`
whose Frobenius trace and determinant at every good prime `ℓ ∤ N` with `(ℓ : 𝓞 K_f) ∉ 𝔭` equal
`a_ℓ(f)` and `χ_f(ℓ) ℓ^{k - 1}`, proved with zero extra hypotheses strictly under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem exists_galoisRep_adicCompletion_unconditional {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) :=
  ModularSymbolFreeness.exists_galoisRep_adicCompletion_of_galoisPicZero_data f hk 𝔭
    fun L s _ hL _ ↦
      hasWeightTwoTorsionRealization_unconditional L s (residuePrime 𝔭) hL (prime_residuePrime 𝔭)

end UnconditionalTorsionAndGalois

/-! ### 3. Ground Instantiations and Drop-One Sharpness Counterexamples -/

section GroundAndSharpness

/-- Closed ground instantiation of `hasWeightTwoTorsionRealization_unconditional` at `L = 5`,
`s = 1`, `p = 2` (confirming full coverage of the even prime `p = 2`). -/
theorem hasWeightTwoTorsionRealization_ground_5_1_2 :
    ModularSymbolFreeness.HasWeightTwoTorsionRealization 5 1 2 :=
  hasWeightTwoTorsionRealization_unconditional 5 1 2 le_rfl Nat.prime_two

/-- Closed ground instantiation of `hasWeightTwoTorsionRealization_unconditional` at `L = 5`,
`s = 1`, `p = 3` (confirming full coverage of `p = 3`). -/
theorem hasWeightTwoTorsionRealization_ground_5_1_3 :
    ModularSymbolFreeness.HasWeightTwoTorsionRealization 5 1 3 :=
  hasWeightTwoTorsionRealization_unconditional 5 1 3 le_rfl Nat.prime_three

/-- Closed ground instantiation of `hasWeightTwoTorsionRealization_unconditional` at `L = 11`,
`s = 2`, `p = 5`. -/
theorem hasWeightTwoTorsionRealization_ground_11_2_5 :
    ModularSymbolFreeness.HasWeightTwoTorsionRealization 11 2 5 :=
  hasWeightTwoTorsionRealization_unconditional 11 2 5 (by omega) Nat.prime_five

/-- Drop-one sharpness of the cyclotomic-diamond twist: in `ZMod 5`, `(V, F, δ, T, ℓ) = (2, 4, 2,
3, 3)` satisfies `V * F = ℓ`, `T = F + V * δ`, and the twisted quadratic relation
`(V * δ)² - T * (V * δ) + ℓ * δ = 0`, whereas the untwisted quadratic relation
`V² - T * V + ℓ * δ = 0` fails (`(V² - ℓ) * (1 - δ) ≠ 0`). -/
theorem untwisted_igusa_sharpness_nontrivial_diamond :
    ∃ (V F δ T ℓ : ZMod 5),
      V * F = ℓ ∧ T = F + V * δ ∧ (V * δ) ^ 2 - T * (V * δ) + ℓ * δ = 0 ∧
        V ^ 2 - T * V + ℓ * δ ≠ 0 := by
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  refine ⟨2, 4, 2, 3, 3, ?_, ?_, ?_, ?_⟩
  · calc (2 : ZMod 5) * 4 = 3 + 5 := by ring
      _ = 3 := by rw [h5, add_zero]
  · calc (3 : ZMod 5) = 3 + 5 := by rw [h5, add_zero]
      _ = 4 + 2 * 2 := by ring
  · calc ((2 : ZMod 5) * 2) ^ 2 - 3 * (2 * 2) + 3 * 2 = 2 * 5 := by ring
      _ = 0 := by rw [h5, mul_zero]
  · intro h
    have h4 : ((4 : ℕ) : ZMod 5) = 0 := by
      have heq : (2 : ZMod 5) ^ 2 - 3 * 2 + 3 * 2 = ((4 : ℕ) : ZMod 5) := by
        push_cast; ring
      exact heq.symm.trans h
    have hval := congrArg ZMod.val h4
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    omega

/-- Drop-one sharpness of the prime-to-`p` good-reduction hypothesis `¬ ℓ ∣ L * p`: when `ℓ = p = 2`
and `L = 5`, `ℓ ∤ L` holds yet `ℓ ∣ L * p`. -/
theorem good_reduction_sharpness_bad_char :
    ∃ (L p ℓ : ℕ), 5 ≤ L ∧ p.Prime ∧ ℓ.Prime ∧ ¬ ℓ ∣ L ∧ ℓ ∣ L * p :=
  ⟨5, 2, 2, le_rfl, Nat.prime_two, Nat.prime_two, by omega, ⟨5, by omega⟩⟩

/-- Drop-one sharpness of the prime-to-`L` good-reduction hypothesis `¬ ℓ ∣ L * p`: when `ℓ = L = 5`
and `p = 2`, `ℓ ∤ p` holds yet `ℓ ∣ L * p` and `ℓ` is not a unit modulo `L`. -/
theorem good_reduction_sharpness_bad_level :
    ∃ (L p ℓ : ℕ), 5 ≤ L ∧ p.Prime ∧ ℓ.Prime ∧ ¬ ℓ ∣ p ∧ ℓ ∣ L * p ∧ ¬ IsUnit (ℓ : ZMod L) :=
  ⟨5, 2, 5, le_rfl, Nat.prime_two, Nat.prime_five, by omega, ⟨2, by omega⟩, by
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [ZMod.natCast_self]; exact not_isUnit_zero⟩

end GroundAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
