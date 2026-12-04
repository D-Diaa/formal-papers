module

public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.SurjectivitySynthesis
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ProjectiveGaloisSymbol
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.SymbolSynthesis
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Matsumoto–Milnor $K_2$ Equivalences and All-Prime-Power Global Galois Symbol Surjectivity

Following H. Matsumoto (*Ann. Sci. Éc. Norm. Supér.* (4) **2** (1969), 1–62), J. Tate (*Invent.
Math.* **36** (1976), 257–274, Theorems 3.2 and 5.1), and C. Soulé (*Invent. Math.* **55** (1979),
251–295, §II.1), this module establishes unconditionally under standard Lean axioms alone
(`propext`, `Classical.choice`, `Quot.sound`) without importing `SouleEtaleChern`:

1. **Matsumoto–Milnor $K_2$ equivalences & Galois symbol carrier comparisons (`Type u`)**:
   canonical additive group isomorphisms `milnorKGroupTwoAddEquivAlgebraicK2 F` and
   `cgsMilnorK2AddEquivAlgebraicK2 F` over any field `F : Type u`, together with the degree-`2`
   continuous Galois cohomology comparisons `kummerTensorSquareH2EquivCgs F m` and
   `tateMuTensorTwoH2EquivCgs F m` intertwining `ProjectiveGaloisSymbol.galoisSymbolUnmod`,
   `TateGaloisSymbol.galoisSymbol`, and `EtaleCohomology.ContinuousGaloisSymbol.tateGaloisSymbol`.
2. **Simultaneous Dedekind uniformizers & universe-polymorphic odd-prime single-symbol
   surjectivity**: Chinese Remainder Theorem uniformizers on finite sets of height-one primes,
   archimedean Brauer vanishing for odd torsion, tamely bounded local Kummer irreducibility,
   Albert–Brauer–Hasse–Noether reciprocity, cup-product projection descent from $F(\zeta_\ell)$ to
   $F$, and `AdjoinRoot` small-copy transport prove single-symbol surjectivity of
   `tateGaloisSymbolMod`, `galoisSymbolUnmod`, and `galoisSymbol` at every odd prime $\ell \ne 2$
   over every number field `F : Type u`.
3. **Discrete Bockstein induction & unconditional all-prime-power surjectivity (`Type u`)**:
   discrete degree-`2` short-exact cocycle lifting and the equivariant Bockstein sequence
   $0 \to \mu_\ell^{\otimes 2} \to \mu_{\ell^{n+1}}^{\otimes 2} \to \mu_{\ell^n}^{\otimes 2} \to 0$
   promote surjectivity unconditionally to **all** prime powers $\ell^n$ ($n \in \mathbb{N}$,
   $\ell \ne 2$ prime) across all number fields `F : Type u`.

## Main declarations

* `milnorKGroupTwoAddEquivAlgebraicK2`, `cgsMilnorK2AddEquivAlgebraicK2`,
  `kummerTensorSquareEquivCgs`, `kummerTensorSquareH2EquivCgs`, `tateMuTensorTwoH2EquivCgs`.
* `exists_intValuation_neg_one_on_finset`, `exists_unit_valuation_neg_one_on_finset`,
  `infiniteInvAt_eq_zero_of_odd_torsion`, `irreducible_X_pow_sub_C_adicCompletion_of_base_val`,
  `exists_kummerBrauerClass_base_right_of_oddPrime`,
  `exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime`,
  `exists_symbol₂_galoisSymbolUnmod_eq_of_oddPrime`, `surjective_galoisSymbol_of_oddPrime`.
* `exists_explicitCoeff2_eq_of_discrete_shortExact`, `muTensorTwoPrimeBocksteinIncl`,
  `surjective_tateGaloisSymbol_prime_pow`, `surjective_tateGaloisSymbolMod_prime_pow`,
  `surjective_galoisSymbolUnmod_prime_pow`, `surjective_galoisSymbol_prime_pow`.

-/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open Polynomial IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField MilnorKTheory TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol hiding
  MilnorK2 MilnorK2Mod MuTensorTwo KummerTensorSquare instAddCommGroupKummerTensorSquare
open scoped AdicCompletionExtension PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol NumberField
open scoped TensorProduct WithZero

open PaperLib PaperLib.TateGaloisSymbol PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg

namespace PaperLib.NumberTheory.Iwasawa.PrimePowerSymbol

attribute [local instance]
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.smulCommClass_zmod_galois_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instModuleZModCohomKummerTensorSquare

universe u v

/-! ### 1. Matsumoto–Milnor $K_2$ Equivalences and Galois Symbol Carrier Comparisons -/

section MatsumotoComparisons

private theorem isTauCetiSteinbergSymbol_milnorSym (F : Type u) [Field F] :
    TauCeti.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (Additive.ofMul (Algebra.KTheory.milnorSym a b))) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ by rw [Algebra.KTheory.milnorSym_mul_left, ofMul_mul, ofAdd_add],
    fun a b₁ b₂ ↦ by rw [Algebra.KTheory.milnorSym_mul_right, ofMul_mul, ofAdd_add],
    fun a h ↦ ?_⟩
  have hab : (a : F) + (Units.mk0 (1 - (a : F)) h : F) = 1 := by
    rw [Units.val_mk0, add_sub_cancel]
  rw [Algebra.KTheory.isSteinbergSymbol_milnorSym.of_add_eq_one hab, ofMul_one, ofAdd_zero]

private theorem isKTheorySteinbergSymbol_symbol₂ (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) where
  map_mul_left u₁ u₂ b := by rw [MilnorKTheory.symbol₂_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [MilnorKTheory.symbol₂_mul_right, ofAdd_add]
  steinberg a ha := by
    have hab : (a : F) + (Units.mk0 (1 - (a : F)) ha : F) = 1 := by
      rw [Units.val_mk0, add_sub_cancel]
    rw [MilnorKTheory.symbol₂_eq_zero_of_add_eq_one hab, ofAdd_zero]

private def milnorKGroupTwoToAlgebraicK2Hom (F : Type u) [Field F] :
    MilnorKTheory.MilnorKGroup F 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  (MilnorKTheory.steinbergSymbolAddEquiv F (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))).symm
    ⟨fun a b ↦ Multiplicative.ofAdd (Additive.ofMul (Algebra.KTheory.milnorSym a b)),
      isTauCetiSteinbergSymbol_milnorSym F⟩

private theorem milnorKGroupTwoToAlgebraicK2Hom_symbol₂ (F : Type u) [Field F] (a b : Fˣ) :
    milnorKGroupTwoToAlgebraicK2Hom F (MilnorKTheory.symbol₂ a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
  dsimp only [milnorKGroupTwoToAlgebraicK2Hom]
  rw [MilnorKTheory.steinbergSymbolAddEquiv_symm_apply_symbol₂, toAdd_ofAdd]

private def algebraicK2ToMilnorKGroupTwoHom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ MilnorKTheory.MilnorKGroup F 2 where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isKTheorySteinbergSymbol_symbol₂ F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

private theorem algebraicK2ToMilnorKGroupTwoHom_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2ToMilnorKGroupTwoHom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      MilnorKTheory.symbol₂ a b := by
  dsimp only [algebraicK2ToMilnorKGroupTwoHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

private theorem additiveAlgebraicK2_hom_ext {F : Type u} {B : Type v} [Field F] [AddCommGroup B]
    {f g : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ B}
    (h : ∀ a b : Fˣ,
      f (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
        g (Additive.ofMul (Algebra.KTheory.milnorSym a b))) :
    f = g := by
  let fMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (f (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  let gMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (g (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hMul : fMul = gMul :=
    Algebra.KTheory.AlgebraicK2.hom_ext fun a b ↦ congrArg Multiplicative.ofAdd (h a b)
  ext z
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun hMul (Additive.toMul z))

/-- **Canonical Matsumoto–Milnor Additive Isomorphism**
`MilnorKTheory.MilnorKGroup F 2 ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` over any
field `F : Type u`. -/
def milnorKGroupTwoAddEquivAlgebraicK2 (F : Type u) [Field F] :
    MilnorKTheory.MilnorKGroup F 2 ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  AddMonoidHom.toAddEquiv
    (milnorKGroupTwoToAlgebraicK2Hom F)
    (algebraicK2ToMilnorKGroupTwoHom F)
    (MilnorKTheory.hom_ext_symbol₂ fun a b ↦ by
      rw [AddMonoidHom.comp_apply, milnorKGroupTwoToAlgebraicK2Hom_symbol₂,
        algebraicK2ToMilnorKGroupTwoHom_milnorSym, AddMonoidHom.id_apply])
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, algebraicK2ToMilnorKGroupTwoHom_milnorSym,
        milnorKGroupTwoToAlgebraicK2Hom_symbol₂, AddMonoidHom.id_apply])

/-- Forward evaluation of `milnorKGroupTwoAddEquivAlgebraicK2 F` on `symbol₂ a b`. -/
@[scoped simp]
theorem milnorKGroupTwoAddEquivAlgebraicK2_symbol₂ (F : Type u) [Field F] (a b : Fˣ) :
    milnorKGroupTwoAddEquivAlgebraicK2 F (MilnorKTheory.symbol₂ a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) :=
  by exact milnorKGroupTwoToAlgebraicK2Hom_symbol₂ F a b

/-- Inverse evaluation of `milnorKGroupTwoAddEquivAlgebraicK2 F` on `milnorSym a b`. -/
@[scoped simp]
theorem milnorKGroupTwoAddEquivAlgebraicK2_symm_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    (milnorKGroupTwoAddEquivAlgebraicK2 F).symm (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      MilnorKTheory.symbol₂ a b :=
  by exact algebraicK2ToMilnorKGroupTwoHom_milnorSym F a b

private theorem isKTheorySteinbergSymbol_cgsMilnorSymb (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (milnorSymb F a b)) where
  map_mul_left u₁ u₂ b := by rw [milnorSymb_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [milnorSymb_mul_right, ofAdd_add]
  steinberg a ha := by
    have hab : (a : F) + (Units.mk0 (1 - (a : F)) ha : F) = 1 := by
      rw [Units.val_mk0, add_sub_cancel]
    rw [milnorSymb_eq_zero_of_add_eq_one hab, ofAdd_zero]

private def cgsMilnorK2ToAlgebraicK2Hom (F : Type u) [Field F] :
    ContinuousGaloisSymbol.MilnorK2 F →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  ContinuousGaloisSymbol.MilnorK2.liftSymb
    (AddMonoidHom.mk'
      (fun a ↦ AddMonoidHom.mk'
        (fun b ↦ Additive.ofMul (Algebra.KTheory.milnorSym a.toMul b.toMul))
        fun b₁ b₂ ↦ by rw [toMul_add, Algebra.KTheory.milnorSym_mul_right, ofMul_mul])
      fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ by
        rw [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply,
          AddMonoidHom.mk'_apply, toMul_add, Algebra.KTheory.milnorSym_mul_left, ofMul_mul])
    fun a b hab ↦ by
      change Additive.ofMul (Algebra.KTheory.milnorSym a b) = 0
      rw [Algebra.KTheory.isSteinbergSymbol_milnorSym.of_add_eq_one hab, ofMul_one]

private def algebraicK2ToCgsMilnorK2Hom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ ContinuousGaloisSymbol.MilnorK2 F where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isKTheorySteinbergSymbol_cgsMilnorSymb F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- **Matsumoto Additive Isomorphism** between `ContinuousGaloisSymbol.MilnorK2 F` and
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` over any field `F : Type u`. -/
def cgsMilnorK2AddEquivAlgebraicK2 (F : Type u) [Field F] :
    ContinuousGaloisSymbol.MilnorK2 F ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  AddMonoidHom.toAddEquiv
    (cgsMilnorK2ToAlgebraicK2Hom F)
    (algebraicK2ToCgsMilnorK2Hom F)
    (ContinuousGaloisSymbol.MilnorK2.hom_ext.mpr fun a b ↦ by
      change algebraicK2ToCgsMilnorK2Hom F (cgsMilnorK2ToAlgebraicK2Hom F (milnorSymb F a b)) =
        milnorSymb F a b
      have h1 : cgsMilnorK2ToAlgebraicK2Hom F (milnorSymb F a b) =
          Additive.ofMul (Algebra.KTheory.milnorSym a b) := rfl
      rw [h1]
      dsimp only [algebraicK2ToCgsMilnorK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd])
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have h1 : algebraicK2ToCgsMilnorK2Hom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
          milnorSymb F a b := by
        dsimp only [algebraicK2ToCgsMilnorK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]
      rw [h1]
      rfl)

/-- Forward evaluation of `cgsMilnorK2AddEquivAlgebraicK2 F` on `milnorSymb F a b`. -/
@[scoped simp]
theorem cgsMilnorK2AddEquivAlgebraicK2_milnorSymb (F : Type u) [Field F] (a b : Fˣ) :
    cgsMilnorK2AddEquivAlgebraicK2 F (milnorSymb F a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
  change cgsMilnorK2ToAlgebraicK2Hom F (milnorSymb F a b) = _
  rfl

private def mkEquivariantAddHom {G : Type*} [Monoid G] {M N : Type*}
    [AddMonoid M] [AddMonoid N] [DistribMulAction G M] [DistribMulAction G N]
    (f : M →+ N) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) : M →+[G] N where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_smul' := hf

private def explicitCoeff2EquivPps {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (e : M ≃+ N) (he : Continuous e) (hesymm : Continuous e.symm)
    (hsmul : ∀ (g : G) (x : M), e (g • x) = g • e x) :
    H2 G M ≃+ H2 G N :=
  explicitMap2Equiv G M G N (ContinuousMulEquiv.refl G) e he hesymm hsmul

private def kummerSquareToCgsHom (F : Type u) [Field F] (m : ℕ) :
    KummerTensorSquare F m →+ ContinuousGaloisSymbol.MuTensorTwo F m :=
  ((TensorProduct.lift (muTensorTwoBilin F m)).comp
    (equivTensorProduct F m).toLinearMap).toAddMonoidHom

private def cgsToKummerSquareBilin (F : Type u) [Field F] (m : ℕ) :
    KummerCoeff F m →ₗ[ZMod m] KummerCoeff F m →ₗ[ZMod m] KummerTensorSquare F m :=
  LinearMap.mk₂ (ZMod m) (tmul F m)
    (fun x₁ x₂ y ↦ add_tmul_kummer F m x₁ x₂ y)
    (fun r x y ↦ smul_tmul_left_zmod F m r x y)
    (fun x y₁ y₂ ↦ tmul_add_kummer F m x y₁ y₂)
    (fun r x y ↦ tmul_smul_right_zmod F m r x y)

private def cgsToKummerSquareHom (F : Type u) [Field F] (m : ℕ) :
    ContinuousGaloisSymbol.MuTensorTwo F m →+ KummerTensorSquare F m :=
  (TensorProduct.lift (cgsToKummerSquareBilin F m)).toAddMonoidHom

/-- Canonical $G_F$-equivariant additive isomorphism between `KummerTensorSquare F m` and
`ContinuousGaloisSymbol.MuTensorTwo F m` for every modulus `m : ℕ`. -/
def kummerTensorSquareEquivCgs (F : Type u) [Field F] (m : ℕ) :
    KummerTensorSquare F m ≃+ ContinuousGaloisSymbol.MuTensorTwo F m :=
  AddMonoidHom.toAddEquiv
    (kummerSquareToCgsHom F m)
    (cgsToKummerSquareHom F m)
    (PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.addMonoidHom_ext F m fun _ _ ↦ rfl)
    (AddMonoidHom.ext fun z ↦
      @ContinuousGaloisSymbol.MuTensorTwo.inductionOn F _ m
        (fun w ↦ (kummerSquareToCgsHom F m).comp (cgsToKummerSquareHom F m) w = w) z
        (fun _ _ ↦ rfl)
        (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]))

/-- Galois equivariance of `kummerTensorSquareEquivCgs F m`. -/
theorem kummerTensorSquareEquivCgs_smul (F : Type u) [Field F] (m : ℕ)
    (g : AbsoluteGaloisGroup F) (z : KummerTensorSquare F m) :
    kummerTensorSquareEquivCgs F m (g • z) = g • kummerTensorSquareEquivCgs F m z := by
  exact PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.inductionOn F m
    (motive := fun w ↦
      kummerTensorSquareEquivCgs F m (g • w) = g • kummerTensorSquareEquivCgs F m w) z
    (fun x y ↦ by
      rw [smul_tmul]
      exact (muTensorTwoPairing_smul g x y).symm)
    (fun a b ha hb ↦ by rw [smul_add, map_add, map_add, smul_add, ha, hb])

/-- Canonical degree-`2` Galois cohomology isomorphism intertwining `KummerTensorSquare F m` and
`ContinuousGaloisSymbol.MuTensorTwo F m`. -/
def kummerTensorSquareH2EquivCgs (F : Type u) [Field F] (m : ℕ) :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) ≃+
      H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m) :=
  explicitCoeff2EquivPps (kummerTensorSquareEquivCgs F m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (kummerTensorSquareEquivCgs_smul F m)

/-- `kummerTensorSquareH2EquivCgs F m` carries `galoisSymbolUnmod F m hm (symbol₂ a b)` to
`tateGaloisSymbol F m hm (milnorSymb F a b)`. -/
theorem kummerTensorSquareH2EquivCgs_galoisSymbolUnmod_symbol₂ (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerTensorSquareH2EquivCgs F m (galoisSymbolUnmod F m hm (MilnorKTheory.symbol₂ a b)) =
      tateGaloisSymbol F m hm (milnorSymb F a b) := by
  rw [galoisSymbolUnmod_symbol₂, kummerCupSymbol_def,
    tateGaloisSymbol_milnorSymb_eq_explicitCup11]
  have heqv : kummerTensorSquareH2EquivCgs F m
      (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
        (kummerTensorPairing_smul F m) (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) =
    explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)
      (mkEquivariantAddHom (kummerTensorSquareEquivCgs F m).toAddMonoidHom
        (kummerTensorSquareEquivCgs_smul F m)) continuous_of_discreteTopology
      (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
        (kummerTensorPairing_smul F m) (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) := by
    dsimp only [kummerTensorSquareH2EquivCgs, explicitCoeff2EquivPps]
    refine (explicitMap2Equiv_apply (AbsoluteGaloisGroup F) (KummerTensorSquare F m)
      (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m)
      (ContinuousMulEquiv.refl (AbsoluteGaloisGroup F)) (kummerTensorSquareEquivCgs F m) _ _ _
      _).trans ?_
    rw [explicitCoeff2_eq_explicitMap2]
    rfl
  rw [heqv]
  have hnat := explicitCup11_naturality_discrete (AbsoluteGaloisGroup F)
    (KummerCoeff F m) (KummerCoeff F m) (KummerTensorSquare F m)
    (KummerCoeff F m) (KummerCoeff F m)
    (ContinuousGaloisSymbol.MuTensorTwo F m)
    (kummerTensorPairing F m) (kummerTensorPairing_smul F m)
    (muTensorTwoPairing F m) (fun γ x y ↦ muTensorTwoPairing_smul γ x y)
    (DistribMulActionHom.id _) (DistribMulActionHom.id _)
    (mkEquivariantAddHom (kummerTensorSquareEquivCgs F m).toAddMonoidHom
      (kummerTensorSquareEquivCgs_smul F m))
    (fun _ _ ↦ rfl) (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd
  rw [hnat, explicitCoeff1_id]
  rfl

private def tateToCgsMuTensorTwoHom (F : Type u) [Field F] (m : ℕ) :
    TateCupSteinberg.MuTensorTwo F m →+
      ContinuousGaloisSymbol.MuTensorTwo F m :=
  TateCupSteinberg.muTensorTwoLift (muTensorTwoPairing F m)

private lemma tatePairing_zmod_smul_left (F : Type u) [Field F] (m : ℕ) [NeZero m] (c : ZMod m)
    (x y : KummerCoeff F m) :
    TateCupSteinberg.muTensorTwoPairing F m (c • x) y =
      c • TateCupSteinberg.muTensorTwoPairing F m x y := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, AddMonoidHom.nsmul_apply,
    ← Nat.cast_smul_eq_nsmul (ZMod m) c.val]

private lemma tatePairing_zmod_smul_right (F : Type u) [Field F] (m : ℕ) [NeZero m] (c : ZMod m)
    (x y : KummerCoeff F m) :
    TateCupSteinberg.muTensorTwoPairing F m x (c • y) =
      c • TateCupSteinberg.muTensorTwoPairing F m x y := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod m) c.val]

private def cgsToTateMuTensorTwoHom (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    ContinuousGaloisSymbol.MuTensorTwo F m →+
      TateCupSteinberg.MuTensorTwo F m :=
  (TensorProduct.lift
    (LinearMap.mk₂ (ZMod m) (fun x y ↦ TateCupSteinberg.muTensorTwoPairing F m x y)
      (fun x₁ x₂ y ↦ by rw [map_add, AddMonoidHom.add_apply])
      (tatePairing_zmod_smul_left F m)
      (fun x y₁ y₂ ↦ map_add _ y₁ y₂)
      (tatePairing_zmod_smul_right F m))).toAddMonoidHom

private def tateMuTensorTwoEquivCgs (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    TateCupSteinberg.MuTensorTwo F m ≃+
      ContinuousGaloisSymbol.MuTensorTwo F m :=
  AddMonoidHom.toAddEquiv
    (tateToCgsMuTensorTwoHom F m)
    (cgsToTateMuTensorTwoHom F m)
    (TateCupSteinberg.muTensorTwoLift_unique fun x y ↦ by
      dsimp only [AddMonoidHom.comp_apply, tateToCgsMuTensorTwoHom]
      rw [TateCupSteinberg.muTensorTwoLift_pairing]
      rfl)
    (AddMonoidHom.ext fun z ↦
      @ContinuousGaloisSymbol.MuTensorTwo.inductionOn F _ m
        (fun w ↦ (tateToCgsMuTensorTwoHom F m).comp (cgsToTateMuTensorTwoHom F m) w = w) z
        (fun x y ↦ by
          change tateToCgsMuTensorTwoHom F m (TateCupSteinberg.muTensorTwoPairing F m x y) =
            muTensorTwoPairing F m x y
          exact TateCupSteinberg.muTensorTwoLift_pairing (muTensorTwoPairing F m) x y)
        (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]))

private theorem tateMuTensorTwoEquivCgs_smul (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (g : AbsoluteGaloisGroup F) (z : TateCupSteinberg.MuTensorTwo F m) :
    tateMuTensorTwoEquivCgs F m (g • z) = g • tateMuTensorTwoEquivCgs F m z :=
  TateCupSteinberg.muTensorTwoLift_smul
    (muTensorTwoPairing F m) (fun γ x y ↦ muTensorTwoPairing_smul γ x y) g z

/-- Canonical degree-`2` Galois cohomology isomorphism intertwining
`TateCupSteinberg.MuTensorTwo F m` and `ContinuousGaloisSymbol.MuTensorTwo F m`. -/
def tateMuTensorTwoH2EquivCgs (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) ≃+
      H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m) :=
  explicitCoeff2EquivPps (tateMuTensorTwoEquivCgs F m)
    continuous_of_discreteTopology continuous_of_discreteTopology (tateMuTensorTwoEquivCgs_smul F m)

/-- Compatibility of `tateMuTensorTwoH2EquivCgs F m` with `TateGaloisSymbol.galoisSymbol`. -/
theorem tateMuTensorTwoH2EquivCgs_galoisSymbol_symbol (F : Type u) [Field F] (m : ℕ)
    [NeZero m] (hm : IsUnit (m : F)) (a b : Fˣ) :
    tateMuTensorTwoH2EquivCgs F m
        (TateGaloisSymbol.galoisSymbol F m hm (MilnorK2Mod.symbol m a b)) =
      tateGaloisSymbolMod F m hm (milnorSymbMod F m a b) := by
  rw [TateGaloisSymbol.galoisSymbol_symbol, TateCupSteinberg.kummerCup_def,
    tateGaloisSymbolMod_milnorSymbMod,
    kummerCupSymb_eq_explicitCup11 F m hm
      (ContinuousGaloisSymbol.MuTensorTwo F m)
      (muTensorTwoPairing F m) muTensorTwoPairing_smul a b]
  have heqv : tateMuTensorTwoH2EquivCgs F m
      (TateCupSteinberg.cupClasses F m (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) =
    explicitCoeff2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m)
      (mkEquivariantAddHom (tateMuTensorTwoEquivCgs F m).toAddMonoidHom
        (tateMuTensorTwoEquivCgs_smul F m)) continuous_of_discreteTopology
      (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (TateCupSteinberg.MuTensorTwo F m) (TateCupSteinberg.muTensorTwoPairing F m)
        continuous_of_discreteTopology (TateCupSteinberg.muTensorTwoPairing_smul F m)
        (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) := by
    dsimp only [tateMuTensorTwoH2EquivCgs, explicitCoeff2EquivPps]
    refine (explicitMap2Equiv_apply (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m)
      (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m)
      (ContinuousMulEquiv.refl (AbsoluteGaloisGroup F)) (tateMuTensorTwoEquivCgs F m) _ _ _
      _).trans ?_
    rw [explicitCoeff2_eq_explicitMap2]
    rfl
  rw [heqv]
  have hnat := explicitCup11_naturality_discrete (AbsoluteGaloisGroup F)
    (KummerCoeff F m) (KummerCoeff F m) (TateCupSteinberg.MuTensorTwo F m)
    (KummerCoeff F m) (KummerCoeff F m)
    (ContinuousGaloisSymbol.MuTensorTwo F m)
    (TateCupSteinberg.muTensorTwoPairing F m) (TateCupSteinberg.muTensorTwoPairing_smul F m)
    (muTensorTwoPairing F m) (fun γ x y ↦ muTensorTwoPairing_smul γ x y)
    (DistribMulActionHom.id _) (DistribMulActionHom.id _)
    (mkEquivariantAddHom (tateMuTensorTwoEquivCgs F m).toAddMonoidHom
      (tateMuTensorTwoEquivCgs_smul F m))
    (fun x y ↦ TateCupSteinberg.muTensorTwoLift_pairing (muTensorTwoPairing F m) x y)
    (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd
  rw [hnat, explicitCoeff1_id]
  rfl

end MatsumotoComparisons

/-! ### 2. Simultaneous Uniformizers and Odd-Prime Single-Symbol Surjectivity -/

section OddPrimeSymbol

private lemma exists_mem_not_mem_sq {R : Type u} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    ∃ π : R, π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2 := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  refine ⟨π, ?_, ?_⟩
  · rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem π 1]
    simp [hπ]
  · rw [← v.intValuation_le_pow_iff_mem π 2, hπ, WithZero.exp_le_exp]
    omega

private lemma intValuation_eq_neg_one_of_mem_not_mem_sq {R : Type u} [CommRing R]
    [IsDedekindDomain R] (v : HeightOneSpectrum R) {r : R}
    (hmem : r ∈ v.asIdeal) (hnmem : r ∉ v.asIdeal ^ 2) :
    v.intValuation r = WithZero.exp (-1 : ℤ) := by
  have hr0 : r ≠ 0 := fun h0 ↦ hnmem (h0 ▸ Submodule.zero_mem _)
  have hle : v.intValuation r ≤ WithZero.exp (-1 : ℤ) :=
    (v.intValuation_le_pow_iff_mem r 1).mpr (by rwa [pow_one])
  have hnle : ¬ v.intValuation r ≤ WithZero.exp (-2 : ℤ) :=
    fun h2 ↦ hnmem ((v.intValuation_le_pow_iff_mem r 2).mp h2)
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
    (v.intValuation_ne_zero' ⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩)
  have hk_exp : WithZero.exp (Multiplicative.toAdd k) = v.intValuation r := hk
  rw [← hk_exp, WithZero.exp_le_exp] at hle hnle
  have hkeq : Multiplicative.toAdd k = -1 := by omega
  rw [← hk_exp, hkeq]

/-- **Simultaneous integral Dedekind uniformizer supply**:
for any finite set `T` of height-one primes of a Dedekind domain `R`, there exists `r ≠ 0` in `R`
with `v.intValuation r = WithZero.exp (-1 : ℤ)` for all `v ∈ T`. -/
theorem exists_intValuation_neg_one_on_finset {R : Type u} [CommRing R] [IsDedekindDomain R]
    (T : Finset (HeightOneSpectrum R)) :
    ∃ r : R, r ≠ 0 ∧ ∀ v ∈ T, v.intValuation r = WithZero.exp (-1 : ℤ) := by
  classical
  by_cases hT : T.Nonempty
  · choose π hπ_mem hπ_nmem using fun v : T ↦ exists_mem_not_mem_sq v.1
    have hcop : Pairwise fun v w : T ↦ IsCoprime (v.1.asIdeal ^ 2) (w.1.asIdeal ^ 2) := by
      intro v w hvw
      have hne : v.1.asIdeal ≠ w.1.asIdeal :=
        fun heq ↦ hvw (Subtype.ext (HeightOneSpectrum.ext heq))
      exact (Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne v.1.isMaximal w.1.isMaximal hne)).pow
    let e := Ideal.quotientInfRingEquivPiQuotient (fun v : T ↦ v.1.asIdeal ^ 2) hcop
    obtain ⟨q, hq⟩ := e.surjective (fun v : T ↦ Ideal.Quotient.mk (v.1.asIdeal ^ 2) (π v))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr_mod (v : T) : r - π v ∈ v.1.asIdeal ^ 2 :=
      Ideal.Quotient.eq.mp (congrFun hq v)
    obtain ⟨v₀, hv₀⟩ := hT
    have hr_nmem₀ : r ∉ v₀.asIdeal ^ 2 := fun hmem ↦ by
      have hsub := Ideal.sub_mem (v₀.asIdeal ^ 2) hmem (hr_mod ⟨v₀, hv₀⟩)
      rw [sub_sub_cancel] at hsub
      exact hπ_nmem ⟨v₀, hv₀⟩ hsub
    have hr0 : r ≠ 0 := fun h0 ↦ hr_nmem₀ (h0 ▸ Submodule.zero_mem _)
    refine ⟨r, hr0, fun v hv ↦ intValuation_eq_neg_one_of_mem_not_mem_sq v ?_ ?_⟩
    · have h1 : r - π ⟨v, hv⟩ ∈ v.asIdeal := Ideal.pow_le_self two_ne_zero (hr_mod ⟨v, hv⟩)
      have h2 := Ideal.add_mem v.asIdeal h1 (hπ_mem ⟨v, hv⟩)
      rwa [sub_add_cancel] at h2
    · intro hmem
      have hsub := Ideal.sub_mem (v.asIdeal ^ 2) hmem (hr_mod ⟨v, hv⟩)
      rw [sub_sub_cancel] at hsub
      exact hπ_nmem ⟨v, hv⟩ hsub
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨1, one_ne_zero, fun _ hv ↦ absurd hv (Finset.notMem_empty _)⟩

/-- **Simultaneous fraction-field unit uniformizer supply**. -/
theorem exists_unit_valuation_neg_one_on_finset (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (T : Finset (HeightOneSpectrum R)) :
    ∃ b : Kˣ, ∀ v ∈ T, v.valuation K (b : K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨r, hr0, hr⟩ := exists_intValuation_neg_one_on_finset T
  have hb0 : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr0
  refine ⟨Units.mk0 (algebraMap R K r) hb0, fun v hv ↦ ?_⟩
  rw [Units.val_mk0, v.valuation_of_algebraMap]
  exact hr v hv

/-- **Archimedean Brauer vanishing for odd torsion**. -/
theorem infiniteInvAt_eq_zero_of_odd_torsion (K : Type) [Field K]
    {m : ℕ} (hodd : ¬ 2 ∣ m) (w : InfinitePlace K) {x : Br K} (hx : m • x = 0) :
    infiniteInvAt K w x = 0 := by
  have h2 : (2 : ℤ) • infiniteInvAt K w x = 0 := infiniteInvAt_mem_torsionBy_two K w x
  have hm : (m : ℤ) • infiniteInvAt K w x = 0 := by
    rw [natCast_zsmul, ← map_nsmul, hx, map_zero]
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hbez : (1 : ℤ) = 2 * Nat.gcdA 2 m + (m : ℤ) * Nat.gcdB 2 m := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab 2 m
  calc
    infiniteInvAt K w x = (1 : ℤ) • infiniteInvAt K w x := (one_zsmul _).symm
    _ = (2 * Nat.gcdA 2 m + (m : ℤ) * Nat.gcdB 2 m) • infiniteInvAt K w x := by rw [← hbez]
    _ = Nat.gcdA 2 m • ((2 : ℤ) • infiniteInvAt K w x) +
          Nat.gcdB 2 m • ((m : ℤ) • infiniteInvAt K w x) := by
          rw [add_zsmul, mul_comm (2 : ℤ), mul_zsmul, mul_comm (m : ℤ), mul_zsmul]
    _ = 0 := by rw [h2, hm, smul_zero, smul_zero, add_zero]

private lemma toAdd_normalizedValuation_adicCompletion_of_valuation_neg_one
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {b : Kˣ}
    (hb : v.valuation K (b : K) = WithZero.exp (-1 : ℤ)) :
    Multiplicative.toAdd
        (TauCeti.normalizedValuation (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b)) = 1 := by
  have h := v.coe_normalizedValuation_unitsMap_algebraMap (K := K) b
  rw [hb, ← WithZero.exp_neg, neg_neg] at h
  have h1 : TauCeti.normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b) =
      Multiplicative.ofAdd (1 : ℤ) := WithZero.coe_injective h
  rw [h1, toAdd_ofAdd]

/-- **Tamely bounded local Kummer irreducibility**. -/
theorem irreducible_X_pow_sub_C_adicCompletion_of_base_val
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdeg : Module.finrank F E < ℓ)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) (v : HeightOneSpectrum (𝓞 E))
    {b₀ : Fˣ} (hb₀ : (v.under (𝓞 F)).valuation F (b₀ : F) = WithZero.exp (-1 : ℤ)) :
    Irreducible ((X : (v.adicCompletion E)[X]) ^ ℓ -
      C (algebraMap F (v.adicCompletion E) (b₀ : F))) := by
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let v₀ : HeightOneSpectrum (𝓞 F) := v.under (𝓞 F)
  have _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  let Fv := v₀.adicCompletion F
  let Ev := v.adicCompletion E
  have hζ_Ev : IsPrimitiveRoot (algebraMap E Ev ζ) ℓ :=
    hζ.map_of_injective (algebraMap E Ev).injective
  have he_pos : 0 < TauCeti.ramificationIndex Fv Ev := TauCeti.ramificationIndex_pos
  have he_eq : TauCeti.ramificationIndex Fv Ev = v.asIdeal.ramificationIdx (𝓞 F) :=
    ramificationIndex_adicCompletion v₀ v
  have he_le : v.asIdeal.ramificationIdx (𝓞 F) ≤ Module.finrank F E :=
    Ideal.ramificationIdx_le_finrank_of_numberField (K := F) (F := E) v.asIdeal
  have he_lt : TauCeti.ramificationIndex Fv Ev < ℓ := he_eq ▸ lt_of_le_of_lt he_le hdeg
  have hnot_dvd : ¬ ((ℓ : ℤ) ∣ (TauCeti.ramificationIndex Fv Ev : ℤ)) := fun hdvd ↦
    not_le_of_gt he_lt (Nat.le_of_dvd he_pos (Int.natCast_dvd_natCast.mp hdvd))
  apply TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ_Ev
  intro p hp hpℓ c hc
  have hp_eq : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hpℓ
  subst hp_eq
  have hb_Ev_ne : algebraMap F Ev (b₀ : F) ≠ 0 :=
    (Units.map (algebraMap F Ev).toMonoidHom b₀).ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero] at hc
    exact hb_Ev_ne hc.symm
  let cu : Evˣ := Units.mk0 c hc0
  let bu₀ : Fvˣ := Units.map (algebraMap F Fv : F →* Fv) b₀
  have hcu_pow : cu ^ p = Units.map (algebraMap Fv Ev : Fv →* Ev) bu₀ := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hc, Units.coe_map, Units.coe_map,
      MonoidHom.coe_ofClass, MonoidHom.coe_ofClass]
    exact IsScalarTower.algebraMap_apply F Fv Ev (b₀ : F)
  have hval_lhs : Multiplicative.toAdd (TauCeti.normalizedValuation Ev (cu ^ p)) =
      (p : ℤ) * Multiplicative.toAdd (TauCeti.normalizedValuation Ev cu) := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
  have hval_rhs : Multiplicative.toAdd
      (TauCeti.normalizedValuation Ev (Units.map (algebraMap Fv Ev : Fv →* Ev) bu₀)) =
      (TauCeti.ramificationIndex Fv Ev : ℤ) := by
    rw [TauCeti.toAdd_normalizedValuation_algebraMap,
      toAdd_normalizedValuation_adicCompletion_of_valuation_neg_one v₀ hb₀, mul_one]
  rw [hcu_pow] at hval_lhs
  exact hnot_dvd ⟨Multiplicative.toAdd (TauCeti.normalizedValuation Ev cu),
    hval_rhs.symm.trans hval_lhs⟩

/-- **Global odd-prime Brauer Kummer splitting with base-field radical**. -/
theorem exists_kummerBrauerClass_base_right_of_oddPrime
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdeg : Module.finrank F E < ℓ)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) {x : Br E} (hx : ℓ • x = 0) :
    ∃ (a : Eˣ) (b₀ : Fˣ),
      kummerBrauerClass ζ hζ a (Units.map (algebraMap F E).toMonoidHom b₀) = x := by
  classical
  have hodd : ¬ 2 ∣ ℓ := fun h2 ↦ hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2).symm
  let TF : Finset (HeightOneSpectrum (𝓞 F)) :=
    (brauerSupport E x).image (HeightOneSpectrum.under (𝓞 F))
  obtain ⟨b₀, hb₀⟩ := exists_unit_valuation_neg_one_on_finset (𝓞 F) F TF
  let bE : Eˣ := Units.map (algebraMap F E).toMonoidHom b₀
  obtain ⟨s, hs⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) (bE : E)) hℓ.pos
  let L := E⟮s⟯
  have hs_int : IsIntegral E s := IsIntegral.of_pow hℓ.pos (hs ▸ isIntegral_algebraMap)
  have _ : FiniteDimensional E L := adjoin.finiteDimensional hs_int
  have _ : NumberField L := NumberField.of_module_finite E L
  let sL : L := AdjoinSimple.gen E s
  have hsL : sL ^ ℓ = algebraMap E L (bE : E) := Subtype.ext (by simpa [sL] using hs)
  have hgenL : E⟮sL⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top s
  have _ : IsGalois E L := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hsL hgenL
  obtain ⟨g, hg, hdvd, hgs⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hsL hgenL
  have _ : Algebra.IsSeparable E L := IsGalois.to_isSeparable
  let ι : L →ₐ[E] SeparableClosure E := IsSepClosed.lift
  have hxL : brBaseChange E L x = 0 := by
    apply brLocalization_injective L
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun u ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply]
      let v : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
      have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      let Ev := v.adicCompletion E
      let Lw := w.adicCompletion L
      have htower : brBaseChange L Lw (brBaseChange E L x) =
          brBaseChange Ev Lw (brBaseChange E Ev x) := by
        rw [brBaseChange_brBaseChange E L Lw, brBaseChange_brBaseChange E Ev Lw]
      rw [htower]
      by_cases hv : v ∈ brauerSupport E x
      · have hv₀ : v.under (𝓞 F) ∈ TF := Finset.mem_image_of_mem _ hv
        have hirr : Irreducible ((X : Ev[X]) ^ ℓ - C (algebraMap F Ev (b₀ : F))) :=
          irreducible_X_pow_sub_C_adicCompletion_of_base_val hℓ hdeg hζ v (hb₀ _ hv₀)
        let sw : Lw := algebraMap L Lw sL
        have hsw_pow : sw ^ ℓ = algebraMap Ev Lw (algebraMap F Ev (b₀ : F)) := by
          change (algebraMap L Lw sL) ^ ℓ = _
          rw [← map_pow, hsL]
          have hFEv : algebraMap F Ev (b₀ : F) = algebraMap E Ev (bE : E) :=
            IsScalarTower.algebraMap_apply F E Ev (b₀ : F)
          rw [hFEv, ← IsScalarTower.algebraMap_apply E L Lw (bE : E),
            ← IsScalarTower.algebraMap_apply E Ev Lw (bE : E)]
        have hsw_root : aeval sw ((X : Ev[X]) ^ ℓ - C (algebraMap F Ev (b₀ : F))) = 0 := by
          rw [map_sub, map_pow, aeval_X, aeval_C, hsw_pow, sub_self]
        have hsw_int : IsIntegral Ev sw :=
          ⟨(X : Ev[X]) ^ ℓ - C (algebraMap F Ev (b₀ : F)),
            monic_X_pow_sub_C _ hℓ.ne_zero, hsw_root⟩
        have hmin : minpoly Ev sw = (X : Ev[X]) ^ ℓ - C (algebraMap F Ev (b₀ : F)) :=
          (minpoly.eq_of_irreducible_of_monic hirr hsw_root (monic_X_pow_sub_C _ hℓ.ne_zero)).symm
        have hfin_sub : Module.finrank Ev Ev⟮sw⟯ = ℓ := by
          rw [adjoin.finrank hsw_int, hmin, natDegree_X_pow_sub_C]
        have hdvd_loc : ℓ ∣ Module.finrank Ev Lw := by
          rw [← hfin_sub, ← Module.finrank_mul_finrank Ev Ev⟮sw⟯ Lw]
          exact dvd_mul_right _ _
        have hx_loc : ℓ • brBaseChange E Ev x = 0 := by rw [← map_nsmul, hx, map_zero]
        exact brBaseChange_eq_zero_of_dvd_finrank Ev Lw hdvd_loc (brBaseChange E Ev x) hx_loc
      · have h0 : brBaseChange E Ev x = 0 :=
          (finiteInvAt_eq_zero_iff E v x).mp (finiteInvAt_eq_zero_of_notMem_brauerSupport E hv)
        rw [h0, map_zero]
    · rw [Prod.snd_zero, Pi.zero_apply, brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff]
      have hxL_tors : ℓ • brBaseChange E L x = 0 := by rw [← map_nsmul, hx, map_zero]
      exact infiniteInvAt_eq_zero_of_odd_torsion L hodd u hxL_tors
  obtain ⟨y, hy⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero E L ι x).mpr hxL
  obtain ⟨a_add, ha⟩ := cyclicClass_surjective hg (-y)
  refine ⟨Additive.toMul a_add, b₀, ?_⟩
  rw [kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ (Additive.toMul a_add) bE hsL hg hdvd hgs ι,
    ofMul_toMul, ha, map_neg, neg_neg, hy]

private lemma finrank_adjoin_isPrimitiveRoot_lt_prime {F : Type} [Field F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ ℓ) :
    Module.finrank F F⟮ζ⟯ < ℓ := by
  have h1 : ζ ≠ 1 := hζ.ne_one hℓ.one_lt
  have hgeom_mul : (∑ i ∈ Finset.range ℓ, ζ ^ i) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, sub_eq_zero.mpr hζ.pow_eq_one]
  have hgeom : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0 :=
    (mul_eq_zero.mp hgeom_mul).resolve_right (sub_ne_zero.mpr h1)
  let P : F[X] := ∑ i ∈ Finset.range ℓ, (X : F[X]) ^ i
  have hP_eval : aeval ζ P = 0 := by
    simp only [P, map_sum, map_pow, aeval_X]
    exact hgeom
  have hP_deg : P.natDegree ≤ ℓ - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hmul : P * ((X : F[X]) - 1) = (X : F[X]) ^ ℓ - C 1 := by
      simpa [P, C_1] using geom_sum_mul (X : F[X]) ℓ
    rw [h0, zero_mul] at hmul
    exact (monic_X_pow_sub_C (1 : F) hℓ.ne_zero).ne_zero hmul.symm
  have hζ_int : IsIntegral F ζ := (hζ.isIntegral hℓ.pos).tower_top
  rw [adjoin.finrank hζ_int]
  exact lt_of_le_of_lt
    (le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ hP_eval) hP_ne) hP_deg)
    (Nat.sub_lt hℓ.pos one_pos)

private lemma exists_cyclotomic_extension_lt_prime
    (F : Type) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hm : IsUnit (ℓ : F)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
      (_ : FiniteDimensional F E) (_ : E →ₐ[F] SeparableClosure F) (ζE : E),
      IsPrimitiveRoot ζE ℓ ∧ Module.finrank F E < ℓ := by
  have hm_sep : IsUnit (ℓ : SeparableClosure F) := by
    simpa using hm.map (algebraMap F (SeparableClosure F))
  have _ : NeZero (ℓ : SeparableClosure F) := ⟨hm_sep.ne_zero⟩
  have _ : HasEnoughRootsOfUnity (SeparableClosure F) ℓ :=
    IsSepClosed.hasEnoughRootsOfUnity (SeparableClosure F) ℓ
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) ℓ
  have hζ_int : IsIntegral F ζ₀ := (hζ₀.isIntegral hℓ.pos).tower_top
  have _ : FiniteDimensional F ↥(F⟮ζ₀⟯) := adjoin.finiteDimensional hζ_int
  have _ : NumberField ↥(F⟮ζ₀⟯) := NumberField.of_module_finite F ↥(F⟮ζ₀⟯)
  exact ⟨↥(F⟮ζ₀⟯), inferInstance, inferInstance, inferInstance, inferInstance,
    (F⟮ζ₀⟯).val, AdjoinSimple.gen F ζ₀,
    (IsPrimitiveRoot.map_iff_of_injective (F⟮ζ₀⟯).val.injective).mp hζ₀,
    finrank_adjoin_isPrimitiveRoot_lt_prime hℓ hζ₀⟩

private lemma exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime_typeZero
    (F : Type) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F ℓ)) :
    ∃ u v : Fˣ, tateGaloisSymbolMod F ℓ hm (milnorSymbMod F ℓ u v) = y := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨E, _, _, _, _, σ, ζE, hζE, hdeg⟩ :=
    exists_cyclotomic_extension_lt_prime F hℓ hm
  have hmE : IsUnit (ℓ : E) := isUnit_natCast_map E hm
  let yE := muTensorTwoH2Res F E ℓ σ y
  let yE_tate := (tateMuTensorTwoH2EquivCgs E ℓ).symm yE
  let zE := TateCupSteinberg.zetaContractionH2 ζE hζE yE_tate
  let mE := muNRepH2Equiv ℓ E zE
  let xE : Br E := h2MuToBr ℓ E mE
  have hyE_tors : ℓ • yE_tate = 0 := TateCupSteinberg.nsmul_H2_eq_zero E ℓ yE_tate
  have hzE_tors : ℓ • zE = 0 := by
    dsimp only [zE]
    rw [← (TateCupSteinberg.zetaContractionH2 ζE hζE).map_nsmul, hyE_tors, map_zero]
  have hmE_tors : ℓ • mE = 0 := by
    have hns := (muNRepH2Equiv ℓ E).toAddMonoidHom.map_nsmul ℓ zE
    change muNRepH2Equiv ℓ E (ℓ • zE) = ℓ • mE at hns
    rw [← hns, hzE_tors, (muNRepH2Equiv ℓ E).map_zero]
  have hxE : ℓ • xE = 0 := by
    dsimp only [xE]
    rw [← (h2MuToBr ℓ E).map_nsmul, hmE_tors, map_zero]
  obtain ⟨a, b₀, hab⟩ :=
    exists_kummerBrauerClass_base_right_of_oddPrime hℓ hℓ2 hdeg hζE hxE
  have hyE_tate_eq : yE_tate = TateCupSteinberg.kummerCup E ℓ hmE
      (Units.map (algebraMap F E).toMonoidHom b₀⁻¹) a := by
    have hbr_eq : h2MuToBr ℓ E (muNRepH2Equiv ℓ E
        (TateCupSteinberg.zetaContractionH2 ζE hζE
          (TateCupSteinberg.kummerCup E ℓ hmE a
            (Units.map (algebraMap F E).toMonoidHom b₀)))) = xE := by
      rw [TateCupSteinberg.h2MuToBr_zetaContractionH2_kummerCup ζE hζE hmE]
      exact hab
    have hcup_ab : TateCupSteinberg.kummerCup E ℓ hmE a
        (Units.map (algebraMap F E).toMonoidHom b₀) = yE_tate := by
      apply (TateCupSteinberg.zetaContractionH2Equiv ζE hζE).injective
      rw [TateCupSteinberg.zetaContractionH2Equiv_apply,
        TateCupSteinberg.zetaContractionH2Equiv_apply]
      apply (muNRepH2Equiv ℓ E).injective
      exact h2MuToBr_injective ℓ E hmE hbr_eq
    rw [← hcup_ab, map_inv, TateCupSteinberg.kummerCup_inv_left,
      TateCupSteinberg.kummerCup_swap E ℓ hmE]
  have hyE_eq : yE = tateGaloisSymbolMod E ℓ hmE
      (milnorSymbMod E ℓ (Units.map (algebraMap F E).toMonoidHom b₀⁻¹) a) := by
    have h1 := congrArg (tateMuTensorTwoH2EquivCgs E ℓ) hyE_tate_eq
    rw [AddEquiv.apply_symm_apply, ← TateGaloisSymbol.galoisSymbol_symbol,
      tateMuTensorTwoH2EquivCgs_galoisSymbol_symbol] at h1
    exact h1
  have hcor := congrArg (muTensorTwoH2Cor F E ℓ σ) hyE_eq
  rw [SouleChernSurjectivity.muTensorTwoH2Cor_muTensorTwoH2Res F E ℓ σ y,
    muTensorTwoH2Cor_tateGaloisSymbolMod F E ℓ hm σ b₀⁻¹ a] at hcor
  let d := Module.finrank F E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_cop : Nat.Coprime d ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦ not_le_of_gt hdeg (Nat.le_of_dvd hd_pos hdvd)).symm
  let k : ℕ := ((d : ZMod ℓ)⁻¹).val
  have hkd_mod : (k * d) % ℓ = 1 := by
    have hunit : IsUnit (d : ZMod ℓ) := (ZMod.isUnit_iff_coprime d ℓ).mpr hd_cop
    have hz : ((k * d : ℕ) : ZMod ℓ) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit (d : ZMod ℓ) hunit]
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_one'' hℓ.ne_one] at hv
  have hy_tors : ℓ • y = 0 := nsmul_H2_muTensorTwo_eq_zero F ℓ y
  have hkd_smul : (k * d) • y = y := by
    have hdiv : (k * d / ℓ) * ℓ + (k * d) % ℓ = k * d := by
      rw [mul_comm]
      exact Nat.div_add_mod (k * d) ℓ
    rw [← hdiv, add_nsmul, mul_nsmul', hy_tors, smul_zero, zero_add, hkd_mod, one_nsmul]
  refine ⟨b₀⁻¹ ^ k, TauCeti.Algebra.normUnits F a, ?_⟩
  have hpow : milnorSymbMod F ℓ (b₀⁻¹ ^ k) (TauCeti.Algebra.normUnits F a) =
      k • milnorSymbMod F ℓ b₀⁻¹ (TauCeti.Algebra.normUnits F a) := by
    change milnorK2ToMod F ℓ (milnorSymb F (b₀⁻¹ ^ k) _) =
      k • milnorK2ToMod F ℓ (milnorSymb F b₀⁻¹ _)
    rw [milnorSymb_pow_left, map_nsmul]
  rw [hpow, map_nsmul, ← hcor, ← mul_nsmul', hkd_smul]

private lemma exists_small_numberField_ringEquiv (F : Type u) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀), Nonempty (F₀ ≃+* F) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have _ : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hα_int⟩
  let F₀ : Type := AdjoinRoot (minpoly ℚ α)
  let eAlg : F₀ ≃ₐ[ℚ] F :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have _ : FiniteDimensional ℚ F₀ := Module.Finite.equiv eAlg.symm.toLinearEquiv
  have _ : CharZero F₀ :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℚ) ((algebraMap ℚ F₀).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have _ : NumberField F₀ := ⟨⟩
  exact ⟨F₀, inferInstance, inferInstance, ⟨eAlg.toRingEquiv⟩⟩

private lemma surjective_algHom_end_of_isAlgebraic {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (ψ : L →ₐ[K] L) :
    Function.Surjective ψ := by
  classical
  intro y
  let P : K[X] := minpoly K y
  have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hP_ne : P ≠ 0 := minpoly.ne_zero hy_int
  let R : Finset L := (P.map (algebraMap K L)).roots.toFinset
  have hmem_root : ∀ z : L, z ∈ R ↔ aeval z P = 0 := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  have hmap_R : ∀ z ∈ R, ψ z ∈ R := fun z hz ↦ by
    rw [hmem_root] at hz ⊢
    rw [Polynomial.aeval_algHom_apply ψ z P, hz, map_zero]
  let ψR : R → R := fun z ↦ ⟨ψ z.1, hmap_R z.1 z.2⟩
  have hψR_inj : Function.Injective ψR := fun a b h ↦
    Subtype.ext (ψ.injective (congrArg Subtype.val h))
  have hψR_surj : Function.Surjective ψR := Finite.surjective_of_injective hψR_inj
  have hyR : y ∈ R := (hmem_root y).mpr (minpoly.aeval K y)
  obtain ⟨⟨x, _⟩, hx⟩ := hψR_surj ⟨y, hyR⟩
  exact ⟨x, congrArg Subtype.val hx⟩

private def sepClosureLiftPps (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  IsSepClosed.lift

private def sepClosureInvAlgHomPps {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (eSep : SeparableClosure L ≃+* SeparableClosure K)
    (hcomm : ∀ c : K, eSep.symm (algebraMap K (SeparableClosure K) c) =
      algebraMap L (SeparableClosure L) (algebraMap K L c)) :
    SeparableClosure K →ₐ[K] SeparableClosure L where
  toRingHom := eSep.symm.toRingHom
  commutes' := hcomm

private def baseChangeH2MapPps (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (m : ℕ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    H2 (AbsoluteGaloisGroup K) (ContinuousGaloisSymbol.MuTensorTwo K m) →+
      H2 (AbsoluteGaloisGroup L) (ContinuousGaloisSymbol.MuTensorTwo L m) :=
  explicitMap2 (AbsoluteGaloisGroup K)
    (ContinuousGaloisSymbol.MuTensorTwo K m)
    (AbsoluteGaloisGroup L)
    (ContinuousGaloisSymbol.MuTensorTwo L m)
    (absoluteGaloisGroupMap τ) (muTensorTwoBaseChangeCoeff m τ)
    continuous_of_discreteTopology (muTensorTwoBaseChangeCoeff_smul m τ)

private lemma exists_milnorSymbMod_of_ringEquiv {F₀ : Type} {F : Type u} [Field F₀] [Field F]
    (e : F₀ ≃+* F) {m : ℕ} (hm₀ : IsUnit (m : F₀)) (hm : IsUnit (m : F))
    (h₀ : ∀ y₀ : H2 (AbsoluteGaloisGroup F₀)
        (ContinuousGaloisSymbol.MuTensorTwo F₀ m),
      ∃ u₀ v₀ : F₀ˣ, tateGaloisSymbolMod F₀ m hm₀ (milnorSymbMod F₀ m u₀ v₀) = y₀)
    (y : H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m)) :
    ∃ u v : Fˣ, tateGaloisSymbolMod F m hm (milnorSymbMod F m u v) = y := by
  let alg₁ : Algebra F₀ F := e.toRingHom.toAlgebra
  let alg₂ : Algebra F F₀ := e.symm.toRingHom.toAlgebra
  let τ := @sepClosureLiftPps F₀ F _ _ alg₁
  let σ₀ := @sepClosureLiftPps F F₀ _ _ alg₂
  let ψ : SeparableClosure F →ₐ[F] SeparableClosure F :=
    { toRingHom := τ.toRingHom.comp σ₀.toRingHom
      commutes' := fun c ↦ by
        change τ (σ₀ (algebraMap F (SeparableClosure F) c)) =
          algebraMap F (SeparableClosure F) c
        have h1 : σ₀ (algebraMap F (SeparableClosure F) c) =
            algebraMap F₀ (SeparableClosure F₀) (e.symm c) := σ₀.commutes c
        have h2 : τ (algebraMap F₀ (SeparableClosure F₀) (e.symm c)) =
            algebraMap F (SeparableClosure F) (e (e.symm c)) := τ.commutes (e.symm c)
        rw [h1, h2, e.apply_symm_apply] }
  have hψ_surj : Function.Surjective (τ ∘ σ₀) := surjective_algHom_end_of_isAlgebraic ψ
  have hτ_surj : Function.Surjective τ := hψ_surj.of_comp
  let eSep : SeparableClosure F₀ ≃+* SeparableClosure F :=
    RingEquiv.ofBijective τ.toRingHom ⟨τ.injective, hτ_surj⟩
  let τInv := @sepClosureInvAlgHomPps F F₀ _ _ alg₂ eSep fun c ↦ eSep.injective <| by
    change eSep (eSep.symm (algebraMap F (SeparableClosure F) c)) =
      τ (algebraMap F₀ (SeparableClosure F₀) (e.symm c))
    have hcomm_c : τ (algebraMap F₀ (SeparableClosure F₀) (e.symm c)) =
        algebraMap F (SeparableClosure F) (e (e.symm c)) := τ.commutes (e.symm c)
    rw [eSep.apply_symm_apply, hcomm_c, e.apply_symm_apply]
  have hτ_right : ∀ z : SeparableClosure F, τ (τInv z) = z := eSep.apply_symm_apply
  let mapFwd := @baseChangeH2MapPps F₀ F _ _ alg₁ m τ
  let mapBwd := @baseChangeH2MapPps F F₀ _ _ alg₂ m τInv
  have hgal_id : (@absoluteGaloisGroupMap F _ F₀ _ alg₂ τInv).comp
      (@absoluteGaloisGroupMap F₀ _ F _ alg₁ τ) = ContinuousMonoidHom.id _ := by
    refine ContinuousMonoidHom.ext fun g ↦
      (@absoluteGaloisGroupMap_eq_iff F _ F₀ _ alg₂ τInv
        (@absoluteGaloisGroupMap F₀ _ F _ alg₁ τ g) g).mpr fun z ↦ ?_
    have hinj : Function.Injective τ := τ.injective
    apply hinj
    rw [@absoluteGaloisGroupMap_commutes F₀ _ F _ alg₁ τ g (τInv z), hτ_right, hτ_right]
  have hcoeff_id : (@muTensorTwoBaseChangeCoeff F₀ _ F _ alg₁ m τ).comp
      (@muTensorTwoBaseChangeCoeff F _ F₀ _ alg₂ m τInv) = AddMonoidHom.id _ := by
    refine AddMonoidHom.ext fun w ↦
      @ContinuousGaloisSymbol.MuTensorTwo.inductionOn F _ m
        (fun w ↦ ((@muTensorTwoBaseChangeCoeff F₀ _ F _ alg₁ m τ).comp
          (@muTensorTwoBaseChangeCoeff F _ F₀ _ alg₂ m τInv)) w = AddMonoidHom.id _ w) w
        (fun a b ↦ ?_) fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
      @muTensorTwoBaseChangeCoeff_pairing F _ F₀ _ alg₂ m τInv,
      @muTensorTwoBaseChangeCoeff_pairing F₀ _ F _ alg₁ m τ]
    have hk : ∀ x : KummerCoeff F m,
        @kummerCoeffBaseChange F₀ _ F _ alg₁ m τ
          (@kummerCoeffBaseChange F _ F₀ _ alg₂ m τInv x) = x :=
      fun x ↦ Additive.toMul.injective <| Subtype.ext <| by
        rw [@toMul_kummerCoeffBaseChange F₀ _ F _ alg₁ m τ,
          @toMul_kummerCoeffBaseChange F _ F₀ _ alg₂ m τInv]
        exact Units.ext (hτ_right _)
    rw [hk a, hk b]
  have hFwdBwd : mapFwd (mapBwd y) = y := by
    have hcomp := explicitMap2_comp (AbsoluteGaloisGroup F)
      (ContinuousGaloisSymbol.MuTensorTwo F m)
      (AbsoluteGaloisGroup F₀) (ContinuousGaloisSymbol.MuTensorTwo F₀ m)
      (@absoluteGaloisGroupMap F _ F₀ _ alg₂ τInv)
      (@muTensorTwoBaseChangeCoeff F _ F₀ _ alg₂ m τInv) continuous_of_discreteTopology
      (@muTensorTwoBaseChangeCoeff_smul F _ F₀ _ alg₂ m τInv)
      (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m)
      (@absoluteGaloisGroupMap F₀ _ F _ alg₁ τ)
      (@muTensorTwoBaseChangeCoeff F₀ _ F _ alg₁ m τ) continuous_of_discreteTopology
      (@muTensorTwoBaseChangeCoeff_smul F₀ _ F _ alg₁ m τ)
    have heq : mapFwd.comp mapBwd = AddMonoidHom.id _ := by
      dsimp only [mapFwd, mapBwd, baseChangeH2MapPps]
      rw [← hcomp]
      exact (explicitMap2_congr_of_eq (AbsoluteGaloisGroup F)
        (ContinuousGaloisSymbol.MuTensorTwo F m)
        (AbsoluteGaloisGroup F)
        (ContinuousGaloisSymbol.MuTensorTwo F m)
        _ (ContinuousMonoidHom.id _) _ (AddMonoidHom.id _)
        hgal_id hcoeff_id).trans (explicitMap2_id (G := AbsoluteGaloisGroup F) _)
    exact DFunLike.congr_fun heq y
  obtain ⟨u₀, v₀, huv₀⟩ := h₀ (mapBwd y)
  refine ⟨Units.map e.toRingHom.toMonoidHom u₀, Units.map e.toRingHom.toMonoidHom v₀, ?_⟩
  have hbc := @explicitMap2_tateGaloisSymbolMod_baseChange F₀ _ F _ alg₁ m hm₀ τ
    (milnorSymbMod F₀ m u₀ v₀)
  change mapFwd (tateGaloisSymbolMod F₀ m hm₀ (milnorSymbMod F₀ m u₀ v₀)) =
    tateGaloisSymbolMod F m
      (@isUnit_natCast_map F₀ _ F _ alg₁ m hm₀)
      (ContinuousGaloisSymbol.MilnorK2Mod.map e.toRingHom m
        (milnorSymbMod F₀ m u₀ v₀)) at hbc
  rw [huv₀, hFwdBwd, ContinuousGaloisSymbol.MilnorK2Mod.map_milnorSymbMod] at hbc
  exact hbc.symm

/-- **Tate's Single-Symbol Global Galois Symbol Theorem (`Type u`)**:
for every number field `F : Type u` and every odd
prime `ℓ ≠ 2`, every class in `H2 (AbsoluteGaloisGroup F) (MuTensorTwo F ℓ)` is hit by a single
pure Steinberg symbol `milnorSymbMod F ℓ u v`. -/
theorem exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F ℓ)) :
    ∃ u v : Fˣ, tateGaloisSymbolMod F ℓ hm (milnorSymbMod F ℓ u v) = y := by
  obtain ⟨F₀, _, _, ⟨e⟩⟩ := exists_small_numberField_ringEquiv F
  have hm₀ : IsUnit (ℓ : F₀) := by simpa using hm.map e.symm.toRingHom
  exact exists_milnorSymbMod_of_ringEquiv e hm₀ hm
    (exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime_typeZero F₀ hℓ hℓ2 hm₀) y

/-- **Single-Symbol Surjectivity of `ProjectiveGaloisSymbol.galoisSymbolUnmod` (`Type u`)** at
every odd prime `ℓ ≠ 2`. -/
theorem exists_symbol₂_galoisSymbolUnmod_eq_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)) :
    ∃ u v : Fˣ, galoisSymbolUnmod F ℓ hm (MilnorKTheory.symbol₂ u v) = y := by
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime F hℓ hℓ2 hm
    (kummerTensorSquareH2EquivCgs F ℓ y)
  refine ⟨u, v, (kummerTensorSquareH2EquivCgs F ℓ).injective ?_⟩
  rw [kummerTensorSquareH2EquivCgs_galoisSymbolUnmod_symbol₂]
  exact huv

/-- **Unconditional Surjectivity of `ProjectiveGaloisSymbol.galoisSymbol` (`Type u`)** at every odd
prime `ℓ ≠ 2`. -/
theorem surjective_galoisSymbol_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F)) :
    Function.Surjective (ProjectiveGaloisSymbol.galoisSymbol F ℓ hm) := fun y ↦ by
  obtain ⟨u, v, huv⟩ := exists_symbol₂_galoisSymbolUnmod_eq_of_oddPrime F hℓ hℓ2 hm y
  exact ⟨Submodule.Quotient.mk (MilnorKTheory.symbol₂ u v),
    (galoisSymbol_mk hm (MilnorKTheory.symbol₂ u v)).trans huv⟩

end OddPrimeSymbol

/-! ### 3. Discrete Bockstein Induction & All-Prime-Power Global Galois Symbol Surjectivity -/

section PrimePowerSurj

private theorem exists_isPrimitiveRoot_separableClosure_of_isUnit
    {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    ∃ ζ : SeparableClosure F, IsPrimitiveRoot ζ m := by
  let e := TauCeti.kummerCoeffAddEquivZMod hm
  let u : KummerCoeff F m := e.symm 1
  let ζ : SeparableClosure F := ((u.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)
  refine ⟨ζ, ⟨?_, fun k hk ↦ ?_⟩⟩
  · simpa [ζ] using congrArg Units.val ((mem_rootsOfUnity m _).mp u.toMul.2)
  · have hu_k : k • u = 0 := by
      refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
      rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val]
      exact hk
    have hzk : (k : ZMod m) = 0 := by
      have h1 := congrArg e hu_k
      rw [map_nsmul, e.apply_symm_apply, nsmul_one, map_zero] at h1
      exact h1
    exact (ZMod.natCast_eq_zero_iff k m).mp hzk

private theorem isPrimitiveRoot_pow_div_of_dvd {R : Type*} [CommRing R]
    {ζ : R} {d m : ℕ} (hd_pos : 0 < d) (hm_pos : 0 < m) (hdvd : d ∣ m)
    (hζ : IsPrimitiveRoot ζ m) :
    IsPrimitiveRoot (ζ ^ (m / d)) d := by
  have hdiv_ne : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hd_pos).ne'
  have hdiv_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hdvd
  have hprim := hζ.pow_of_dvd hdiv_ne hdiv_dvd
  have hdiv_div : m / (m / d) = d :=
    (congrArg (· / (m / d)) (Nat.div_mul_cancel hdvd).symm).trans
      (Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hdiv_ne))
  rwa [hdiv_div] at hprim

private theorem isUnit_natCast_pow_of_isUnit {F : Type*} [Field F] {ℓ : ℕ}
    (hℓF : IsUnit (ℓ : F)) (n : ℕ) : IsUnit ((ℓ ^ n : ℕ) : F) := by
  rw [Nat.cast_pow]
  exact hℓF.pow n

/-- **Discrete Degree-Two Short-Exact Cocycle Lifting Lemma**:
for any topological group `G` and short exact sequence `0 → A → B → C → 0` of discrete continuous
`G`-modules, every class in `ker(π_* : H²(G, B) → H²(G, C))` lifts along
`ι_* : H²(G, A) → H²(G, B)`. -/
theorem exists_explicitCoeff2_eq_of_discrete_shortExact
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {A B C : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    (ι : A →+[G] B) (π : B →+[G] C)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : ∀ b : B, π b = 0 ↔ ∃ a : A, ι a = b)
    {y : H2 G B} (hy : explicitCoeff2 G B π continuous_of_discreteTopology y = 0) :
    ∃ x : H2 G A, explicitCoeff2 G A ι continuous_of_discreteTopology x = y := by
  induction y using QuotientAddGroup.induction_on with
  | H w =>
    rw [explicitCoeff2_mk, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨βC, hβC_cont, hβC⟩ := mem_B2_iff'.mp hy
    let sec : C → B := Function.surjInv hπ_surj
    let βB : G → B := fun g ↦ sec (βC g)
    have hβB_cont : Continuous βB := (continuous_of_discreteTopology : Continuous sec).comp hβC_cont
    have hd1_mem : d1 G B βB ∈ Z2 G B :=
      mem_Z2_iff.mpr ⟨continuous_d1_apply hβB_cont, d2_apply_eq_zero_iff.mp (d2_comp_d1_apply βB)⟩
    let w' : Z2 G B := w - ⟨d1 G B βB, hd1_mem⟩
    have hw'_class : (w' : H2 G B) = (w : H2 G B) := by
      change ((w - ⟨d1 G B βB, hd1_mem⟩ : Z2 G B) : H2 G B) = (w : H2 G B)
      rw [QuotientAddGroup.mk_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]
      exact mem_B2_iff.mpr ⟨βB, hβB_cont, rfl⟩
    have hw'_ker : ∀ g h : G, π (w'.1 (g, h)) = 0 := by
      intro g h
      have hs : ∀ k : G, π (βB k) = βC k := fun k ↦ Function.surjInv_eq hπ_surj (βC k)
      have hd1_eq : π (d1 G B βB (g, h)) = g • βC h - βC (g * h) + βC g := by
        rw [d1_apply, map_add, map_sub, map_smul π g (βB h), hs h, hs (g * h), hs g]
      have hw_eq : π (w.1 (g, h)) = g • βC h - βC (g * h) + βC g := by
        have hc := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) π
          continuous_of_discreteTopology (fun k b ↦ map_smul π k b) w g h
        exact hc.symm.trans (hβC g h).symm
      change π (w.1 (g, h) - d1 G B βB (g, h)) = 0
      rw [map_sub, hw_eq, hd1_eq, sub_self]
    let uFn : G × G → A := fun p ↦ Classical.choose ((hexact (w'.1 p)).mp (hw'_ker p.1 p.2))
    have hu_spec : ∀ p : G × G, ι (uFn p) = w'.1 p :=
      fun p ↦ Classical.choose_spec ((hexact (w'.1 p)).mp (hw'_ker p.1 p.2))
    have hu_cont : Continuous uFn := by
      rw [continuous_def]
      intro U _
      have hpre : uFn ⁻¹' U = w'.1 ⁻¹' (ι '' U) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hp ↦ ⟨uFn p, hp, hu_spec p⟩,
          fun ⟨a, ha, ha_eq⟩ ↦ hι_inj (ha_eq.trans (hu_spec p).symm) ▸ ha⟩
      rw [hpre]
      exact (isOpen_discrete (ι '' U)).preimage (mem_Z2_iff.mp w'.2).1
    have hu_Z2 : uFn ∈ Z2 G A := by
      rw [mem_Z2_iff]
      refine ⟨hu_cont, fun g h k ↦ hι_inj ?_⟩
      rw [map_add, map_add, map_smul ι, hu_spec, hu_spec, hu_spec, hu_spec]
      exact (mem_Z2_iff.mp w'.2).2 g h k
    refine ⟨(⟨uFn, hu_Z2⟩ : Z2 G A), ?_⟩
    rw [explicitCoeff2_mk, ← hw'_class]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans (hu_spec p)

private theorem nsmul_pow_eq_zero_of_transition_prime_eq_zero
    {F : Type*} [Field F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    {w : ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))}
    (hw : muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w = 0) :
    (ℓ ^ n) • w = 0 := by
  have hpos1 : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨hpos1.ne'⟩
  obtain ⟨ζ, hζ⟩ :=
    exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  have hdiv : ℓ ^ (n + 1) / ℓ = ℓ ^ n := by rw [pow_succ, Nat.mul_div_cancel _ hℓ.out.pos]
  have hζ₁ : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ)) ℓ :=
    isPrimitiveRoot_pow_div_of_dvd hℓ.out.pos hpos1 hdvd hζ
  have htrans := muTensorTwoZetaEquiv_transition hdvd hζ hζ₁ w
  rw [hw, map_zero] at htrans
  let u := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w
  have hu_pow : (u.toMul : (SeparableClosure F)ˣ) ^ (ℓ ^ n) = 1 := by
    have hmul := congrArg (fun x : KummerCoeff F ℓ ↦ (x.toMul : (SeparableClosure F)ˣ)) htrans.symm
    simpa [coe_toMul_kummerCoeffPow, hdiv] using hmul
  have hu_nsmul : (ℓ ^ n) • u = 0 := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, hu_pow, Subgroup.coe_one]
  apply (muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ).injective
  rw [map_nsmul, map_zero]
  exact hu_nsmul

private theorem muTensorTwoTransition_surjInv_nsmul_eq
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (w : ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))) :
    (ℓ ^ n) • Function.surjInv
        (muTensorTwoTransition_surjective (F := F) (dvd_pow_self ℓ (Nat.succ_ne_zero n))
          (isUnit_natCast_pow_of_isUnit hℓF (n + 1)))
        (muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w) =
      (ℓ ^ n) • w := by
  let hτ_surj := muTensorTwoTransition_surjective
    (F := F) (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  let τ := muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n))
  have h1 : τ (Function.surjInv hτ_surj (τ w) - w) = 0 := by
    rw [map_sub, Function.surjInv_eq hτ_surj (τ w), sub_self]
  exact sub_eq_zero.mp (by
    rw [← smul_sub]
    exact nsmul_pow_eq_zero_of_transition_prime_eq_zero n hℓF h1)

/-- **Bockstein Inclusion $\mu_\ell^{\otimes 2} \hookrightarrow \mu_{\ell^{n+1}}^{\otimes 2}$**. -/
def muTensorTwoPrimeBocksteinIncl (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hℓF : IsUnit (ℓ : F)) :
    ContinuousGaloisSymbol.MuTensorTwo F ℓ →+[AbsoluteGaloisGroup F]
      ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1)) :=
  let τ := muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n))
  have hτ_surj : Function.Surjective τ :=
    muTensorTwoTransition_surjective (dvd_pow_self ℓ (Nat.succ_ne_zero n))
      (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  let sec := Function.surjInv hτ_surj
  have hsec_eval : ∀ w, (ℓ ^ n) • sec (τ w) = (ℓ ^ n) • w :=
    muTensorTwoTransition_surjInv_nsmul_eq F ℓ n hℓF
  { toFun := fun z ↦ (ℓ ^ n) • sec z
    map_zero' := by rw [← map_zero τ, hsec_eval 0, smul_zero]
    map_add' := fun z₁ z₂ ↦ by
      obtain ⟨w₁, rfl⟩ := hτ_surj z₁
      obtain ⟨w₂, rfl⟩ := hτ_surj z₂
      rw [← map_add τ, hsec_eval (w₁ + w₂), hsec_eval w₁, hsec_eval w₂, smul_add]
    map_smul' := fun g z ↦ by
      obtain ⟨w, rfl⟩ := hτ_surj z
      have hgw : g • τ w = τ (g • w) :=
        (muTensorTwoTransition_smul F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) g w).symm
      change (ℓ ^ n) • sec (g • τ w) = g • ((ℓ ^ n) • sec (τ w))
      rw [hgw, hsec_eval (g • w), hsec_eval w, smul_comm] }

private theorem muTensorTwoPrimeBocksteinIncl_transition
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (w : ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))) :
    muTensorTwoPrimeBocksteinIncl F ℓ n hℓF
        (muTensorTwoTransition F (dvd_pow_self ℓ (Nat.succ_ne_zero n)) w) =
      (ℓ ^ n) • w :=
  by exact muTensorTwoTransition_surjInv_nsmul_eq F ℓ n hℓF w

/-- Injectivity of `muTensorTwoPrimeBocksteinIncl F ℓ n hℓF`. -/
theorem injective_muTensorTwoPrimeBocksteinIncl
    (F : Type*) [Field F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F)) :
    Function.Injective (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) := by
  have hpos1 : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨hpos1.ne'⟩
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  have hsurj := muTensorTwoTransition_surjective hdvd (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨w, rfl⟩ := hsurj z
  rw [muTensorTwoPrimeBocksteinIncl_transition] at hz
  obtain ⟨ζ, hζ⟩ :=
    exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
  have hζ₁ : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ)) ℓ :=
    isPrimitiveRoot_pow_div_of_dvd hℓ.out.pos hpos1 hdvd hζ
  apply (muTensorTwoZetaEquiv F ℓ hζ₁).injective
  rw [map_zero, muTensorTwoZetaEquiv_transition hdvd hζ hζ₁]
  let u := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w
  have hu0 : (ℓ ^ n) • u = 0 := by
    change (ℓ ^ n) • muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ w = 0
    rw [← map_nsmul, hz, map_zero]
  have hdiv : ℓ ^ (n + 1) / ℓ = ℓ ^ n := by rw [pow_succ, Nat.mul_div_cancel _ hℓ.out.pos]
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [coe_toMul_kummerCoeffPow, hdiv, toMul_zero, Subgroup.coe_one]
  have hmul := congrArg (fun x : KummerCoeff F (ℓ ^ (n + 1)) ↦
    (x.toMul : (SeparableClosure F)ˣ)) hu0
  simpa [toMul_nsmul] using hmul

private theorem exact_muTensorTwoPrimeBockstein
    (F : Type*) [Field F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (b : ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))) :
    muTensorTwoPrimePowStepHom F ℓ n b = 0 ↔
      ∃ a, muTensorTwoPrimeBocksteinIncl F ℓ n hℓF a = b := by
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ 0)) :=
      ⟨fun x y ↦ by
        have hx : 1 • x = 0 := nsmul_muTensorTwo_eq_zero (ℓ ^ 0) x
        have hy : 1 • y = 0 := nsmul_muTensorTwo_eq_zero (ℓ ^ 0) y
        rw [one_nsmul] at hx hy
        rw [hx, hy]⟩
    refine ⟨fun _ ↦ ?_, fun _ ↦ hsub.elim _ _⟩
    have htr := muTensorTwoPrimeBocksteinIncl_transition F ℓ 0 hℓF b
    rw [pow_zero, one_nsmul] at htr
    exact ⟨_, htr⟩
  · have hpos_n : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
    have hpos_s : 0 < ℓ ^ (n + 1) := pow_pos hℓ.out.pos (n + 1)
    have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have _ : NeZero (ℓ ^ n) := ⟨hpos_n.ne'⟩
    have _ : NeZero (ℓ ^ (n + 1)) := ⟨hpos_s.ne'⟩
    obtain ⟨ζ, hζ⟩ :=
      exists_isPrimitiveRoot_separableClosure_of_isUnit (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
    have hdvd_step : ℓ ^ n ∣ ℓ ^ (n + 1) := Nat.pow_dvd_pow ℓ n.le_succ
    have hdvd_one : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
    have hdiv_step : ℓ ^ (n + 1) / ℓ ^ n = ℓ := by
      rw [pow_succ, Nat.mul_div_cancel_left _ hpos_n]
    have hζn : IsPrimitiveRoot (ζ ^ (ℓ ^ (n + 1) / ℓ ^ n)) (ℓ ^ n) :=
      isPrimitiveRoot_pow_div_of_dvd hpos_n hpos_s hdvd_step hζ
    let eZ := (muTensorTwoZetaZModLinearEquiv F (ℓ ^ (n + 1)) hζ).toAddEquiv
    constructor
    · intro hb
      have htr := muTensorTwoZetaEquiv_transition hdvd_step hζ hζn b
      have hb' : muTensorTwoTransition F hdvd_step b = 0 := hb
      rw [hb', map_zero] at htr
      let ub := muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ b
      have hub_ell : ℓ • ub = 0 := by
        refine Additive.toMul.injective (Subtype.ext ?_)
        rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, Subgroup.coe_one]
        have hmul := congrArg (fun x : KummerCoeff F (ℓ ^ n) ↦
          (x.toMul : (SeparableClosure F)ˣ)) htr.symm
        simpa [coe_toMul_kummerCoeffPow, hdiv_step] using hmul
      have hzb : ℓ • eZ b = 0 := by
        have hb_ell : ℓ • b = 0 :=
          (muTensorTwoZetaEquiv F (ℓ ^ (n + 1)) hζ).injective
            (by rw [map_nsmul, map_zero, hub_ell])
        rw [← map_nsmul, hb_ell, map_zero]
      have hdvd_val : ℓ ^ (n + 1) ∣ ℓ * (eZ b).val := by
        have hcast : (((ℓ * (eZ b).val : ℕ) : ZMod (ℓ ^ (n + 1)))) = 0 := by
          simpa [nsmul_eq_mul] using hzb
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd_pow : ℓ ^ n ∣ (eZ b).val :=
        (Nat.mul_dvd_mul_iff_left hℓ.out.pos).mp ((pow_succ' ℓ n) ▸ hdvd_val)
      obtain ⟨q, hq⟩ := hdvd_pow
      let w := eZ.symm (q : ZMod (ℓ ^ (n + 1)))
      have hw_pow : (ℓ ^ n) • w = b := by
        apply eZ.injective
        rw [map_nsmul, eZ.apply_symm_apply, nsmul_eq_mul, ← Nat.cast_mul, ← hq,
          ZMod.natCast_zmod_val]
      refine ⟨muTensorTwoTransition F hdvd_one w, ?_⟩
      rw [muTensorTwoPrimeBocksteinIncl_transition, hw_pow]
    · rintro ⟨a, rfl⟩
      obtain ⟨w, rfl⟩ := muTensorTwoTransition_surjective hdvd_one
        (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) a
      rw [muTensorTwoPrimeBocksteinIncl_transition]
      apply (muTensorTwoZetaEquiv F (ℓ ^ n) hζn).injective
      rw [map_zero]
      change muTensorTwoZetaEquiv F (ℓ ^ n) hζn
        (muTensorTwoTransition F hdvd_step ((ℓ ^ n) • w)) = 0
      rw [muTensorTwoZetaEquiv_transition hdvd_step hζ hζn, map_nsmul, map_nsmul]
      exact SouleChernSurjectivity.nsmul_kummerCoeff_eq_zero F (ℓ ^ n) _

private theorem explicitCoeff2_muTensorTwoPrimeBocksteinIncl_tateGaloisSymbol
    (F : Type*) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hℓF : IsUnit (ℓ : F))
    (z : ContinuousGaloisSymbol.MilnorK2 F) :
    explicitCoeff2 (AbsoluteGaloisGroup F)
        (ContinuousGaloisSymbol.MuTensorTwo F ℓ)
        (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) continuous_of_discreteTopology
        (tateGaloisSymbol F ℓ hℓF z) =
      tateGaloisSymbol F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF (n + 1))
        ((ℓ ^ n) • z) := by
  have hdvd : ℓ ∣ ℓ ^ (n + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero n)
  let hℓs : IsUnit ((ℓ ^ (n + 1) : ℕ) : F) := isUnit_natCast_pow_of_isUnit hℓF (n + 1)
  rw [← explicitCoeff2_tateGaloisSymbol_of_dvd F hdvd hℓs hℓF z,
    (tateGaloisSymbol F (ℓ ^ (n + 1)) hℓs).map_nsmul]
  generalize tateGaloisSymbol F (ℓ ^ (n + 1)) hℓs z = y
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans ?_
    refine (congrArg (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF)
      (cocyclesMap2_apply _ _ _ _ _ _ _ _ c p.1 p.2)).trans ?_
    exact muTensorTwoPrimeBocksteinIncl_transition F ℓ n hℓF (c.1 p)

/-- **Unconditional All-Prime-Power Galois Symbol Surjectivity on `MilnorK2 F` (`Type u`)**
(Tate 1976, Theorem 3.2): for every number field `F : Type u`, odd prime `ℓ ≠ 2`, and `n : ℕ`,
`tateGaloisSymbol F (ℓ ^ n) hm` is surjective. -/
theorem surjective_tateGaloisSymbol_prime_pow
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (tateGaloisSymbol F (ℓ ^ n) hm) := by
  have hℓF : IsUnit (ℓ : F) := (Nat.cast_ne_zero.mpr hℓ.out.ne_zero).isUnit
  have hhm : hm = isUnit_natCast_pow_of_isUnit hℓF n := Subsingleton.elim _ _
  subst hhm
  induction n with
  | zero =>
    intro y
    refine ⟨0, ?_⟩
    rw [(tateGaloisSymbol F (ℓ ^ 0) _).map_zero]
    have hy0 : 1 • y = 0 := nsmul_H2_muTensorTwo_eq_zero F (ℓ ^ 0) y
    rw [one_nsmul] at hy0
    exact hy0.symm
  | succ n ih =>
    intro y
    let π := muTensorTwoPrimePowStepHom F ℓ n
    have hπ_surj : Function.Surjective π :=
      muTensorTwoPrimePowTransition_surjective n.le_succ hℓF
    obtain ⟨z₀, hz₀⟩ := ih (explicitCoeff2 (AbsoluteGaloisGroup F)
      (ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))) π
      continuous_of_discreteTopology y)
    let y_diff := y - tateGaloisSymbol F (ℓ ^ (n + 1))
      (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) z₀
    have hy_diff_ker : explicitCoeff2 (AbsoluteGaloisGroup F)
        (ContinuousGaloisSymbol.MuTensorTwo F (ℓ ^ (n + 1))) π
        continuous_of_discreteTopology y_diff = 0 := by
      have hstep := explicitCoeff2_tateGaloisSymbol_of_dvd F (Nat.pow_dvd_pow ℓ n.le_succ)
        (isUnit_natCast_pow_of_isUnit hℓF (n + 1)) (isUnit_natCast_pow_of_isUnit hℓF n) z₀
      change explicitCoeff2 (AbsoluteGaloisGroup F) _ π _
        (tateGaloisSymbol F (ℓ ^ (n + 1)) _ z₀) = _ at hstep
      rw [AddMonoidHom.map_sub, hstep, hz₀, sub_self]
    obtain ⟨y₁, hy₁⟩ := exists_explicitCoeff2_eq_of_discrete_shortExact
      (muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) π
      (injective_muTensorTwoPrimeBocksteinIncl F ℓ n hℓF) hπ_surj
      (exact_muTensorTwoPrimeBockstein F ℓ n hℓF) hy_diff_ker
    obtain ⟨a₁, b₁, hab₁⟩ :=
      exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime F hℓ.out hℓ2 hℓF y₁
    have hab₁' : tateGaloisSymbol F ℓ hℓF (milnorSymb F a₁ b₁) = y₁ := hab₁
    refine ⟨z₀ + (ℓ ^ n) • milnorSymb F a₁ b₁, ?_⟩
    rw [(tateGaloisSymbol F (ℓ ^ (n + 1)) _).map_add,
      ← explicitCoeff2_muTensorTwoPrimeBocksteinIncl_tateGaloisSymbol F ℓ n hℓF,
      hab₁', hy₁, add_sub_cancel]

/-- **Unconditional Mod-$\ell^n$ Galois Symbol Surjectivity (`tateGaloisSymbolMod`, `Type u`)**. -/
theorem surjective_tateGaloisSymbolMod_prime_pow
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (tateGaloisSymbolMod F (ℓ ^ n) hm) := fun y ↦ by
  obtain ⟨z, rfl⟩ := surjective_tateGaloisSymbol_prime_pow F hℓ2 n hm y
  exact ⟨milnorK2ToMod F (ℓ ^ n) z, tateGaloisSymbolMod_milnorK2ToMod F (ℓ ^ n) hm z⟩

/-- **Unconditional All-Prime-Power Surjectivity of `ProjectiveGaloisSymbol.galoisSymbolUnmod`**
over every number field `F : Type u` at every odd prime `ℓ ≠ 2` and level `n : ℕ`. -/
theorem surjective_galoisSymbolUnmod_prime_pow
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (galoisSymbolUnmod F (ℓ ^ n) hm) := by
  have hcomp : ∀ z : ContinuousGaloisSymbol.MilnorK2 F,
      ∃ w : MilnorKTheory.MilnorKGroup F 2,
        kummerTensorSquareH2EquivCgs F (ℓ ^ n) (galoisSymbolUnmod F (ℓ ^ n) hm w) =
          tateGaloisSymbol F (ℓ ^ n) hm z := fun z ↦
    ContinuousGaloisSymbol.MilnorK2.induction_on
      (P := fun q ↦ ∃ w : MilnorKTheory.MilnorKGroup F 2,
        kummerTensorSquareH2EquivCgs F (ℓ ^ n) (galoisSymbolUnmod F (ℓ ^ n) hm w) =
          tateGaloisSymbol F (ℓ ^ n) hm q) z
      (fun a b ↦ ⟨MilnorKTheory.symbol₂ a b,
        kummerTensorSquareH2EquivCgs_galoisSymbolUnmod_symbol₂ F (ℓ ^ n) hm a b⟩)
      (fun z₁ z₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by
        rw [(galoisSymbolUnmod F (ℓ ^ n) hm).map_add,
          (kummerTensorSquareH2EquivCgs F (ℓ ^ n)).map_add,
          (tateGaloisSymbol F (ℓ ^ n) hm).map_add, hw₁, hw₂]⟩)
  intro y
  obtain ⟨z, hz⟩ := surjective_tateGaloisSymbol_prime_pow F hℓ2 n hm
    (kummerTensorSquareH2EquivCgs F (ℓ ^ n) y)
  obtain ⟨w, hw⟩ := hcomp z
  exact ⟨w, (kummerTensorSquareH2EquivCgs F (ℓ ^ n)).injective (hw.trans hz)⟩

/-- **Unconditional All-Prime-Power Surjectivity of `ProjectiveGaloisSymbol.galoisSymbol`**
over every number field `F : Type u` at every odd prime `ℓ ≠ 2` and level `n : ℕ`. -/
theorem surjective_galoisSymbol_prime_pow
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F)) :
    Function.Surjective (ProjectiveGaloisSymbol.galoisSymbol F (ℓ ^ n) hm) := fun y ↦ by
  obtain ⟨w, rfl⟩ := surjective_galoisSymbolUnmod_prime_pow F hℓ2 n hm y
  exact ⟨Submodule.Quotient.mk w, galoisSymbol_mk hm w⟩

end PrimePowerSurj

end PaperLib.NumberTheory.Iwasawa.PrimePowerSymbol

end
