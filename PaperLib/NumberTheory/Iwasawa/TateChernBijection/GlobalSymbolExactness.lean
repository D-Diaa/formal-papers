module

public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.SurjectivitySynthesis
public import PaperLib.NumberTheory.Iwasawa.TateChernBijection.HermiteMilnorLimit
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SteinbergSymbolBridge
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.SymbolSynthesis
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness

import Mathlib.FieldTheory.PrimitiveElement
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
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Odd-Prime Global Galois Symbol Surjectivity, Residue-Unit Vanishing, and Chern Transfer

Following J. Tate (*Invent. Math.* **36** (1976), 257--274, Theorems 5.1 and 6.2), H. Matsumoto
(*Ann. Sci. Éc. Norm. Supér.* (4) **2** (1969), 1--62), and C. Soulé (*Invent. Math.* **55**
(1979), 251--295, Theorem 1), this module proves unconditionally from standard Lean axioms alone:

1. **Matsumoto--Milnor field $K_2$ equivalences & tensor-square comparison**: over any field
   `F : Type u`, Bruhat--Matsumoto symbol descent furnishes canonical additive equivalences
   `milnorKTwoAddEquivAlgebraicK2 F` and `cgsMilnorK2AddEquivAlgebraicK2 F` together with the
   cohomological comparison `tateMuTensorTwoH2EquivCgs`.
2. **Simultaneous Dedekind uniformizers & cyclic Kummer--Brauer splitting**: Chinese Remainder
   Theorem uniformizers on finite sets of height-one primes, archimedean Brauer vanishing for odd
   torsion, tamely bounded local Kummer irreducibility, and Albert--Brauer--Hasse--Noether
   reciprocity represent every $\ell$-torsion global Brauer class over $E = F(\zeta_\ell)$ as a
   single Kummer symbol $(a, b_0)_{\zeta_\ell}$ with $b_0 \in F^\times$.
3. **Universe-polymorphic odd-prime global Galois symbol surjectivity (`Type u`)**: cup-product
   projection descent from $F(\zeta_\ell)$ to $F$ combined with `AdjoinRoot` small-copy transport
   proves single-symbol surjectivity of `tateGaloisSymbolMod`, `TateGaloisSymbol.galoisSymbol`, and
   `algebraicK2GaloisSymbol` over **every** number field `F : Type u` at **every** odd prime
   $\ell \ne 2$.
4. **Prime-to-$\ell$ residue-unit vanishing at $v \mid \ell$, integral $\mathbb{Z}_\ell$-tensor
   surjectivity, and concrete examples**: at every $v \in S_\ell$, $\#(\mathcal{O}_F /
   \mathfrak{p}_v)^\times$ is coprime to $\ell$ so $(\mathcal{O}_F / \mathfrak{p}_v)^\times
   \otimes_{\mathbb{Z}} \mathbb{Z}_\ell = 0$, while for every finite abelian group $A$ the
   canonical inclusion $a \mapsto a \otimes 1 : A \to A \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$ is
   surjective, converting any $\mathbb{Z}_\ell$-linear Chern surjection into an untensored
   surjection out of $A$, complemented by a nontrivial cubic symbol pair over $\mathbb{Q}(\zeta_3)$
   ($\ell = 3$) and dyadic archimedean sharpness at $\ell = 2$.

## Main declarations

* `Iwasawa.TateChernBijection.milnorKTwoAddEquivAlgebraicK2`,
  `Iwasawa.TateChernBijection.cgsMilnorK2AddEquivAlgebraicK2`,
  `Iwasawa.TateChernBijection.tateMuTensorTwoH2EquivCgs`.
* `Iwasawa.TateChernBijection.exists_intValuation_neg_one_on_finset`,
  `Iwasawa.TateChernBijection.exists_unit_valuation_neg_one_on_finset`,
  `Iwasawa.TateChernBijection.infiniteInvAt_eq_zero_of_odd_torsion`,
  `Iwasawa.TateChernBijection.irreducible_X_pow_sub_C_adicCompletion_of_base_val`,
  `Iwasawa.TateChernBijection.exists_kummerBrauerClass_base_right_of_oddPrime`,
  `Iwasawa.TateChernBijection.mem_range_brauerGaloisSymbol_iff_oddPrime`.
* `Iwasawa.TateChernBijection.exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime`,
  `Iwasawa.TateChernBijection.surjective_tateGaloisSymbolMod_of_oddPrime`,
  `Iwasawa.TateChernBijection.surjective_galoisSymbol_of_oddPrime`,
  `Iwasawa.TateChernBijection.algebraicK2GaloisSymbol`,
  `Iwasawa.TateChernBijection.surjective_algebraicK2GaloisSymbol_of_oddPrime`.
* `Iwasawa.TateChernBijection.coprime_card_residueUnits_of_mem_sPrimesAboveSet`,
  `Iwasawa.TateChernBijection.subsingleton_residueUnits_tensor_padicInt_of_mem_sPrimesAboveSet`,
  `Iwasawa.TateChernBijection.padicIntTensorIncl`,
  `Iwasawa.TateChernBijection.surjective_padicIntTensorIncl_of_finite`,
  `Iwasawa.TateChernBijection.surjective_untensored_of_surjective_padicInt_linear_of_finite`,
  `Iwasawa.TateChernBijection.exists_nontrivial_rat_cubic_galoisSymbol_pair`,
  `Iwasawa.TateChernBijection.exists_rat_two_torsion_infiniteInvAt_ne_zero`.

## References

* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Ann. Sci.
  Éc. Norm. Supér. (4) **2** (1969), 1--62.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251--295.
-/

public section

noncomputable section

open Polynomial IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol hiding MilnorK2 MilnorK2Mod MuTensorTwo
open scoped AdicCompletionExtension NumberField TensorProduct

open PaperLib PaperLib.TateGaloisSymbol PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open PaperLib.Algebra.KTheory

namespace PaperLib.Iwasawa.TateChernBijection

universe u v

/-! ### 1. Matsumoto--Milnor $K_2$ Equivalences and Tensor-Square Cohomology Comparison -/

section MatsumotoEquivalences

private theorem milnorSym_eq_steinbergK2Symbol (R : Type u) [CommRing R] (u₀ v₀ : Rˣ) :
    Algebra.KTheory.milnorSym u₀ v₀ =
      SteinbergSymbolBridge.steinbergK2Symbol R u₀ v₀ := by
  apply Subtype.ext
  simp only [Algebra.KTheory.coe_milnorSym, SteinbergSymbolBridge.coe_steinbergK2Symbol,
    Algebra.KTheory.steinbergTorus_def, Algebra.KTheory.steinbergWeyl_def,
    SteinbergSymbolBridge.diagElem_def, SteinbergSymbolBridge.weylElem_def]

private theorem isK2SteinbergSymbol_milnorSymbolTwo (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F a b)) where
  map_mul_left u₁ u₂ b := by rw [TauCeti.milnorSymbolTwo_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [TauCeti.milnorSymbolTwo_mul_right, ofAdd_add]
  steinberg a ha := by rw [TauCeti.milnorSymbolTwo_steinberg F a ha, ofAdd_zero]

private theorem isK2SteinbergSymbol_cgsMilnorSymb (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (milnorSymb F a b)) where
  map_mul_left u₁ u₂ b := by rw [milnorSymb_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [milnorSymb_mul_right, ofAdd_add]
  steinberg a ha := by
    have hab : (a : F) + (Units.mk0 (1 - (a : F)) ha : F) = 1 := by
      rw [Units.val_mk0, add_sub_cancel]
    rw [milnorSymb_eq_zero_of_add_eq_one hab, ofAdd_zero]

/-- **Matsumoto--Milnor Inverse Homomorphism**: canonical additive homomorphism
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2` induced by
`k2SymbolLift`
(`\label{thm:tcb_matsumoto_milnor_equiv}`). -/
def algebraicK2ToMilnorHom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2 where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_milnorSymbolTwo F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- Evaluation of `algebraicK2ToMilnorHom F` on `Additive.ofMul (milnorSym a b)`. -/
@[scoped simp]
theorem algebraicK2ToMilnorHom_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2ToMilnorHom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      TauCeti.milnorSymbolTwo F a b := by
  dsimp only [algebraicK2ToMilnorHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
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

/-- **Canonical Matsumoto--Milnor Additive Isomorphism**
`TauCeti.MilnorKGroup F 2 ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` over any field `F :
Type u`
(`\label{thm:tcb_matsumoto_milnor_equiv}`). -/
def milnorKTwoAddEquivAlgebraicK2 (F : Type u) [Field F] :
    TauCeti.MilnorKGroup F 2 ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  AddMonoidHom.toAddEquiv
    (SteinbergSymbolBridge.milnorToAlgebraicK2Hom F)
    (algebraicK2ToMilnorHom F)
    (SteinbergSymbolBridge.milnorKTwo_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply,
        SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
        ← milnorSym_eq_steinbergK2Symbol, algebraicK2ToMilnorHom_milnorSym,
        AddMonoidHom.id_apply])
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, algebraicK2ToMilnorHom_milnorSym,
        SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
        ← milnorSym_eq_steinbergK2Symbol, AddMonoidHom.id_apply])

/-- Forward evaluation of `milnorKTwoAddEquivAlgebraicK2 F` on `milnorSymbolTwo F a b`. -/
@[scoped simp]
theorem milnorKTwoAddEquivAlgebraicK2_milnorSymbolTwo (F : Type u) [Field F] (a b : Fˣ) :
    milnorKTwoAddEquivAlgebraicK2 F (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
  change SteinbergSymbolBridge.milnorToAlgebraicK2Hom F (TauCeti.milnorSymbolTwo F a b) =
    Additive.ofMul (Algebra.KTheory.milnorSym a b)
  rw [SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
    milnorSym_eq_steinbergK2Symbol]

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
    (Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_cgsMilnorSymb F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- **Matsumoto Additive Isomorphism** between `MilnorK2 F` and `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)`
over any field `F : Type u` (`\label{thm:tcb_matsumoto_milnor_equiv}`). -/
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
  change cgsMilnorK2ToAlgebraicK2Hom F (milnorSymb F a b) =
    Additive.ofMul (Algebra.KTheory.milnorSym a b)
  rfl

private def mkEquivariantAddHom {G : Type*} [Monoid G] {M N : Type*}
    [AddMonoid M] [AddMonoid N] [DistribMulAction G M] [DistribMulAction G N]
    (f : M →+ N) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) : M →+[G] N where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_smul' := hf

private def explicitCoeff2Equiv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]
    (e : M ≃+ N) (he : Continuous e) (hesymm : Continuous e.symm)
    (hsmul : ∀ (g : G) (x : M), e (g • x) = g • e x) :
    H2 G M ≃+ H2 G N :=
  explicitMap2Equiv G M G N (ContinuousMulEquiv.refl G) e he hesymm hsmul

private def tateToCgsMuTensorTwoHom (F : Type u) [Field F] (m : ℕ) :
    TateCupSteinberg.MuTensorTwo F m →+
      ContinuousGaloisSymbol.MuTensorTwo F m :=
  TateCupSteinberg.muTensorTwoLift
    (ContinuousGaloisSymbol.muTensorTwoPairing F m)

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
  (ContinuousGaloisSymbol.muTensorTwoLift
    (LinearMap.mk₂ (ZMod m) (fun x y ↦ TateCupSteinberg.muTensorTwoPairing F m x y)
      (fun x₁ x₂ y ↦ by rw [map_add, AddMonoidHom.add_apply])
      (tatePairing_zmod_smul_left F m)
      (fun x y₁ y₂ ↦ map_add _ y₁ y₂)
      (tatePairing_zmod_smul_right F m))).toAddMonoidHom

/-- Canonical $G_F$-equivariant additive isomorphism between `TateCupSteinberg.MuTensorTwo F m` and
`ContinuousGaloisSymbol.MuTensorTwo F m` for `m ≠ 0`
(`\label{thm:tcb_matsumoto_milnor_equiv}`). -/
def tateMuTensorTwoEquivCgs (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    TateCupSteinberg.MuTensorTwo F m ≃+
      ContinuousGaloisSymbol.MuTensorTwo F m :=
  AddMonoidHom.toAddEquiv
    (tateToCgsMuTensorTwoHom F m)
    (cgsToTateMuTensorTwoHom F m)
    (TateCupSteinberg.muTensorTwoLift_unique fun x y ↦ by
      simp [tateToCgsMuTensorTwoHom, cgsToTateMuTensorTwoHom])
    (AddMonoidHom.ext fun z ↦
      @ContinuousGaloisSymbol.MuTensorTwo.inductionOn F _ m
        (fun w ↦ (tateToCgsMuTensorTwoHom F m).comp (cgsToTateMuTensorTwoHom F m) w = w) z
        (fun x y ↦ by simp [tateToCgsMuTensorTwoHom, cgsToTateMuTensorTwoHom])
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂]))

private theorem tateMuTensorTwoEquivCgs_smul (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (g : AbsoluteGaloisGroup F) (z : TateCupSteinberg.MuTensorTwo F m) :
    tateMuTensorTwoEquivCgs F m (g • z) = g • tateMuTensorTwoEquivCgs F m z :=
  TateCupSteinberg.muTensorTwoLift_smul
    (ContinuousGaloisSymbol.muTensorTwoPairing F m)
    (fun γ x y ↦ ContinuousGaloisSymbol.muTensorTwoPairing_smul γ x y) g z

/-- Canonical degree-$2$ continuous cohomology isomorphism intertwining
`TateCupSteinberg.MuTensorTwo F m` and `ContinuousGaloisSymbol.MuTensorTwo F m`
(`\label{thm:tcb_matsumoto_milnor_equiv}`). -/
def tateMuTensorTwoH2EquivCgs (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) ≃+
      H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m) :=
  explicitCoeff2Equiv (tateMuTensorTwoEquivCgs F m)
    continuous_of_discreteTopology continuous_of_discreteTopology (tateMuTensorTwoEquivCgs_smul F m)

/-- `tateMuTensorTwoH2EquivCgs` carries `TateGaloisSymbol.galoisSymbol F m hm {a, b}_m` to
`tateGaloisSymbolMod F m hm {a, b}_m`. -/
theorem tateMuTensorTwoH2EquivCgs_galoisSymbol_symbol (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    tateMuTensorTwoH2EquivCgs F m
        (TateGaloisSymbol.galoisSymbol F m hm (MilnorK2Mod.symbol m a b)) =
      tateGaloisSymbolMod F m hm (milnorSymbMod F m a b) := by
  rw [TateGaloisSymbol.galoisSymbol_symbol, TateCupSteinberg.kummerCup_def,
    tateGaloisSymbolMod_milnorSymbMod,
    kummerCupSymb_eq_explicitCup11 F m hm
      (ContinuousGaloisSymbol.MuTensorTwo F m)
      (ContinuousGaloisSymbol.muTensorTwoPairing F m)
      ContinuousGaloisSymbol.muTensorTwoPairing_smul a b]
  have heqv : tateMuTensorTwoH2EquivCgs F m
      (TateCupSteinberg.cupClasses F m (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) =
    explicitCoeff2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m)
      (mkEquivariantAddHom (tateMuTensorTwoEquivCgs F m).toAddMonoidHom
        (tateMuTensorTwoEquivCgs_smul F m)) continuous_of_discreteTopology
      (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (TateCupSteinberg.MuTensorTwo F m) (TateCupSteinberg.muTensorTwoPairing F m)
        continuous_of_discreteTopology (TateCupSteinberg.muTensorTwoPairing_smul F m)
        (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd) := by
    dsimp only [tateMuTensorTwoH2EquivCgs, explicitCoeff2Equiv]
    refine (explicitMap2Equiv_apply (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m)
      (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m)
      (ContinuousMulEquiv.refl (AbsoluteGaloisGroup F)) (tateMuTensorTwoEquivCgs F m) _ _ _
      (TateCupSteinberg.cupClasses F m
        (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd)).trans ?_
    rw [explicitCoeff2_eq_explicitMap2]
    rfl
  rw [heqv]
  have hnat := explicitCup11_naturality_discrete (AbsoluteGaloisGroup F)
    (KummerCoeff F m) (KummerCoeff F m) (TateCupSteinberg.MuTensorTwo F m)
    (KummerCoeff F m) (KummerCoeff F m)
    (ContinuousGaloisSymbol.MuTensorTwo F m)
    (TateCupSteinberg.muTensorTwoPairing F m) (TateCupSteinberg.muTensorTwoPairing_smul F m)
    (ContinuousGaloisSymbol.muTensorTwoPairing F m)
    (fun γ x y ↦ ContinuousGaloisSymbol.muTensorTwoPairing_smul γ x y)
    (DistribMulActionHom.id _) (DistribMulActionHom.id _)
    (mkEquivariantAddHom (tateMuTensorTwoEquivCgs F m).toAddMonoidHom
      (tateMuTensorTwoEquivCgs_smul F m))
    (fun x y ↦ TateCupSteinberg.muTensorTwoLift_pairing
      (ContinuousGaloisSymbol.muTensorTwoPairing F m) x y)
    (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd
  rw [hnat, explicitCoeff1_id]
  rfl

end MatsumotoEquivalences

/-! ### 2. Simultaneous Dedekind Uniformizers and Odd-Prime Cyclic Kummer--Brauer Splitting -/

section UniformizerAndBrauerSplitting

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

/-- **Simultaneous integral Dedekind uniformizer supply** (`\label{prop:tcb_kummer_brauer_split}`):
for any finite set `T` of height-one primes of a Dedekind domain `R`, there exists a nonzero
element `r ∈ R` whose `v`-adic integral valuation equals `WithZero.exp (-1 : ℤ)` at every `v ∈ T`.
-/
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

/-- **Simultaneous fraction-field unit uniformizer supply**
(`\label{prop:tcb_kummer_brauer_split}`): for any Dedekind domain `R` with fraction field `K` and
any finite set `T` of height-one primes of `R`, there exists a unit `b : Kˣ` such that
`v.valuation K (b : K) = WithZero.exp (-1 : ℤ)` for every `v ∈ T`. -/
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

/-- **Archimedean Brauer vanishing for odd torsion** (`\label{prop:tcb_kummer_brauer_split}`): at
every infinite place `w` of a field `K`, any class `x ∈ Br K` killed by an odd integer `m`
satisfies `infiniteInvAt K w x = 0`. -/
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

/-- **Tamely bounded local Kummer irreducibility** (`\label{prop:tcb_kummer_brauer_split}`): let
`E/F` be an extension of number fields of degree `[E : F] < ℓ` for a prime `ℓ`, with `ζ ∈ E` a
primitive `ℓ`-th root of unity. For any finite place `v` of `E` lying over `v₀` of `F` and any
`b₀ ∈ Fˣ` with `v₀.valuation F b₀ = WithZero.exp (-1)`, the binomial `X ^ ℓ - C b₀` is irreducible
over the adic completion `v.adicCompletion E`. -/
theorem irreducible_X_pow_sub_C_adicCompletion_of_base_val
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdeg : Module.finrank F E < ℓ)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) (v : HeightOneSpectrum (𝓞 E))
    {b₀ : Fˣ} (hb₀ : (v.under (𝓞 F)).valuation F (b₀ : F) = WithZero.exp (-1 : ℤ)) :
    Irreducible ((X : (v.adicCompletion E)[X]) ^ ℓ -
      C (algebraMap F (v.adicCompletion E) (b₀ : F))) := by
  have instNeZeroL : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let v₀ : HeightOneSpectrum (𝓞 F) := v.under (𝓞 F)
  have instLies : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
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

/-- **Global odd-prime Brauer Kummer splitting with base-field radical**
(`\label{prop:tcb_kummer_brauer_split}`): let `E/F` be an extension of number fields of degree
`[E : F] < ℓ` for an odd prime `ℓ ≠ 2`, with `ζ ∈ E` a primitive `ℓ`-th root of unity. Then every
`x ∈ Br E` satisfying `ℓ • x = 0` is represented as
`kummerBrauerClass ζ hζ a (Units.map (algebraMap F E) b₀)` for some `a ∈ Eˣ` and `b₀ ∈ Fˣ`. -/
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
  have instFinEL : FiniteDimensional E L := adjoin.finiteDimensional hs_int
  have instNFL : NumberField L := NumberField.of_module_finite E L
  let sL : L := AdjoinSimple.gen E s
  have hsL : sL ^ ℓ = algebraMap E L (bE : E) := Subtype.ext (by simpa [sL] using hs)
  have hgenL : E⟮sL⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top s
  have instGalEL : IsGalois E L := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hsL hgenL
  obtain ⟨g, hg, hdvd, hgs⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hsL hgenL
  have instSepEL : Algebra.IsSeparable E L := IsGalois.to_isSeparable
  let ι : L →ₐ[E] SeparableClosure E := IsSepClosed.lift
  have hxL : brBaseChange E L x = 0 := by
    apply brLocalization_injective L
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun u ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply]
      let v : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
      have instLiesWV : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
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
        have instFinEvLw : FiniteDimensional Ev Lw := inferInstance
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

/-- **Single Kummer--Brauer symbol representation of odd-prime global Brauer torsion**
(`\label{prop:tcb_kummer_brauer_split}`): over any number field `E` containing a primitive `ℓ`-th
root of unity `ζ` (`ℓ ≠ 2` prime), every `ℓ`-torsion Brauer class `x ∈ Br E` equals
`kummerBrauerClass ζ hζ a b` for some `a, b ∈ Eˣ`. -/
theorem exists_kummerBrauerClass_of_oddPrime_torsion
    (E : Type) [Field E] [NumberField E] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) {x : Br E} (hx : ℓ • x = 0) :
    ∃ a b : Eˣ, kummerBrauerClass ζ hζ a b = x := by
  have hdeg : Module.finrank E E < ℓ := by
    rw [Module.finrank_self]
    exact hℓ.one_lt
  obtain ⟨a, b₀, hab⟩ := exists_kummerBrauerClass_base_right_of_oddPrime (F := E) (E := E)
    hℓ hℓ2 hdeg hζ hx
  exact ⟨a, b₀, by simpa using hab⟩

/-- **Exact image of `TateGaloisSymbol.brauerGaloisSymbol` on `Br(E)[ℓ]`**
(`\label{prop:tcb_kummer_brauer_split}`): over a number field `E` containing a primitive `ℓ`-th
root of unity `ζ` (`ℓ ≠ 2` prime), the range of `brauerGaloisSymbol E ℓ hm ζ hζ` equals
`{x : Br E | ℓ • x = 0}`. -/
theorem mem_range_brauerGaloisSymbol_iff_oddPrime
    (E : Type) [Field E] [NumberField E] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : E)) (ζ : E) (hζ : IsPrimitiveRoot ζ ℓ) (x : Br E) :
    x ∈ (TateGaloisSymbol.brauerGaloisSymbol E ℓ hm ζ hζ).range ↔ ℓ • x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [← map_nsmul, MilnorK2Mod.nsmul_eq_zero, map_zero]
  · intro hx
    obtain ⟨a, b, rfl⟩ := exists_kummerBrauerClass_of_oddPrime_torsion E hℓ hℓ2 hζ hx
    exact ⟨MilnorK2Mod.symbol ℓ a b,
      TateGaloisSymbol.brauerGaloisSymbol_symbol E ℓ hm ζ hζ a b⟩

end UniformizerAndBrauerSplitting

/-! ### 3. Universe-Polymorphic Odd-Prime Global Galois Symbol Surjectivity (Tate 1976, Thm. 5.1) -/

section UniversePolymorphicSurjectivity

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
  have instNeZeroSep : NeZero (ℓ : SeparableClosure F) := ⟨hm_sep.ne_zero⟩
  have instRootsSep : HasEnoughRootsOfUnity (SeparableClosure F) ℓ :=
    IsSepClosed.hasEnoughRootsOfUnity (SeparableClosure F) ℓ
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) ℓ
  have hζ_int : IsIntegral F ζ₀ := (hζ₀.isIntegral hℓ.pos).tower_top
  have instFinAdj : FiniteDimensional F ↥(F⟮ζ₀⟯) := adjoin.finiteDimensional hζ_int
  have instNFAdj : NumberField ↥(F⟮ζ₀⟯) := NumberField.of_module_finite F ↥(F⟮ζ₀⟯)
  exact ⟨↥(F⟮ζ₀⟯), inferInstance, inferInstance, inferInstance, inferInstance,
    (F⟮ζ₀⟯).val, AdjoinSimple.gen F ζ₀,
    (IsPrimitiveRoot.map_iff_of_injective (F⟮ζ₀⟯).val.injective).mp hζ₀,
    finrank_adjoin_isPrimitiveRoot_lt_prime hℓ hζ₀⟩

private lemma exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime_typeZero
    (F : Type) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F ℓ)) :
    ∃ u v : Fˣ, tateGaloisSymbolMod F ℓ hm (milnorSymbMod F ℓ u v) = y := by
  have instFactL : Fact ℓ.Prime := ⟨hℓ⟩
  have instNeZeroL : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨E, instFE, instNFE, instAlgFE, instFinFE, σ, ζE, hζE, hdeg⟩ :=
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
  have instIrr : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hα_int⟩
  let F₀ : Type := AdjoinRoot (minpoly ℚ α)
  let eAlg : F₀ ≃ₐ[ℚ] F :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have instFinF₀ : FiniteDimensional ℚ F₀ := Module.Finite.equiv eAlg.symm.toLinearEquiv
  have instCharF₀ : CharZero F₀ :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℚ) ((algebraMap ℚ F₀).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have instNFF₀ : NumberField F₀ := ⟨⟩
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

private def sepClosureLift (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  IsSepClosed.lift

private def sepClosureInvAlgHom {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (eSep : SeparableClosure L ≃+* SeparableClosure K)
    (hcomm : ∀ c : K, eSep.symm (algebraMap K (SeparableClosure K) c) =
      algebraMap L (SeparableClosure L) (algebraMap K L c)) :
    SeparableClosure K →ₐ[K] SeparableClosure L where
  toRingHom := eSep.symm.toRingHom
  commutes' := hcomm

private def baseChangeH2Map (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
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
  let τ := @sepClosureLift F₀ F _ _ alg₁
  let σ₀ := @sepClosureLift F F₀ _ _ alg₂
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
  let τInv := @sepClosureInvAlgHom F F₀ _ _ alg₂ eSep fun c ↦ eSep.injective <| by
    change eSep (eSep.symm (algebraMap F (SeparableClosure F) c)) =
      τ (algebraMap F₀ (SeparableClosure F₀) (e.symm c))
    have hcomm_c : τ (algebraMap F₀ (SeparableClosure F₀) (e.symm c)) =
        algebraMap F (SeparableClosure F) (e (e.symm c)) := τ.commutes (e.symm c)
    rw [eSep.apply_symm_apply, hcomm_c, e.apply_symm_apply]
  have hτ_right : ∀ z : SeparableClosure F, τ (τInv z) = z := eSep.apply_symm_apply
  let mapFwd := @baseChangeH2Map F₀ F _ _ alg₁ m τ
  let mapBwd := @baseChangeH2Map F F₀ _ _ alg₂ m τInv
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
        (fun a b ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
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
      dsimp only [mapFwd, mapBwd, baseChangeH2Map]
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
    tateGaloisSymbolMod F m (@isUnit_natCast_map F₀ _ F _ alg₁ m hm₀)
      (ContinuousGaloisSymbol.MilnorK2Mod.map e.toRingHom m
        (milnorSymbMod F₀ m u₀ v₀)) at hbc
  rw [huv₀, hFwdBwd, ContinuousGaloisSymbol.MilnorK2Mod.map_milnorSymbMod] at hbc
  exact hbc.symm

/-- **Tate's Single-Symbol Global Galois Symbol Theorem (`Type u`)**
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`): for every algebraic number field
`F : Type u` in any universe `u` and every odd prime `ℓ ≠ 2`, every class in
`H2 (AbsoluteGaloisGroup F) (MuTensorTwo F ℓ)` is the image under `tateGaloisSymbolMod F ℓ hm` of a
single pure Steinberg symbol `milnorSymbMod F ℓ u v`. -/
theorem exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F ℓ)) :
    ∃ u v : Fˣ, tateGaloisSymbolMod F ℓ hm (milnorSymbMod F ℓ u v) = y := by
  obtain ⟨F₀, instFF₀, instNFF₀, ⟨e⟩⟩ := exists_small_numberField_ringEquiv F
  have hm₀ : IsUnit (ℓ : F₀) := by
    simpa using hm.map e.symm.toRingHom
  exact exists_milnorSymbMod_of_ringEquiv e hm₀ hm
    (exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime_typeZero F₀ hℓ hℓ2 hm₀) y

/-- **Unconditional Surjectivity of `tateGaloisSymbolMod` (`Type u`)** over every number field
`F : Type u` at every odd prime `ℓ ≠ 2` (Tate 1976, Theorem 5.1 / §6)
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`). -/
theorem surjective_tateGaloisSymbolMod_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F)) :
    Function.Surjective (tateGaloisSymbolMod F ℓ hm) := fun y ↦ by
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime F hℓ hℓ2 hm y
  exact ⟨milnorSymbMod F ℓ u v, huv⟩

/-- **Single-Symbol Surjectivity of `TateGaloisSymbol.galoisSymbol` (`Type u`)** over every number
field `F : Type u` at every odd prime `ℓ ≠ 2`
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`). -/
theorem exists_symbol_galoisSymbol_eq_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F))
    (y : H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F ℓ)) :
    ∃ u v : Fˣ, TateGaloisSymbol.galoisSymbol F ℓ hm (MilnorK2Mod.symbol ℓ u v) = y := by
  have instNeZeroL : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime F hℓ hℓ2 hm
    (tateMuTensorTwoH2EquivCgs F ℓ y)
  refine ⟨u, v, (tateMuTensorTwoH2EquivCgs F ℓ).injective ?_⟩
  rw [tateMuTensorTwoH2EquivCgs_galoisSymbol_symbol]
  exact huv

/-- **Unconditional Surjectivity of `TateGaloisSymbol.galoisSymbol` (`Type u`)** over every number
field `F : Type u` at every odd prime `ℓ ≠ 2`
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`). -/
theorem surjective_galoisSymbol_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F)) :
    Function.Surjective (TateGaloisSymbol.galoisSymbol F ℓ hm) := fun y ↦ by
  obtain ⟨u, v, huv⟩ := exists_symbol_galoisSymbol_eq_of_oddPrime F hℓ hℓ2 hm y
  exact ⟨MilnorK2Mod.symbol ℓ u v, huv⟩

/-- **Quillen--Tate Galois Symbol on `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)`** induced
via Matsumoto's
isomorphism `cgsMilnorK2AddEquivAlgebraicK2 F`
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`). -/
@[expose] def algebraicK2GaloisSymbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      H2 (AbsoluteGaloisGroup F) (ContinuousGaloisSymbol.MuTensorTwo F m) :=
  (tateGaloisSymbol F m hm).comp (cgsMilnorK2AddEquivAlgebraicK2 F).symm.toAddMonoidHom

/-- Evaluating `algebraicK2GaloisSymbol F m hm` on `Additive.ofMul (milnorSym a b)` recovers
`tateGaloisSymbolMod F m hm (milnorSymbMod F m a b)`. -/
@[scoped simp]
theorem algebraicK2GaloisSymbol_milnorSym (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) :
    algebraicK2GaloisSymbol F m hm (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      tateGaloisSymbolMod F m hm (milnorSymbMod F m a b) := by
  rw [algebraicK2GaloisSymbol, AddMonoidHom.comp_apply,
    ← cgsMilnorK2AddEquivAlgebraicK2_milnorSymb, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  rfl

/-- **Unconditional Surjectivity of `algebraicK2GaloisSymbol` (`Type u`)** over every number field
`F : Type u` at every odd prime `ℓ ≠ 2`
(`\label{thm:tcb_odd_prime_galois_symbol_surjective}`). -/
theorem surjective_algebraicK2GaloisSymbol_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hm : IsUnit (ℓ : F)) :
    Function.Surjective (algebraicK2GaloisSymbol F ℓ hm) := fun y ↦ by
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime F hℓ hℓ2 hm y
  exact ⟨Additive.ofMul (Algebra.KTheory.milnorSym u v),
    (algebraicK2GaloisSymbol_milnorSym F ℓ hm u v).trans huv⟩

end UniversePolymorphicSurjectivity

/-! ### 4. Prime-to-`ℓ` Residue-Unit Vanishing, Integral Tensor Surjectivity, and Examples -/

section ResidueVanishingAndIntegralChernTransfer

private lemma exists_pow_mul_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = ℓ ^ k * m ∧ ¬ ℓ ∣ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_pos
    by_cases hdvd : ℓ ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hn_pos
      have hq_lt : q < ℓ * q := lt_mul_of_one_lt_left hq_pos hℓ.one_lt
      obtain ⟨k, m, hq_eq, hm_ndvd⟩ := ih q hq_lt hq_pos
      refine ⟨k + 1, m, ?_, hm_ndvd⟩
      rw [hq_eq, pow_succ', mul_assoc]
    · exact ⟨0, n, (one_mul n).symm, hdvd⟩

private lemma fintypeCard_nsmul_eq_zero {A : Type*} [AddCommGroup A] [Fintype A] (x : A) :
    Fintype.card A • x = 0 := by
  have hcard : Fintype.card (Multiplicative A) = Fintype.card A :=
    Fintype.card_congr Multiplicative.toAdd
  have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative A) = 1 := pow_card_eq_one
  rw [hcard, ← ofAdd_nsmul] at hpow
  exact Multiplicative.ofAdd.injective (hpow.trans ofAdd_zero.symm)

/-- **Prime-to-$\ell$ residue-unit cardinality at primes above $\ell$**
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`): for every number field $F$, prime $\ell$,
and prime $v \in S_\ell$, the multiplicative group $(\mathcal{O}_F / \mathfrak{p}_v)^\times$ is
finite of cardinality coprime to $\ell$. -/
theorem coprime_card_residueUnits_of_mem_sPrimesAboveSet (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ sPrimesAboveSet F ℓ) :
    Nat.Coprime (Nat.card (𝓞 F ⧸ v.asIdeal)ˣ) ℓ := by
  classical
  have instMax : v.asIdeal.IsMaximal := v.isMaximal
  let instFieldK : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have instFinK : Finite (𝓞 F ⧸ v.asIdeal) :=
    MinkowskiReduction.finite_quotient_asIdeal F v
  let instFTK : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let instFTU : Fintype (𝓞 F ⧸ v.asIdeal)ˣ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)ˣ
  have hℓ0 : (ℓ : 𝓞 F ⧸ v.asIdeal) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hv
  have hdvd_char : ringChar (𝓞 F ⧸ v.asIdeal) ∣ ℓ :=
    (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) ℓ).mp hℓ0
  have hchar_eq : ringChar (𝓞 F ⧸ v.asIdeal) = ℓ :=
    (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar (𝓞 F ⧸ v.asIdeal)) hℓ.out).mp hdvd_char
  have instCharL : CharP (𝓞 F ⧸ v.asIdeal) ℓ := hchar_eq ▸ ringChar.charP (𝓞 F ⧸ v.asIdeal)
  let φ : ZMod ℓ →+* (𝓞 F ⧸ v.asIdeal) := ZMod.castHom dvd_rfl (𝓞 F ⧸ v.asIdeal)
  have hcard_rng : Nat.card φ.toAddMonoidHom.range = ℓ := by
    have heqv := Equiv.ofBijective φ.toAddMonoidHom.rangeRestrict
      ⟨fun a b h ↦ φ.injective (congrArg Subtype.val h), φ.toAddMonoidHom.rangeRestrict_surjective⟩
    exact (Nat.card_congr heqv.symm).trans (Nat.card_zmod ℓ)
  have hdvd_K : ℓ ∣ Nat.card (𝓞 F ⧸ v.asIdeal) := by
    rw [← hcard_rng]
    exact ⟨φ.toAddMonoidHom.range.index, (AddSubgroup.card_mul_index φ.toAddMonoidHom.range).symm⟩
  let optEquiv : Option (𝓞 F ⧸ v.asIdeal)ˣ ≃ (𝓞 F ⧸ v.asIdeal) :=
    { toFun := fun o ↦ Option.casesOn o 0 fun u ↦ (u : 𝓞 F ⧸ v.asIdeal)
      invFun := fun x ↦ if hx : x = 0 then none else some (Units.mk0 x hx)
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero]
      right_inv := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          simp
        · simp [hx] }
  have hcard_K : Nat.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal)ˣ + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr optEquiv,
      Fintype.card_option]
  refine (hℓ.out.coprime_iff_not_dvd.mpr fun hdvd_U ↦ ?_).symm
  rw [hcard_K] at hdvd_K
  exact hℓ.out.not_dvd_one ((Nat.dvd_add_right hdvd_U).mp hdvd_K)

/-- **Vanishing of $\mathbb{Z}_\ell$-tensor product for finite prime-to-$\ell$ abelian groups**
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`): if `A` is a finite additive commutative
group with `Nat.Coprime (Nat.card A) ℓ`, then `TensorProduct ℤ A ℤ_[ℓ]` is a subsingleton. -/
theorem subsingleton_tensor_padicInt_of_coprime_card (ℓ : ℕ) [Fact ℓ.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hcop : Nat.Coprime (Nat.card A) ℓ) :
    Subsingleton (TensorProduct ℤ A ℤ_[ℓ]) := by
  let instFTA : Fintype A := Fintype.ofFinite A
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := ℓ) hcop.symm
  have hzero : ∀ t : TensorProduct ℤ A ℤ_[ℓ], t = 0 := fun t ↦
    TensorProduct.inductionOn (motive := fun z ↦ z = 0) t
      (fun a c ↦ by
        have hc : c = (Nat.card A : ℤ_[ℓ]) * (↑u⁻¹ * c) := by
          rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
        have hsmul_c : c = (Nat.card A : ℤ) • (↑u⁻¹ * c) := by
          rw [natCast_zsmul, nsmul_eq_mul, ← hc]
        rw [hsmul_c, ← TensorProduct.smul_tmul, natCast_zsmul,
          Nat.card_eq_fintype_card, fintypeCard_nsmul_eq_zero a, TensorProduct.zero_tmul])
      fun x y hx hy ↦ by rw [hx, hy, add_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- **Residue-unit $\mathbb{Z}_\ell$-tensor vanishing at $v \mid \ell$**
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`): at every prime $v \in S_\ell$ of a number
field $F$, `TensorProduct ℤ (Additive (𝓞 F ⧸ v.asIdeal)ˣ) ℤ_[ℓ]` vanishes identically. -/
theorem subsingleton_residueUnits_tensor_padicInt_of_mem_sPrimesAboveSet (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ sPrimesAboveSet F ℓ) :
    Subsingleton (TensorProduct ℤ (Additive (𝓞 F ⧸ v.asIdeal)ˣ) ℤ_[ℓ]) := by
  have instMax : v.asIdeal.IsMaximal := v.isMaximal
  let instFieldK : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have instFinK : Finite (𝓞 F ⧸ v.asIdeal) :=
    MinkowskiReduction.finite_quotient_asIdeal F v
  have instFinAdd : Finite (Additive (𝓞 F ⧸ v.asIdeal)ˣ) := inferInstance
  have hcard_eq : Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ) = Nat.card (𝓞 F ⧸ v.asIdeal)ˣ :=
    Nat.card_congr Additive.toMul
  exact subsingleton_tensor_padicInt_of_coprime_card ℓ (Additive (𝓞 F ⧸ v.asIdeal)ˣ)
    (hcard_eq ▸ coprime_card_residueUnits_of_mem_sPrimesAboveSet ℓ hv)

/-- Canonical untensored inclusion homomorphism `a ↦ a ⊗ₜ[ℤ] (1 : ℤ_[ℓ])`
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`). -/
def padicIntTensorIncl (ℓ : ℕ) [Fact ℓ.Prime] (A : Type*) [AddCommGroup A] :
    A →+ TensorProduct ℤ A ℤ_[ℓ] where
  toFun a := a ⊗ₜ[ℤ] (1 : ℤ_[ℓ])
  map_zero' := by simp
  map_add' x y := TensorProduct.add_tmul x y (1 : ℤ_[ℓ])

/-- **Unconditional surjectivity of `a ↦ a ⊗ₜ[ℤ] 1` for every finite abelian group**
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`): when `A` is finite, every element of
`TensorProduct ℤ A ℤ_[ℓ]` is a pure tensor `y ⊗ₜ[ℤ] 1` for some `y ∈ A`. -/
theorem surjective_padicIntTensorIncl_of_finite (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] :
    Function.Surjective (padicIntTensorIncl ℓ A) := by
  let instFTA : Fintype A := Fintype.ofFinite A
  let N : ℕ := Fintype.card A
  have hN_pos : 0 < N := Fintype.card_pos
  obtain ⟨k, m, hN_eq, hm_ndvd⟩ := exists_pow_mul_not_dvd hℓ.out N hN_pos
  have hcop : ℓ.Coprime m := hℓ.out.coprime_iff_not_dvd.mpr hm_ndvd
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := ℓ) hcop
  have instNeZeroPow : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.out.ne_zero⟩
  intro t
  refine TensorProduct.inductionOn
    (motive := fun z ↦ ∃ y : A, padicIntTensorIncl ℓ A y = z) t
    (fun x c ↦ ?_)
    (fun t₁ t₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]⟩)
  let a : ℕ := (PadicInt.toZModPow k c).val
  have hmod_eq : PadicInt.toZModPow k (a : ℤ_[ℓ]) = PadicInt.toZModPow k c := by
    dsimp only [a]
    rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
  obtain ⟨d, hd⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub k).mp hmod_eq
  let s : ℤ_[ℓ] := ↑u⁻¹ * d
  have hc_decomp : c = (a : ℤ) • (1 : ℤ_[ℓ]) + (N : ℤ) • s := by
    rw [natCast_zsmul, nsmul_one, natCast_zsmul, nsmul_eq_mul]
    have hms : (m : ℤ_[ℓ]) * s = d := by
      dsimp only [s]
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    have hNs : (N : ℤ_[ℓ]) * s = (ℓ : ℤ_[ℓ]) ^ k * d := by
      rw [hN_eq, Nat.cast_mul, Nat.cast_pow, mul_assoc, hms]
    rw [hNs]
    linear_combination hd
  refine ⟨a • x, ?_⟩
  change (a • x) ⊗ₜ[ℤ] (1 : ℤ_[ℓ]) = x ⊗ₜ[ℤ] c
  rw [hc_decomp, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, natCast_zsmul,
    ← TensorProduct.smul_tmul, natCast_zsmul, fintypeCard_nsmul_eq_zero x,
    TensorProduct.zero_tmul, add_zero]

/-- **Untensored Chern surjectivity transfer from $\mathbb{Z}_\ell$-tensored surjectivity**
(`\label{thm:tcb_residue_vanishing_and_chern_transfer}`): for any finite abelian group `A` (such as
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` when finite) and any target additive group
`H`, every
surjective homomorphism `Φ : TensorProduct ℤ A ℤ_[ℓ] →+ H` restricts along `padicIntTensorIncl ℓ A`
to a surjective untensored homomorphism `A →+ H`. -/
theorem surjective_untensored_of_surjective_padicInt_linear_of_finite (ℓ : ℕ) [Fact ℓ.Prime]
    {A H : Type*} [AddCommGroup A] [Finite A] [AddCommGroup H]
    (Φ : TensorProduct ℤ A ℤ_[ℓ] →+ H) (hsurj : Function.Surjective Φ) :
    Function.Surjective (Φ.comp (padicIntTensorIncl ℓ A)) :=
  hsurj.comp (surjective_padicIntTensorIncl_of_finite ℓ A)

/-- **Concrete nontrivial odd-prime symbol pair (`ℓ = 3`)**
(`\label{prop:tcb_cubic_pair_and_dyadic_sharpness}`): over the Eisenstein cyclotomic number
field `CyclotomicField 3 ℚ`, there exists a nonzero cohomology class
`y ∈ H²(G_{ℚ(ζ₃)}, μ_3^{⊗ 2})` (`y ≠ 0`) together with units `u, v` whose mod-`3` Steinberg
symbol `{u, v}_3 ≠ 0` maps to `y` under `tateGaloisSymbolMod`. -/
theorem exists_nontrivial_rat_cubic_galoisSymbol_pair :
    ∃ (hm : IsUnit ((3 : ℕ) : CyclotomicField 3 ℚ))
      (u v : (CyclotomicField 3 ℚ)ˣ)
      (y : H2 (AbsoluteGaloisGroup (CyclotomicField 3 ℚ))
        (ContinuousGaloisSymbol.MuTensorTwo (CyclotomicField 3 ℚ) 3)),
      y ≠ 0 ∧ milnorSymbMod (CyclotomicField 3 ℚ) 3 u v ≠ 0 ∧
        tateGaloisSymbolMod (CyclotomicField 3 ℚ) 3 hm
          (milnorSymbMod (CyclotomicField 3 ℚ) 3 u v) = y := by
  classical
  let E := CyclotomicField 3 ℚ
  have h3 : Nat.Prime 3 := by decide
  have h3_ne2 : (3 : ℕ) ≠ 2 := by decide
  have instFact3 : Fact (Nat.Prime 3) := ⟨h3⟩
  have instNeZero3 : NeZero (3 : ℕ) := ⟨by decide⟩
  have halg : CyclotomicField.algebra 3 ℚ = (inferInstance : Algebra ℚ E) :=
    Subsingleton.elim _ _
  have instCyc3 : IsCyclotomicExtension {3} ℚ E :=
    @Eq.ndrec (Algebra ℚ E) (CyclotomicField.algebra 3 ℚ)
      (fun alg ↦ @IsCyclotomicExtension {3} ℚ E _ _ alg)
      (CyclotomicField.isCyclotomicExtension 3 ℚ) (inferInstance : Algebra ℚ E) halg
  let ζE : E := IsCyclotomicExtension.zeta 3 ℚ E
  have hζE : IsPrimitiveRoot ζE 3 := IsCyclotomicExtension.zeta_spec 3 ℚ E
  have hm : IsUnit ((3 : ℕ) : E) := by simp
  let p₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let p₅ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, by decide⟩
  have hp25 : p₂ ≠ p₅ := fun heq ↦ by
    have hv : (2 : ℕ) = 5 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective heq)
    omega
  obtain ⟨w₁, hw₁⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) p₂
  obtain ⟨w₂, hw₂⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) p₅
  have hw12 : w₁ ≠ w₂ := fun heq ↦ hp25 (hw₁.symm.trans ((congrArg _ heq).trans hw₂))
  let t₁ : AddCircle (1 : ℚ) := ((1 / 3 : ℚ) : AddCircle (1 : ℚ))
  let t₂ : AddCircle (1 : ℚ) := ((-1 / 3 : ℚ) : AddCircle (1 : ℚ))
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    rw [zsmul_one] at hz
    have hmul : 3 * (z : ℚ) = 1 := by linarith
    have hdvd : (3 : ℤ) ∣ 1 := ⟨z, (by exact_mod_cast hmul : 3 * z = 1).symm⟩
    omega
  let S : Finset (HeightOneSpectrum (𝓞 E)) := {w₁, w₂}
  let f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) :=
    fun v ↦ if v = w₁ then t₁ else if v = w₂ then t₂ else 0
  have hS : ∀ v ∉ S, f v = 0 := fun v hv ↦ by
    have hv1 : v ≠ w₁ := fun h ↦ hv (by simp [S, h])
    have hv2 : v ≠ w₂ := fun h ↦ hv (by simp [S, h])
    simp [f, hv1, hv2]
  have hsum : ∑ v ∈ S, f v + ∑ _w : InfinitePlace E, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_pair hw12, Finset.sum_const_zero, add_zero]
    simp only [f, ↓reduceIte, hw12.symm]
    dsimp only [t₁, t₂]
    rw [← AddCircle.coe_add]
    norm_num
  obtain ⟨x, hfin_x, hinf_x⟩ := exists_br_of_sum_eq_zero E S f hS (fun _ ↦ 0)
    (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h := hfin_x w₁
    rw [hx0, map_zero] at h
    simp only [f, ↓reduceIte] at h
    exact ht₁_ne h.symm
  have hx_tors : 3 • x = 0 := by
    apply brLocalization_injective E
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff,
        map_nsmul, hfin_x v]
      by_cases hv1 : v = w₁
      · rw [hv1]
        have hf1 : f w₁ = t₁ := by simp only [f, ↓reduceIte]
        rw [hf1]
        dsimp only [t₁]
        rw [← AddCircle.coe_nsmul]
        norm_num
      · by_cases hv2 : v = w₂
        · rw [hv2]
          have hf2 : f w₂ = t₂ := by simp only [f, hw12.symm, ↓reduceIte]
          rw [hf2]
          dsimp only [t₂]
          rw [← AddCircle.coe_nsmul]
          have hneg : (3 : ℕ) • (-1 / 3 : ℚ) = (-1 : ℤ) • (1 : ℚ) := by norm_num
          rw [hneg, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
        · simp [f, hv1, hv2]
    · rw [Prod.snd_zero, Pi.zero_apply, brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff,
        map_nsmul, hinf_x w, smul_zero]
  obtain ⟨z_mu, hz_mu⟩ := (h2MuToBr_range 3 E hm x).mpr hx_tors
  let m_mu := (muNRepH2Equiv 3 E).symm z_mu
  let y_tate : H2 (AbsoluteGaloisGroup E) (TateCupSteinberg.MuTensorTwo E 3) :=
    (TateCupSteinberg.zetaContractionH2Equiv ζE hζE).symm m_mu
  let y := tateMuTensorTwoH2EquivCgs E 3 y_tate
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne <| by
    rw [← hz_mu]
    have hyt0 : y_tate = 0 := (tateMuTensorTwoH2EquivCgs E 3).map_eq_zero_iff.mp hy0
    have hm0 : m_mu = 0 :=
      (TateCupSteinberg.zetaContractionH2Equiv ζE hζE).symm.map_eq_zero_iff.mp hyt0
    have hz0 : z_mu = 0 := (muNRepH2Equiv 3 E).symm.map_eq_zero_iff.mp hm0
    rw [hz0, (h2MuToBr 3 E).map_zero]
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime E h3 h3_ne2 hm y
  have hsym_ne : milnorSymbMod E 3 u v ≠ 0 := fun hs0 ↦ by
    rw [hs0, map_zero] at huv
    exact hy_ne huv.symm
  exact ⟨hm, u, v, y, hy_ne, hsym_ne, huv⟩

/-- **Sharpness at `ℓ = 2` (Archimedean Obstruction to Odd-Prime Vanishing)**
(`\label{prop:tcb_cubic_pair_and_dyadic_sharpness}`): over `ℚ`, there exists a `2`-torsion
global Brauer class `x ∈ Br ℚ` (`2 • x = 0`) and an infinite place `w : InfinitePlace ℚ` such that
`infiniteInvAt ℚ w x ≠ 0`. -/
theorem exists_rat_two_torsion_infiniteInvAt_ne_zero :
    ∃ (x : Br ℚ) (w : InfinitePlace ℚ), 2 • x = 0 ∧ infiniteInvAt ℚ w x ≠ 0 := by
  classical
  have instNeZero2 : NeZero (2 : ℕ) := ⟨by decide⟩
  let p₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let w₀ : InfinitePlace ℚ := default
  have hw_uniq : ∀ w : InfinitePlace ℚ, w = w₀ := fun w ↦ Subsingleton.elim w w₀
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hhalf_ne : half ≠ 0 := fun h0 ↦ by
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    rw [zsmul_one] at hz
    have hmul : 2 * (z : ℚ) = 1 := by linarith
    have hdvd : (2 : ℤ) ∣ 1 := ⟨z, (by exact_mod_cast hmul : 2 * z = 1).symm⟩
    omega
  have hhalf_tors2 : (2 : ℤ) • half = 0 := by
    change (2 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_zsmul]
    norm_num
  let f : HeightOneSpectrum (𝓞 ℚ) → AddCircle (1 : ℚ) := fun v ↦ if v = p₂ then half else 0
  let g : InfinitePlace ℚ → AddCircle (1 : ℚ) := fun _ ↦ half
  have hgc : ∀ w : InfinitePlace ℚ, w.IsComplex → g w = 0 := fun w hwc ↦ by
    exfalso
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank ℚ
    rw [Module.finrank_self] at h1
    have hnc_pos : 0 < NumberField.InfinitePlace.nrComplexPlaces ℚ :=
      Fintype.card_pos_iff.mpr ⟨⟨w, hwc⟩⟩
    omega
  have hsum : ∑ v ∈ ({p₂} : Finset (HeightOneSpectrum (𝓞 ℚ))), f v + ∑ w, g w = 0 := by
    have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {w₀} := by
      ext w
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ hw_uniq w, fun _ ↦ Finset.mem_univ w⟩
    rw [Finset.sum_singleton, huniv, Finset.sum_singleton]
    simp only [f, g, ↓reduceIte, half, ← AddCircle.coe_add]
    norm_num
  have hf_supp : ∀ v ∉ ({p₂} : Finset (HeightOneSpectrum (𝓞 ℚ))), f v = 0 := fun v hv ↦ by
    simp [f, Finset.notMem_singleton.mp hv]
  obtain ⟨x, hfin_x, hinf_x⟩ := exists_br_of_sum_eq_zero ℚ {p₂} f hf_supp g
    (fun _ _ ↦ hhalf_tors2) hgc hsum
  refine ⟨x, w₀, ?_, ?_⟩
  · apply brLocalization_injective ℚ
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff,
        map_nsmul, hfin_x v]
      by_cases hv : v = p₂
      · simp only [f, hv, ↓reduceIte]
        simpa [two_zsmul, two_nsmul] using hhalf_tors2
      · simp [f, hv]
    · rw [Prod.snd_zero, Pi.zero_apply, brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff,
        map_nsmul, hinf_x w]
      simpa [two_zsmul, two_nsmul] using hhalf_tors2
  · rw [hinf_x w₀]
    exact hhalf_ne

end ResidueVanishingAndIntegralChernTransfer

end PaperLib.Iwasawa.TateChernBijection
end
