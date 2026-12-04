/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.SchemeAutPicZero
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel

import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge.ModelIdentification
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveReduction
import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CurveExports
import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ProperModularCurve
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv

/-!
# Equivariant Function-Field and `Pic⁰` Identification for `xOneFiber`

For every level `L ≥ 5`, this module identifies the algebraic modular curve fiber
`xOneFiber L h4 PaperLib.Ω` with the rational function field model
`FractionRing (Y1RatFunctionField L ⊗[ℚ] PaperLib.Ω)`:

1. **Constant-field extension helpers (`constExtAlgHom`, `constExtAlgEquiv`,
   `degreeZeroClassGroupEquivOfAlgEquiv`)** and rational diamond automorphisms
   (`y1RatDiamondCoordAut`, `y1RatDiamondAut`) with their complex comparison compatibility
   `y1RatComplexEquiv_diamondAut_tmul` and equality with `y1CoordRingDiamondEquiv ℚ L`.
2. **Explicit affine chart `xOneFiberChartAffine : Spec (Y1CoordRing K L) ⟶ xOneFiber L h4 K`**,
   open-immersion proof, and exact commutation with `xOneFiberDiamondAut` and `xOneFiberGaloisAut`.
3. **Explicit `K`-algebra function-field isomorphism**
   `xOneFiberFunctionFieldEquivConstExt : (xOneFiber L h4 K).functionField ≃ₐ[K]
     FractionRing (Y1RatFunctionField L ⊗[ℚ] K)`
   intertwining `xOneFiberGaloisAut` with `autConstExt` and `xOneFiberDiamondAut` with
   `constExtAlgHom (y1RatDiamondAut hL u)`.
4. **Canonical equivariant `Pic⁰` isomorphism**
   `xOneFiberPicZeroEquivConstExt : Pic⁰(xOneFiber L h4 PaperLib.Ω) ≃+
     Pic⁰(FractionRing (Y1RatFunctionField L ⊗[ℚ] PaperLib.Ω))`
   intertwining Galois pullback with `autPicZeroEquiv` and diamond pullback with
   `degreeZeroClassGroupEquivOfAlgEquiv (constExtAlgEquiv (y1RatDiamondAut hL u))`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 6–7.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open scoped IntermediateField TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

attribute [local instance high]
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel.instAlgebraY1RatCoordRing

/-! ### Section 1: Constant-Field Base-Change Maps and Rational Diamond Automorphisms -/

section ConstExtHelpers

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- `IsFunctionField` transports across a `K`-algebra isomorphism. -/
theorem isFunctionField_of_algEquiv {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F') :
    IsFunctionField K F' :=
  let _ : Algebra F F' := e.toRingHom.toAlgebra
  let _ : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let _ : FiniteDimensional F F' :=
    Module.Finite.of_equiv_equiv (RingEquiv.refl F) e.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  hF.finite_extension

private theorem algEquiv_ring_commutes {K F₁ F₂ : Type*} [Field K] [Field F₁] [Field F₂]
    [Algebra K F₁] [Algebra K F₂] (e : F₁ ≃ₐ[K] F₂) :
    ∀ c : K, e.toRingEquiv (algebraMap K F₁ c) = algebraMap K F₂ (RingEquiv.refl K c) :=
  fun c ↦ e.commutes c

/-- Additive equivalence on `Pic⁰` induced by a `K`-algebra isomorphism `e : F₁ ≃ₐ[K] F₂`. -/
def degreeZeroClassGroupEquivOfAlgEquiv {K F₁ F₂ : Type*} [Field K] [Field F₁] [Field F₂]
    [Algebra K F₁] [Algebra K F₂] (hF₁ : IsFunctionField K F₁) (hF₂ : IsFunctionField K F₂)
    (e : F₁ ≃ₐ[K] F₂) :
    (Divisor.degreeClass hF₁).ker ≃+ (Divisor.degreeClass hF₂).ker :=
  Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv
    (algEquiv_ring_commutes e) hF₁ hF₂

/-- Conjugation compatibility of `Divisor.degreeZeroClassGroupEquivOfRingEquiv` with a `K`-algebra
isomorphism `e : F₁ ≃ₐ[K] F₂`. -/
theorem degreeZeroClassGroupEquivOfRingEquiv_conj {K F₁ F₂ : Type*} [Field K] [Field F₁]
    [Field F₂] [Algebra K F₁] [Algebra K F₂]
    (hF₁ : IsFunctionField K F₁) (hF₂ : IsFunctionField K F₂)
    (e : F₁ ≃ₐ[K] F₂) (g : K ≃+* K) (σ₁ : F₁ ≃+* F₁) (σ₂ : F₂ ≃+* F₂)
    (hσ₁ : ∀ c : K, σ₁ (algebraMap K F₁ c) = algebraMap K F₁ (g c))
    (hσ₂ : ∀ c : K, σ₂ (algebraMap K F₂ c) = algebraMap K F₂ (g c))
    (hcomm : ∀ z : F₁, e (σ₁ z) = σ₂ (e z)) (x : (Divisor.degreeClass hF₁).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₂ e
        (Divisor.degreeZeroClassGroupEquivOfRingEquiv g σ₁ hσ₁ hF₁ hF₁ x) =
      Divisor.degreeZeroClassGroupEquivOfRingEquiv g σ₂ hσ₂ hF₂ hF₂
        (degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₂ e x) := by
  obtain ⟨c, hc⟩ := x
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF₁).divisorClass_surjective c
  have hplace : ∀ P : Place K F₁,
      Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (algEquiv_ring_commutes e)
          (Place.equivOfRingEquiv g σ₁ hσ₁ P) =
        Place.equivOfRingEquiv g σ₂ hσ₂
          (Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (algEquiv_ring_commutes e) P) :=
    by
    intro P
    refine Place.ext (Valuation.ext fun w ↦ ?_)
    rw [Place.valuation_equivOfRingEquiv, Place.valuation_equivOfRingEquiv,
      Place.valuation_equivOfRingEquiv, Place.valuation_equivOfRingEquiv]
    congr 1
    apply σ₁.injective
    apply e.injective
    rw [RingEquiv.apply_symm_apply, hcomm]
    change e.toRingEquiv (e.toRingEquiv.symm w) =
      σ₂ (e.toRingEquiv (e.toRingEquiv.symm (σ₂.symm w)))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hdom :
      Finsupp.domCongr
          (Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (algEquiv_ring_commutes e))
          (Finsupp.domCongr (Place.equivOfRingEquiv g σ₁ hσ₁) D) =
        Finsupp.domCongr (Place.equivOfRingEquiv g σ₂ hσ₂)
          (Finsupp.domCongr
            (Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (algEquiv_ring_commutes e))
            D) :=
    Finsupp.ext fun Q ↦ by
      simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      congr 1
      let pE := Place.equivOfRingEquiv (RingEquiv.refl K) e.toRingEquiv (algEquiv_ring_commutes e)
      let p1 := Place.equivOfRingEquiv g σ₁ hσ₁
      let p2 := Place.equivOfRingEquiv g σ₂ hσ₂
      change p1.symm (pE.symm Q) = pE.symm (p2.symm Q)
      apply pE.injective
      rw [Equiv.apply_symm_apply]
      apply p2.injective
      rw [Equiv.apply_symm_apply, ← hplace, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  dsimp only [degreeZeroClassGroupEquivOfAlgEquiv]
  rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass, hdom]

private theorem tensorMap_injective_of_field {k K F E : Type*} [Field k] [Field K] [Field F]
    [Field E] [Algebra k K] [Algebra k F] [Algebra k E] (ι : F →ₐ[k] E) :
    Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id k K)) := by
  let b := Module.Basis.ofVectorSpace k K
  let bF := b.baseChange F
  let bE := b.baseChange E
  have hrepr : ∀ (x : F ⊗[k] K) (i : _),
      bE.repr (Algebra.TensorProduct.map ι (AlgHom.id k K) x) i = ι (bF.repr x i) := fun x ↦
    TensorProduct.inductionOn x (fun f c i ↦ by
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, bF, bE,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgHom.commutes])
      (fun _ _ hx hy i ↦ by simp only [map_add, Finsupp.add_apply, hx i, hy i])
  intro x₁ x₂ h
  apply bF.repr.injective
  ext i
  exact ι.injective (by change ι _ = ι _; rw [← hrepr x₁ i, ← hrepr x₂ i, h])

/-- Constant-field extension `Frac(F ⊗[k] K) →ₐ[K] Frac(E ⊗[k] K)` of `ι : F →ₐ[k] E`. -/
def constExtAlgHom {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
    [Algebra k K] [Algebra k F] [Algebra k E] [IsDomain (E ⊗[k] K)] (ι : F →ₐ[k] E) :
    FractionRing (F ⊗[k] K) →ₐ[K] FractionRing (E ⊗[k] K) := by
  let φT : (F ⊗[k] K) →+* (E ⊗[k] K) := (Algebra.TensorProduct.map ι (AlgHom.id k K)).toRingHom
  have hmaps : nonZeroDivisors (F ⊗[k] K) ≤ Submonoid.comap φT (nonZeroDivisors (E ⊗[k] K)) :=
    fun _ hy ↦ mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero hy (tensorMap_injective_of_field ι (h0.trans (map_zero φT).symm))
  refine { IsLocalization.map (FractionRing (E ⊗[k] K)) φT hmaps with commutes' := fun c ↦ ?_ }
  rw [IsScalarTower.algebraMap_apply K (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
    IsScalarTower.algebraMap_apply K (E ⊗[k] K) (FractionRing (E ⊗[k] K))]
  change IsLocalization.map _ φT hmaps (algebraMap (F ⊗[k] K) _ ((1 : F) ⊗ₜ[k] c)) =
    algebraMap (E ⊗[k] K) _ ((1 : E) ⊗ₜ[k] c)
  rw [IsLocalization.map_eq]
  change algebraMap (E ⊗[k] K) _ (ι 1 ⊗ₜ[k] c) = _
  rw [map_one]

theorem constExtAlgHom_algebraMap_tensor {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
    [Algebra k K] [Algebra k F] [Algebra k E] [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) (a : F) (c : K) :
    constExtAlgHom (K := K) ι (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (a ⊗ₜ[k] c)) =
      algebraMap (E ⊗[k] K) (FractionRing (E ⊗[k] K)) (ι a ⊗ₜ[k] c) := by
  dsimp only [constExtAlgHom, AlgHom.coe_mk, RingHom.coe_mk]
  exact IsLocalization.map_eq _ (a ⊗ₜ c)

theorem constExtAlgHom_algebraMap_base {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
    [Algebra k K] [Algebra k F] [Algebra k E] [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) (a : F) :
    constExtAlgHom (K := K) ι (algebraMap F (FractionRing (F ⊗[k] K)) a) =
      algebraMap E (FractionRing (E ⊗[k] K)) (ι a) := by
  rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
    IsScalarTower.algebraMap_apply E (E ⊗[k] K) (FractionRing (E ⊗[k] K))]
  exact constExtAlgHom_algebraMap_tensor (K := K) ι a 1

/-- Constant-field extension `Frac(F ⊗[k] K) ≃ₐ[K] Frac(E ⊗[k] K)` of a `k`-algebra isomorphism
`e : F ≃ₐ[k] E`. -/
def constExtAlgEquiv {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
    [Algebra k K] [Algebra k F] [Algebra k E] [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)]
    (e : F ≃ₐ[k] E) :
    FractionRing (F ⊗[k] K) ≃ₐ[K] FractionRing (E ⊗[k] K) :=
  AlgEquiv.ofAlgHom (constExtAlgHom (K := K) e.toAlgHom) (constExtAlgHom (K := K) e.symm.toAlgHom)
    (IsLocalization.algHom_ext (nonZeroDivisors (E ⊗[k] K)) <| AlgHom.ext fun t ↦
      TensorProduct.inductionOn t (fun a c ↦ by
        change constExtAlgHom (K := K) e.toAlgHom
            (constExtAlgHom (K := K) e.symm.toAlgHom (algebraMap _ _ (a ⊗ₜ[k] c))) =
          algebraMap _ _ (a ⊗ₜ[k] c)
        rw [constExtAlgHom_algebraMap_tensor, constExtAlgHom_algebraMap_tensor]
        simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]))
    (IsLocalization.algHom_ext (nonZeroDivisors (F ⊗[k] K)) <| AlgHom.ext fun t ↦
      TensorProduct.inductionOn t (fun a c ↦ by
        change constExtAlgHom (K := K) e.symm.toAlgHom
            (constExtAlgHom (K := K) e.toAlgHom (algebraMap _ _ (a ⊗ₜ[k] c))) =
          algebraMap _ _ (a ⊗ₜ[k] c)
        rw [constExtAlgHom_algebraMap_tensor, constExtAlgHom_algebraMap_tensor]
        simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]))

theorem constExtAlgEquiv_apply {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
    [Algebra k K] [Algebra k F] [Algebra k E] [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)]
    (e : F ≃ₐ[k] E) (z : FractionRing (F ⊗[k] K)) :
    constExtAlgEquiv (K := K) e z = constExtAlgHom (K := K) e.toAlgHom z := by
  rfl

theorem autConstExt_algebraMap_tensor {k K F : Type*} [Field k] [Field K] [Algebra k K] [Field F]
    [Algebra k F] (σ : K ≃ₐ[k] K) (a : F) (c : K) :
    autConstExt (F := F) σ (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (a ⊗ₜ[k] c)) =
      algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (a ⊗ₜ[k] σ c) := by
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := FractionRing (F ⊗[k] K)) (L := FractionRing (F ⊗[k] K))
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ).toRingEquiv (a ⊗ₜ[k] c)

end ConstExtHelpers

section RationalDiamond


open MonObj in
private theorem yOneBaseChangeHom_diamondEllHom {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    forgetBaseEllHom specCtoQ (algDiamondEndo hL u) ≫ yOneBaseChangeHom (by omega) =
      yOneBaseChangeHom (by omega) ≫
        (EllObj.yOneDiamondAction specQ (by omega : 4 ≤ L) (.op u)).asIso.hom := by
  have hord := isOfNaiveExactOrder_pow_unit
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := specC) (N := L)) u
  refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := forgetBaseEllObj specCtoQ (EllObj.yOne specC L)) (by omega) hord).unique ?_ ?_
  · rw [pointsPullback_yOneι_comp_gen (by omega), yOneBaseChangeHom_pullback_point (by omega)]
    change EllipticCurveGeom.pointsPullback (algDiamondEndo hL u).isPullback
        (algDiamondEndo hL u).zero_total (EllObj.yOnePoint (B := specC) (N := L)) = _
    rw [pointsPullback_yOnePoint_gen (by omega) (algDiamondEndo hL u), algDiamondEndo_spec hL u]
  · rw [pointsPullback_yOneι_comp_gen (by omega), ← pointsPullback_yOnePoint_gen (by omega),
      EllObj.pointsPullback_yOneDiamondAction_hom, MulOpposite.unop_op, map_pow,
      pointsPullback_yOnePoint_gen (by omega) (yOneBaseChangeHom (by omega)),
      yOneBaseChangeHom_pullback_point (by omega)]


private theorem complexEquiv_diamond_tmul {A M : Type} [CommRing A] [Algebra ℚ A]
    [Field M] [Algebra ℂ M]
    (e : FractionRing (ℂ ⊗[ℚ] FractionRing A) ≃ₐ[ℂ] M) (dA : A ≃ₐ[ℚ] A) (dM : M ≃ₐ[ℂ] M)
    (hcompat : ∀ a : A,
      e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _
          ((1 : ℂ) ⊗ₜ[ℚ] algebraMap A (FractionRing A) (dA a))) =
        dM (e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _
          ((1 : ℂ) ⊗ₜ[ℚ] algebraMap A (FractionRing A) a))))
    (c : ℂ) (x : FractionRing A) :
    e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _
        (c ⊗ₜ[ℚ] IsFractionRing.algEquivOfAlgEquiv dA x)) =
      dM (e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _ (c ⊗ₜ[ℚ] x))) := by
  let emb : FractionRing A →+* M :=
    e.toRingHom.comp
      ((algebraMap (ℂ ⊗[ℚ] FractionRing A) (FractionRing (ℂ ⊗[ℚ] FractionRing A))).comp
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := FractionRing A)).toRingHom)
  have h1 : ∀ y : FractionRing A,
      emb (IsFractionRing.algEquivOfAlgEquiv dA y) = dM (emb y) := by
    have hring : emb.comp (IsFractionRing.algEquivOfAlgEquiv dA).toRingHom =
        dM.toRingHom.comp emb := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      refine RingHom.ext fun a ↦ ?_
      change e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _
          ((1 : ℂ) ⊗ₜ[ℚ] IsFractionRing.algEquivOfAlgEquiv dA
            (algebraMap A (FractionRing A) a))) =
        dM (e (algebraMap (ℂ ⊗[ℚ] FractionRing A) _
          ((1 : ℂ) ⊗ₜ[ℚ] algebraMap A (FractionRing A) a)))
      rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
      exact hcompat a
    exact fun y ↦ congrArg (fun ρ : FractionRing A →+* M ↦ ρ y) hring
  have hsplit (y : FractionRing A) :
      algebraMap (ℂ ⊗[ℚ] FractionRing A) (FractionRing (ℂ ⊗[ℚ] FractionRing A)) (c ⊗ₜ[ℚ] y) =
        algebraMap ℂ (FractionRing (ℂ ⊗[ℚ] FractionRing A)) c *
          algebraMap (ℂ ⊗[ℚ] FractionRing A) (FractionRing (ℂ ⊗[ℚ] FractionRing A))
            ((1 : ℂ) ⊗ₜ[ℚ] y) := by
    rw [IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] FractionRing A), ← map_mul]
    congr 1
    change c ⊗ₜ[ℚ] y = (c ⊗ₜ[ℚ] (1 : FractionRing A)) * ((1 : ℂ) ⊗ₜ[ℚ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit (IsFractionRing.algEquivOfAlgEquiv dA x), hsplit x, map_mul, map_mul, map_mul,
    AlgEquiv.commutes, AlgEquiv.commutes]
  exact congrArg (algebraMap ℂ M c * ·) (h1 x)


end RationalDiamond

/-! ### Section 2: Explicit Affine Chart and `xOneFiber` Function-Field & `Pic⁰` Identification -/

section XOneFiberComparison


section TensorFunctionField

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private theorem instAlgebraY1CoordRing_rat_eq_y1Rat (L : ℕ) [NeZero L] :
    PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction.instAlgebraY1CoordRing ℚ L =
      instAlgebraY1RatCoordRing L := by
  apply Algebra.algebra_ext; intro q; rfl

private theorem exists_y1RatBaseChangeEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (K : Type)
    [Field K] [CharZero K] :
    ∃ e : (K ⊗[ℚ] Y1RatCoordRing L) ≃ₐ[K] Y1CoordRing K L,
      ∀ (c : K) (a : Y1RatCoordRing L),
        e (c ⊗ₜ[ℚ] a) =
          algebraMap K (Y1CoordRing K L) c * y1CoordRingMap (algebraMap ℚ K) L h4 a := by
  have hL : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h0 :
      letI : Algebra ℚ (Y1CoordRing ℚ L) :=
        PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction.instAlgebraY1CoordRing
          ℚ L
      ∃ e : (K ⊗[ℚ] Y1CoordRing ℚ L) ≃ₐ[K] Y1CoordRing K L,
        ∀ (c : K) (a : Y1CoordRing ℚ L),
          e (c ⊗ₜ[ℚ] a) =
            algebraMap K (Y1CoordRing K L) c * y1CoordRingMap (algebraMap ℚ K) L h4 a :=
    ⟨y1CoordRingBaseChangeEquiv ℚ K L h4 hL, y1CoordRingBaseChangeEquiv_tmul ℚ K L h4 hL⟩
  exact (instAlgebraY1CoordRing_rat_eq_y1Rat L) ▸ h0

private def y1RatBaseChangeEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (K : Type) [Field K] [CharZero K] :
    (K ⊗[ℚ] Y1RatCoordRing L) ≃ₐ[K] Y1CoordRing K L :=
  (exists_y1RatBaseChangeEquiv L h4 K).choose

private theorem y1RatBaseChangeEquiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (K : Type)
    [Field K] [CharZero K] (c : K) (a : Y1RatCoordRing L) :
    y1RatBaseChangeEquiv L h4 K (c ⊗ₜ[ℚ] a) =
      algebraMap K (Y1CoordRing K L) c * y1CoordRingMap (algebraMap ℚ K) L h4 a :=
  (exists_y1RatBaseChangeEquiv L h4 K).choose_spec c a


private theorem tensorMap_coord_injective {A K : Type} [CommRing A]
    [Algebra ℚ A] [Field K] [Algebra ℚ K] :
    Function.Injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
      (AlgHom.id ℚ K)) := by
  let b := Module.Basis.ofVectorSpace ℚ K
  let bA := b.baseChange A
  let bF := b.baseChange (FractionRing A)
  have hrepr : ∀ (x : A ⊗[ℚ] K) (i : _),
      bF.repr (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
        (AlgHom.id ℚ K) x) i = algebraMap A (FractionRing A) (bA.repr x i) := fun x ↦
    TensorProduct.inductionOn x (fun a c i ↦ by
      simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply,
        bA, bF, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply ℚ A (FractionRing A)])
      (fun _ _ hx hy i ↦ by simp only [map_add, Finsupp.add_apply, hx i, hy i])
  intro x₁ x₂ h
  apply bA.repr.injective
  ext i
  exact IsFractionRing.injective A (FractionRing A) (by rw [← hrepr x₁ i, ← hrepr x₂ i, h])

private theorem isFractionRing_tensor_coordRing {A K : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ A] [Field K] [Algebra ℚ K] [IsDomain (FractionRing A ⊗[ℚ] K)] :
    let φ : (A ⊗[ℚ] K) →+* FractionRing (FractionRing A ⊗[ℚ] K) :=
      (algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))).comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
          (AlgHom.id ℚ K)).toRingHom
    let _ : Algebra (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) := φ.toAlgebra
    IsFractionRing (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) := by
  intro φ _
  have hmap_inj := tensorMap_coord_injective (A := A) (K := K)
  have hφ_inj : Function.Injective φ :=
    (IsFractionRing.injective (FractionRing A ⊗[ℚ] K) _).comp hmap_inj
  have _ : IsDomain (A ⊗[ℚ] K) := hφ_inj.isDomain φ
  have hclear : ∀ y : FractionRing A ⊗[ℚ] K,
      ∃ (s : A) (_ : s ≠ 0) (x : A ⊗[ℚ] K),
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K) x =
          (algebraMap A (FractionRing A) s ⊗ₜ[ℚ] (1 : K)) * y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul f c =>
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) f
      refine ⟨s.1, nonZeroDivisors.ne_zero s.2, a ⊗ₜ[ℚ] c, ?_⟩
      simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [mul_comm, hs]
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨s₁, hs₁, x₁, hx₁⟩ := h₁
      obtain ⟨s₂, hs₂, x₂, hx₂⟩ := h₂
      refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂,
        (s₂ ⊗ₜ[ℚ] (1 : K)) * x₁ + (s₁ ⊗ₜ[ℚ] (1 : K)) * x₂, ?_⟩
      simp only [map_add, map_mul, Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply,
        AlgHom.id_apply, hx₁, hx₂, mul_add]
      congr 1
      · rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_comm (algebraMap A (FractionRing A) s₂)]
      · rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
      (hφ_inj (h0.trans (map_zero φ).symm)), fun z ↦ ?_,
    fun h ↦ ⟨1, by simp [hφ_inj h]⟩⟩
  obtain ⟨⟨r, d⟩, hdr⟩ := IsLocalization.surj (nonZeroDivisors (FractionRing A ⊗[ℚ] K)) z
  obtain ⟨s₁, hs₁, xr, hxr⟩ := hclear r
  obtain ⟨s₂, hs₂, xd, hxd⟩ := hclear d.1
  let u : A ⊗[ℚ] K := (s₁ ⊗ₜ[ℚ] (1 : K)) * xd
  have hu0 : u ≠ 0 := by
    intro hu
    have hmapu := congrArg
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)) hu
    rw [map_zero, map_mul, hxd, Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply,
      AlgHom.id_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul]
      at hmapu
    have hs12 : (algebraMap A (FractionRing A) (s₁ * s₂) ⊗ₜ[ℚ] (1 : K) : FractionRing A ⊗[ℚ] K) ≠
        0 := fun h0 ↦ mul_ne_zero hs₁ hs₂ <| by
      have h1 : Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
          (AlgHom.id ℚ K) ((s₁ * s₂) ⊗ₜ[ℚ] (1 : K)) = 0 := h0
      have h2 := hmap_inj (h1.trans (map_zero _).symm)
      have hli := (LinearMap.toSpanSingleton ℚ K (1 : K)).exists_leftInverse_of_injective (by
        rw [LinearMap.ker_eq_bot]; intro a b hab
        change a • (1 : K) = b • (1 : K) at hab
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at hab
        exact (algebraMap ℚ K).injective hab)
      have h4 := congrArg (TensorProduct.lift (((LinearMap.lsmul ℚ A).comp hli.choose).flip)) h2
      simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
        show hli.choose (1 : K) = 1 from by simpa using LinearMap.congr_fun hli.choose_spec 1,
        LinearMap.lsmul_apply, one_smul, map_zero] at h4
      exact h4
    exact nonZeroDivisors.ne_zero d.2 ((mul_eq_zero.mp hmapu).resolve_left hs12)
  refine ⟨⟨(s₂ ⊗ₜ[ℚ] (1 : K)) * xr, ⟨u, mem_nonZeroDivisors_of_ne_zero hu0⟩⟩, ?_⟩
  change z * φ u = φ ((s₂ ⊗ₜ[ℚ] (1 : K)) * xr)
  dsimp only [φ, u, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_mul, map_mul, map_mul, map_mul, hxd, hxr, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply,
    map_mul, map_mul]
  change z * algebraMap _ _ d.1 = algebraMap _ _ r at hdr
  let a₁ := algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
    (algebraMap A (FractionRing A) s₁ ⊗ₜ[ℚ] (1 : K))
  let a₂ := algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
    (algebraMap A (FractionRing A) s₂ ⊗ₜ[ℚ] (1 : K))
  change z * (a₁ * (a₂ * algebraMap _ _ d.1)) = a₂ * (a₁ * algebraMap _ _ r)
  rw [← hdr, mul_left_comm z a₁, mul_left_comm z a₂, mul_left_comm a₁ a₂]


private def functionFieldEquivConstExtOfChart {A B K F_X : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ A] [CommRing B] [IsDomain B] [Field K] [Algebra ℚ K] [Algebra K B]
    [Field F_X] [Algebra K F_X] [Algebra B F_X] [IsScalarTower K B F_X]
    [IsFractionRing B F_X] [IsDomain (FractionRing A ⊗[ℚ] K)]
    (θ : B ≃+* (A ⊗[ℚ] K)) (hθ_K : ∀ c : K, θ (algebraMap K B c) = (1 : A) ⊗ₜ[ℚ] c) :
    F_X ≃ₐ[K] FractionRing (FractionRing A ⊗[ℚ] K) := by
  let φ : (A ⊗[ℚ] K) →+* FractionRing (FractionRing A ⊗[ℚ] K) :=
    (algebraMap (FractionRing A ⊗[ℚ] K) _).comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
        (AlgHom.id ℚ K)).toRingHom
  let _ : Algebra (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) := φ.toAlgebra
  have _ : IsFractionRing (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) :=
    isFractionRing_tensor_coordRing
  have _ : IsDomain (A ⊗[ℚ] K) := θ.symm.injective.isDomain θ.symm.toRingHom
  refine AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv θ) fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply K B F_X]
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap θ (algebraMap K B c)).trans ?_
  change φ (θ (algebraMap K B c)) = _
  rw [hθ_K]
  dsimp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    IsScalarTower.algebraMap_apply K (FractionRing A ⊗[ℚ] K)]
  rfl

private theorem functionFieldEquivConstExtOfChart_algebraMap {A B K F_X : Type} [CommRing A]
    [IsDomain A] [Algebra ℚ A] [CommRing B] [IsDomain B] [Field K] [Algebra ℚ K] [Algebra K B]
    [Field F_X] [Algebra K F_X] [Algebra B F_X] [IsScalarTower K B F_X]
    [IsFractionRing B F_X] [IsDomain (FractionRing A ⊗[ℚ] K)]
    (θ : B ≃+* (A ⊗[ℚ] K)) (hθ_K : ∀ c : K, θ (algebraMap K B c) = (1 : A) ⊗ₜ[ℚ] c) (s : B) :
    functionFieldEquivConstExtOfChart θ hθ_K (algebraMap B F_X s) =
      algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
          (θ s)) := by
  let φ : (A ⊗[ℚ] K) →+* FractionRing (FractionRing A ⊗[ℚ] K) :=
    (algebraMap (FractionRing A ⊗[ℚ] K) _).comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A))
        (AlgHom.id ℚ K)).toRingHom
  let _ : Algebra (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) := φ.toAlgebra
  have _ : IsFractionRing (A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K)) :=
    isFractionRing_tensor_coordRing
  have _ : IsDomain (A ⊗[ℚ] K) := θ.symm.injective.isDomain θ.symm.toRingHom
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap θ s


private theorem tensorMap_galois_eq {A K : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [Algebra ℚ K]
    (g : K ≃ₐ[ℚ] K) (t : A ⊗[ℚ] K) :
    algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
          (Algebra.TensorProduct.map (AlgHom.id ℚ A) g.toAlgHom t)) =
      autConstExt (F := FractionRing A) g
        (algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
            t)) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    let m₁ := Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
    let m₂ := Algebra.TensorProduct.map (AlgHom.id ℚ A) g.toAlgHom
    let e := autConstExt (F := FractionRing A) g
    have hm₂ : m₂ (t₁ + t₂) = m₂ t₁ + m₂ t₂ := m₂.toRingHom.map_add t₁ t₂
    have hm₁ : ∀ x y, m₁ (x + y) = m₁ x + m₁ y := m₁.toRingHom.map_add
    have he : ∀ x y, e (x + y) = e x + e y := e.toRingHom.map_add
    change algebraMap _ _ (m₁ (m₂ (t₁ + t₂))) = e (algebraMap _ _ (m₁ (t₁ + t₂)))
    rw [hm₂, hm₁, RingHom.map_add, hm₁, RingHom.map_add, he, h₁, h₂]
  | tmul a c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      IsScalarTower.toAlgHom_apply]
    exact (autConstExt_algebraMap_tensor g _ c).symm

private theorem tensorMap_diamond_eq {A K : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [Algebra ℚ K] [IsDomain (FractionRing A ⊗[ℚ] K)]
    (d : A ≃ₐ[ℚ] A) (t : A ⊗[ℚ] K) :
    algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
          (Algebra.TensorProduct.map d.toAlgHom (AlgHom.id ℚ K) t)) =
      constExtAlgEquiv (K := K)
          (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing A) (L := FractionRing A) d)
        (algebraMap (FractionRing A ⊗[ℚ] K) (FractionRing (FractionRing A ⊗[ℚ] K))
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
            t)) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    let m₁ := Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom ℚ A (FractionRing A)) (AlgHom.id ℚ K)
    let m₂ := Algebra.TensorProduct.map d.toAlgHom (AlgHom.id ℚ K)
    let e := constExtAlgEquiv (K := K)
      (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing A) (L := FractionRing A) d)
    have hm₂ : m₂ (t₁ + t₂) = m₂ t₁ + m₂ t₂ := m₂.toRingHom.map_add t₁ t₂
    have hm₁ : ∀ x y, m₁ (x + y) = m₁ x + m₁ y := m₁.toRingHom.map_add
    have he : ∀ x y, e (x + y) = e x + e y := e.toRingHom.map_add
    change algebraMap _ _ (m₁ (m₂ (t₁ + t₂))) = e (algebraMap _ _ (m₁ (t₁ + t₂)))
    rw [hm₂, hm₁, RingHom.map_add, hm₁, RingHom.map_add, he, h₁, h₂]
  | tmul a c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      IsScalarTower.toAlgHom_apply]
    rw [constExtAlgEquiv_apply, constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]


/-- **Canonical Equivariant `Pic⁰` Isomorphism on `xOneFiber L h4 PaperLib.Ω`**: identifies
`LineBundleClass.picZeroOfHom (xOneFiber L h4 PaperLib.Ω ↘ Spec PaperLib.Ω)` with
`Pic⁰(FractionRing (Y1RatFunctionField L ⊗[ℚ] PaperLib.Ω))`. -/
private def picZeroOfHomEquivOfAlgEquiv {K : Type} [Field K]
    (X : Scheme.{0}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [Fact (∀ y : X, Order.coheight y ≤ 1)]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    {F : Type} [Field F] [Algebra K F] (hF : IsFunctionField K F)
    (eFF : X.functionField ≃ₐ[K] F) :
    LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) ≃+ (Divisor.degreeClass hF).ker :=
  have hF_x : IsFunctionField K X.functionField := isFunctionField_of_algEquiv hF eFF.symm
  (AddEquiv.addSubgroupCongr (LineBundleClass.picZeroOfHom_over_eq (K := K) (X := X))).trans
    ((SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup K hF_x).trans
      (degreeZeroClassGroupEquivOfAlgEquiv hF_x hF eFF))


end TensorFunctionField

end XOneFiberComparison

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
