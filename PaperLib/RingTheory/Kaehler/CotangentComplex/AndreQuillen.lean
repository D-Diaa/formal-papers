module

public import PaperLib.RingTheory.Kaehler.CotangentComplex.SliceCotangent
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic

import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.Linear

/-!
# André–Quillen Homology and Cohomology, Coefficient Sequences, and Polynomial Vanishing

André–Quillen homology `D_n(B/R, M) = H_n(L_{B/R} ⊗_B M)` and cohomology
`D^n(B/R, M) = H^n(Hom_B(L_{B/R}, M))` on top of `PaperLib.Algebra.cotangentComplex`, including
varying-base maps along commutative squares of ring homomorphisms, `B`-linear coefficient functors
and long exact sequences, Kronecker evaluation and universal coefficient sequences, right-end chain
homotopy contraction `L_{R[X_ι]/R} ≃ Ω[R[X_ι]⁄R][0]`, and vanishing on polynomial retracts.

## Main declarations

- `PaperLib.ModuleCat.tensorHomologySemilinearOfBaseChange`,
  `PaperLib.ModuleCat.homCohomologyMapOfBaseChange`: base-change homology and cohomology maps.
- `PaperLib.Algebra.andreQuillenHomology`, `PaperLib.Algebra.andreQuillenCohomology`,
  `PaperLib.Algebra.andreQuillenHomologyMapOfSquare`,
  `PaperLib.Algebra.andreQuillenCohomologyMapOfSquare`,
  `PaperLib.Algebra.andreQuillenHomologyFunctor`,
  `PaperLib.Algebra.andreQuillenCohomologyFunctor`: `D_n(B/R, M)`, `D^n(B/R, M)`, varying-base
  maps, and `B`-linear coefficient functors.
- `PaperLib.Algebra.shortExact_cotangentComplex_linearYonedaObjFunctor`,
  `PaperLib.Algebra.shortExact_cotangentComplex_tensorRightFunctor`,
  `PaperLib.Algebra.andreQuillenCohomologyδ`, `PaperLib.Algebra.andreQuillenHomologyδ`:
  coefficient short exactness and connecting homomorphisms.
- `PaperLib.Algebra.andreQuillenKronecker`, `PaperLib.Algebra.andreQuillenKroneckerZeroEquiv`,
  `PaperLib.Algebra.andreQuillenKroneckerInjectiveEquiv`,
  `PaperLib.Algebra.andreQuillenExtToCohomology`,
  `PaperLib.Algebra.andreQuillenExtToCohomologyOne`: Kronecker evaluation and universal
  coefficients.
- `PaperLib.Algebra.cotangentComplexMvPolynomialHomotopyEquiv`,
  `PaperLib.Algebra.cotangentHomologyZeroMvPolynomialLinearEquiv`,
  `PaperLib.Algebra.cotangentComplexRetractOfAlgRetract`,
  `PaperLib.Algebra.isZero_andreQuillenHomology_succ_of_algRetract`,
  `PaperLib.Algebra.isZero_andreQuillenCohomology_succ_of_algRetract`: polynomial and retract
  vanishing.

## References

- Michel André, *Homologie des algèbres commutatives*, Grundlehren der mathematischen
  Wissenschaften 206, Springer, 1974.
- Luc Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Mathematics 239,
  Springer, 1971.
- Daniel G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics 43, Springer, 1967.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite
  MonoidalCategory AlgebraicTopology
open scoped Simplicial TensorProduct ChangeOfRings

namespace PaperLib.ModuleCat
section Helpers
universe w
variable {B B' : Type w} [CommRing B] [CommRing B']

private noncomputable def tensorMapOverBase (g : B →+* B') {X : _root_.ModuleCat.{w} B}
    {Y : _root_.ModuleCat.{w} B'} (φ : (_root_.ModuleCat.extendScalars g).obj X ⟶ Y)
    (M' : _root_.ModuleCat.{w} B') :
    X ⊗ (_root_.ModuleCat.restrictScalars g).obj M' ⟶
      (_root_.ModuleCat.restrictScalars g).obj (Y ⊗ M') :=
  let ψ : X →ₛₗ[g] Y := (_root_.ModuleCat.semilinearMapAddEquiv g X Y).symm
    ((_root_.ModuleCat.extendRestrictScalarsAdj g).homEquiv X Y φ)
  _root_.ModuleCat.MonoidalCategory.tensorLift (fun x (m' : M') ↦ TensorProduct.tmul B' (ψ x) m')
    (fun x₁ x₂ (m' : M') ↦ by
      change TensorProduct.tmul B' (ψ (x₁ + x₂)) m' =
        TensorProduct.tmul B' (ψ x₁) m' + TensorProduct.tmul B' (ψ x₂) m'
      rw [map_add, TensorProduct.add_tmul])
    (fun b x (m' : M') ↦ by
      change TensorProduct.tmul B' (ψ (b • x)) m' = g b • TensorProduct.tmul B' (ψ x) m'
      rw [ψ.map_smulₛₗ, TensorProduct.smul_tmul'])
    (fun x (m₁ : M') (m₂ : M') ↦ TensorProduct.tmul_add _ _ _)
    (fun b x (m' : M') ↦ by
      change TensorProduct.tmul B' (ψ x) (g b • m') = g b • TensorProduct.tmul B' (ψ x) m'
      rw [TensorProduct.tmul_smul])

private lemma tensorMapOverBase_tmul (g : B →+* B') {X : _root_.ModuleCat.{w} B}
    {Y : _root_.ModuleCat.{w} B'} (φ : (_root_.ModuleCat.extendScalars g).obj X ⟶ Y)
    (M' : _root_.ModuleCat.{w} B') (x : X) (m' : (_root_.ModuleCat.restrictScalars g).obj M') :
    tensorMapOverBase g φ M' (x ⊗ₜ[B] m') =
      TensorProduct.tmul B' (φ ((1 : B') ⊗ₜ[B, g] x)) (m' : M') :=
  _root_.ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ x m'

private noncomputable def tensorChainMapOverBase (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    (M' : _root_.ModuleCat.{w} B') :
    (((tensorRight ((_root_.ModuleCat.restrictScalars g).obj M')).mapHomologicalComplex _).obj K) ⟶
      (((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex _).obj
        (((tensorRight M').mapHomologicalComplex _).obj K')) where
  f n := tensorMapOverBase g (Φ.f n) M'
  comm' i j _ := by
    apply _root_.ModuleCat.MonoidalCategory.tensor_ext; intro x m'
    have ht : ∀ {X : _root_.ModuleCat.{w} B} {Y : _root_.ModuleCat.{w} B'}
        (φ : (_root_.ModuleCat.extendScalars g).obj X ⟶ Y) (z : X),
        tensorMapOverBase g φ M' (z ⊗ₜ[B] m') =
          TensorProduct.tmul B' (φ ((1 : B') ⊗ₜ[B, g] z)) (m' : M') :=
      fun φ z ↦ _root_.ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ z m'
    have hcomm := congrArg (fun ξ : (_root_.ModuleCat.extendScalars g).obj (K.X i) ⟶ K'.X j ↦
      ξ ((1 : B') ⊗ₜ[B, g] x)) (Φ.comm i j)
    have hlhs : (tensorMapOverBase g (Φ.f i) M' ≫
        (((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex _).obj
          (((tensorRight M').mapHomologicalComplex _).obj K')).d i j) (x ⊗ₜ[B] m') =
        TensorProduct.tmul B' ((K'.d i j) ((Φ.f i) ((1 : B') ⊗ₜ[B, g] x))) (m' : M') := by
      change (K'.d i j ▷ M') (tensorMapOverBase g (Φ.f i) M' (x ⊗ₜ[B] m')) = _
      rw [ht]; exact _root_.ModuleCat.MonoidalCategory.whiskerRight_apply (K'.d i j) M' _ (m' : M')
    have hrhs : ((((tensorRight
          ((_root_.ModuleCat.restrictScalars g).obj M')).mapHomologicalComplex _).obj K).d i j ≫
        tensorMapOverBase g (Φ.f j) M') (x ⊗ₜ[B] m') =
        TensorProduct.tmul B' ((Φ.f j)
          (((_root_.ModuleCat.extendScalars g).map (K.d i j))
            ((1 : B') ⊗ₜ[B, g] x))) (m' : M') := by
      change tensorMapOverBase g (Φ.f j) M' ((K.d i j ▷ _) (x ⊗ₜ[B] m')) = _
      rw [_root_.ModuleCat.MonoidalCategory.whiskerRight_apply, ht]; rfl
    exact hlhs.trans ((congrArg (fun y ↦ TensorProduct.tmul B' y (m' : M')) hcomm).trans hrhs.symm)

private noncomputable def homCochainMapOverBase (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    (M' : _root_.ModuleCat.{w} B') :
    (((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (K'.linearYonedaObj B' M')) ⟶
      K.linearYonedaObj B ((_root_.ModuleCat.restrictScalars g).obj M') where
  f n :=
    let φ' := (_root_.ModuleCat.extendRestrictScalarsAdj g).homEquiv (K.X n) (K'.X n) (Φ.f n)
    _root_.ModuleCat.ofHom
      (X := (_root_.ModuleCat.restrictScalars g).obj (_root_.ModuleCat.of B' (K'.X n ⟶ M')))
      { toFun := fun (α : K'.X n ⟶ M') ↦ φ' ≫ (_root_.ModuleCat.restrictScalars g).map α
        map_add' := fun (α₁ : K'.X n ⟶ M') (α₂ : K'.X n ⟶ M') ↦ by
          change φ' ≫ (_root_.ModuleCat.restrictScalars g).map (α₁ + α₂) =
            φ' ≫ (_root_.ModuleCat.restrictScalars g).map α₁ +
              φ' ≫ (_root_.ModuleCat.restrictScalars g).map α₂
          rw [(_root_.ModuleCat.restrictScalars g).map_add, Preadditive.comp_add]
        map_smul' := fun b (α : K'.X n ⟶ M') ↦ by
          apply _root_.ModuleCat.hom_ext; ext x
          change (g b • α) (φ' x) = g b • (α (φ' x)); rfl }
  comm' i j _ := by
    apply _root_.ModuleCat.hom_ext; ext (α : K'.X i ⟶ M')
    apply _root_.ModuleCat.hom_ext; ext (x : K.X j)
    exact congrArg α (congrArg (fun ξ : (_root_.ModuleCat.extendScalars g).obj (K.X j) ⟶ K'.X i ↦
      ξ ((1 : B') ⊗ₜ[B, g] x)) (Φ.comm j i)).symm

/-- Induced `g`-semilinear homology map on `H_n(- ⊗ M')` along `B' ⊗_B K ⟶ K'`. -/
noncomputable def tensorHomologySemilinearOfBaseChange (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    (M' : _root_.ModuleCat.{w} B') (n : ℕ) :
    (((tensorRight ((_root_.ModuleCat.restrictScalars g).obj M')).mapHomologicalComplex _).obj
      K).homology n →ₛₗ[g] (((tensorRight M').mapHomologicalComplex _).obj K').homology n :=
  let L' := ((tensorRight M').mapHomologicalComplex _).obj K'
  have : (_root_.ModuleCat.restrictScalars g).PreservesHomology := inferInstance
  (_root_.ModuleCat.semilinearMapAddEquiv g _ (L'.homology n)).symm
    (HomologicalComplex.homologyMap (tensorChainMapOverBase g Φ M') n ≫
      ((L'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom)

/-- The zero chain map induces the zero map in `tensorHomologySemilinearOfBaseChange`. -/
@[simp]
lemma tensorHomologySemilinearOfBaseChange_zero (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (M' : _root_.ModuleCat.{w} B') (n : ℕ) :
    tensorHomologySemilinearOfBaseChange g
      (0 : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K') M' n =
      0 := by
  ext z
  have hz : tensorChainMapOverBase g
      (0 : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K') M' = 0 := by
    ext i : 1
    apply _root_.ModuleCat.MonoidalCategory.tensor_ext; intro x m'
    change tensorMapOverBase g (0 : _ ⟶ K'.X i) M' (x ⊗ₜ[B] m') = 0
    rw [tensorMapOverBase_tmul]
    change (0 : K'.X i) ⊗ₜ[B'] (m' : M') = 0
    simp
  simp [tensorHomologySemilinearOfBaseChange, hz]

/-- Naturality of `tensorHomologySemilinearOfBaseChange` in the coefficient module `M'`. -/
lemma tensorHomologySemilinearOfBaseChange_naturality (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    {M' N' : _root_.ModuleCat.{w} B'} (u : M' ⟶ N') (n : ℕ)
    (z : (((tensorRight ((_root_.ModuleCat.restrictScalars g).obj M')).mapHomologicalComplex
      _).obj K).homology n) :
    tensorHomologySemilinearOfBaseChange g Φ N' n
        ((HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex
            ((curriedTensor (_root_.ModuleCat.{w} B)).flip.map
              ((_root_.ModuleCat.restrictScalars g).map u)) _).app K) n) z) =
      (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u) _).app K') n)
        (tensorHomologySemilinearOfBaseChange g Φ M' n z) := by
  let L₁ := ((tensorRight ((_root_.ModuleCat.restrictScalars g).obj M')).mapHomologicalComplex
    _).obj K
  let L₁' := ((tensorRight M').mapHomologicalComplex _).obj K'
  let L₂' := ((tensorRight N').mapHomologicalComplex _).obj K'
  have hchain :
      ((NatTrans.mapHomologicalComplex
        ((curriedTensor (_root_.ModuleCat.{w} B)).flip.map
          ((_root_.ModuleCat.restrictScalars g).map u))
        (ComplexShape.down ℕ)).app K) ≫ tensorChainMapOverBase g Φ N' =
      tensorChainMapOverBase g Φ M' ≫
        ((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((NatTrans.mapHomologicalComplex
            ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u)
            (ComplexShape.down ℕ)).app K') := by
    ext i : 1
    apply _root_.ModuleCat.MonoidalCategory.tensor_ext; intro x m'
    change tensorMapOverBase g (Φ.f i) N'
        (x ⊗ₜ[B] ((_root_.ModuleCat.restrictScalars g).map u m')) =
      (K'.X i ◁ u) (tensorMapOverBase g (Φ.f i) M' (x ⊗ₜ[B] m'))
    rw [tensorMapOverBase_tmul, tensorMapOverBase_tmul]
    exact (_root_.ModuleCat.MonoidalCategory.whiskerLeft_apply (K'.X i) u
      ((Φ.f i) ((1 : B') ⊗ₜ[B, g] x)) (m' : M')).symm
  have hmap := congrArg (fun f : L₁ ⟶
      ((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj L₂' ↦
      HomologicalComplex.homologyMap f n) hchain
  simp only [HomologicalComplex.homologyMap_comp] at hmap
  have hiso :
      HomologicalComplex.homologyMap
          (((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).map
            ((NatTrans.mapHomologicalComplex
              ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u)
              (ComplexShape.down ℕ)).app K')) n ≫
        ((L₂'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom =
      ((L₁'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom ≫
        (_root_.ModuleCat.restrictScalars g).map
          (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
              ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u)
              (ComplexShape.down ℕ)).app K') n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (_root_.ModuleCat.{w} B')
        (ComplexShape.down ℕ) n).map
        ((NatTrans.mapHomologicalComplex
          ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u) (ComplexShape.down ℕ)).app K'))
      (_root_.ModuleCat.restrictScalars g)
  have hmain :
      (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          ((curriedTensor (_root_.ModuleCat.{w} B)).flip.map
            ((_root_.ModuleCat.restrictScalars g).map u)) _).app K) n) ≫
      HomologicalComplex.homologyMap (tensorChainMapOverBase g Φ N') n ≫
      ((L₂'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom =
      (HomologicalComplex.homologyMap (tensorChainMapOverBase g Φ M') n ≫
        ((L₁'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom) ≫
      (_root_.ModuleCat.restrictScalars g).map
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex
            ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u) _).app K') n) := by
    rw [← Category.assoc, hmap, Category.assoc, hiso, ← Category.assoc]
  change ((_root_.ModuleCat.semilinearMapAddEquiv g _ (L₂'.homology n)).symm
      (HomologicalComplex.homologyMap (tensorChainMapOverBase g Φ N') n ≫
        ((L₂'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom))
      ((HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          ((curriedTensor (_root_.ModuleCat.{w} B)).flip.map
            ((_root_.ModuleCat.restrictScalars g).map u)) _).app K) n) z) =
    (HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex
        ((curriedTensor (_root_.ModuleCat.{w} B')).flip.map u) _).app K') n)
      (((_root_.ModuleCat.semilinearMapAddEquiv g _ (L₁'.homology n)).symm
        (HomologicalComplex.homologyMap (tensorChainMapOverBase g Φ M') n ≫
          ((L₁'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).hom)) z)
  exact congrArg (fun f : L₁.homology n ⟶
      (_root_.ModuleCat.restrictScalars g).obj (L₂'.homology n) ↦
    f.hom z) hmain

/-- Induced `B`-linear cohomology map on `H^n(Hom(-, M'))` along `B' ⊗_B K ⟶ K'`. -/
noncomputable def homCohomologyMapOfBaseChange (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    (M' : _root_.ModuleCat.{w} B') (n : ℕ) :
    (_root_.ModuleCat.restrictScalars g).obj ((K'.linearYonedaObj B' M').homology n) ⟶
      (K.linearYonedaObj B ((_root_.ModuleCat.restrictScalars g).obj M')).homology n :=
  let C' := K'.linearYonedaObj B' M'
  have : (_root_.ModuleCat.restrictScalars g).PreservesHomology := inferInstance
  ((C'.sc n).mapHomologyIso (_root_.ModuleCat.restrictScalars g)).inv ≫
    HomologicalComplex.homologyMap (homCochainMapOverBase g Φ M') n

/-- The zero chain map induces the zero map in `homCohomologyMapOfBaseChange`. -/
@[simp]
lemma homCohomologyMapOfBaseChange_zero (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (M' : _root_.ModuleCat.{w} B') (n : ℕ) :
    homCohomologyMapOfBaseChange g
      (0 : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K') M' n =
      0 := by
  have hz : homCochainMapOverBase g
      (0 : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K') M' = 0 := by
    ext i : 1; apply _root_.ModuleCat.hom_ext; ext (α : K'.X i ⟶ M')
    apply _root_.ModuleCat.hom_ext; ext (x : K.X i)
    change ((_root_.ModuleCat.restrictScalars g).map α)
      (((_root_.ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _ (0 : _ ⟶ K'.X i)) x) = 0
    rw [Adjunction.homEquiv_unit]
    simp only [Functor.map_zero, Limits.comp_zero, _root_.ModuleCat.hom_zero, LinearMap.zero_apply]
    exact α.hom.map_zero
  simp [homCohomologyMapOfBaseChange, hz]

/-- Naturality of `homCohomologyMapOfBaseChange` in the coefficient module `M'`. -/
lemma homCohomologyMapOfBaseChange_naturality (g : B →+* B')
    {K : ChainComplex (_root_.ModuleCat.{w} B) ℕ} {K' : ChainComplex (_root_.ModuleCat.{w} B') ℕ}
    (Φ : (((_root_.ModuleCat.extendScalars g).mapHomologicalComplex _).obj K) ⟶ K')
    {M' N' : _root_.ModuleCat.{w} B'} (u : M' ⟶ N') (n : ℕ) :
    (_root_.ModuleCat.restrictScalars g).map
        (HomologicalComplex.homologyMap (K'.linearYonedaObjMap B' u) n) ≫
      homCohomologyMapOfBaseChange g Φ N' n =
      homCohomologyMapOfBaseChange g Φ M' n ≫
        HomologicalComplex.homologyMap
          (K.linearYonedaObjMap B ((_root_.ModuleCat.restrictScalars g).map u)) n := by
  have hco :
      ((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (K'.linearYonedaObjMap B' u) ≫ homCochainMapOverBase g Φ N' =
        homCochainMapOverBase g Φ M' ≫
          K.linearYonedaObjMap B ((_root_.ModuleCat.restrictScalars g).map u) := by
    ext i : 1; apply _root_.ModuleCat.hom_ext; ext (α : K'.X i ⟶ M')
    apply _root_.ModuleCat.hom_ext; ext (x : K.X i)
    have h1 := ChainComplex.linearYonedaObjMap_f_hom_apply B' K' u i α
    have h2 := ChainComplex.linearYonedaObjMap_f_hom_apply B K
      ((_root_.ModuleCat.restrictScalars g).map u) i ((homCochainMapOverBase g Φ M').f i α)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      _root_.ModuleCat.hom_comp]
    change (((homCochainMapOverBase g Φ N').f i)
        ((K'.linearYonedaObjMap B' u).f i α)).hom x =
      (((K.linearYonedaObjMap B ((_root_.ModuleCat.restrictScalars g).map u)).f i)
        ((homCochainMapOverBase g Φ M').f i α)).hom x
    rw [h1, h2]
    rfl
  have hmap := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hco
  simp only [HomologicalComplex.homologyMap_comp] at hmap
  have hiso :
      (_root_.ModuleCat.restrictScalars g).map
          (HomologicalComplex.homologyMap (K'.linearYonedaObjMap B' u) n) ≫
        (((K'.linearYonedaObj B' N').sc n).mapHomologyIso
          (_root_.ModuleCat.restrictScalars g)).inv =
      (((K'.linearYonedaObj B' M').sc n).mapHomologyIso
          (_root_.ModuleCat.restrictScalars g)).inv ≫
        HomologicalComplex.homologyMap
          (((_root_.ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).map
            (K'.linearYonedaObjMap B' u)) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor (_root_.ModuleCat.{w} B')
        (ComplexShape.up ℕ) n).map (K'.linearYonedaObjMap B' u))
      (_root_.ModuleCat.restrictScalars g)
  dsimp only [homCohomologyMapOfBaseChange]
  rw [← Category.assoc, hiso, Category.assoc, hmap, ← Category.assoc]
end Helpers
end PaperLib.ModuleCat

namespace PaperLib.Algebra

section Definitions
universe u v
variable (R : Type u) [CommRing R] (B : Type (max u v)) [CommRing B] [_root_.Algebra R B]

/-- The `n`-th André–Quillen homology `B`-module `D_n(B/R, M) := H_n(L_{B/R} ⊗_B M)`. -/
@[expose] noncomputable def andreQuillenHomology (M : Type (max u v)) [AddCommGroup M] [Module B M]
    (n : ℕ) : _root_.ModuleCat.{max u v} B :=
  (((tensorRight (_root_.ModuleCat.of B M)).mapHomologicalComplex _).obj
    (cotangentComplex.{u, v} R B)).homology n

/-- Unfolding lemma for `andreQuillenHomology` as degree-`n` homology of `L_{B/R} ⊗_B M`. -/
lemma andreQuillenHomology_def (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    andreQuillenHomology.{u, v} R B M n =
      (((tensorRight (_root_.ModuleCat.of B M)).mapHomologicalComplex _).obj
        (cotangentComplex.{u, v} R B)).homology n := rfl

/-- The `n`-th André–Quillen cohomology `B`-module `D^n(B/R, M) := H^n(Hom_B(L_{B/R}, M))`. -/
@[expose] noncomputable def andreQuillenCohomology (M : Type (max u v)) [AddCommGroup M]
    [Module B M] (n : ℕ) : _root_.ModuleCat.{max u v} B :=
  ((cotangentComplex.{u, v} R B).linearYonedaObj B (_root_.ModuleCat.of B M)).homology n

/-- Unfolding lemma for `andreQuillenCohomology` as degree-`n` cohomology of `Hom_B(L_{B/R}, M)`. -/
lemma andreQuillenCohomology_def (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    andreQuillenCohomology.{u, v} R B M n =
      ((cotangentComplex.{u, v} R B).linearYonedaObj B (_root_.ModuleCat.of B M)).homology n := rfl
end Definitions

section VaryingBase
universe u v
variable {R R' : Type u} [CommRing R] [CommRing R']
  {B B' : Type (max u v)} [CommRing B] [CommRing B'] [_root_.Algebra R B] [_root_.Algebra R' B']

/-- Covariant `g`-semilinear map `D_n(B/R, M') →ₛₗ[g] D_n(B'/R', M')` induced by a commutative ring
square `(f : R →+* R', g : B →+* B')` for any `B'`-module `M'`. -/
@[expose] noncomputable def andreQuillenHomologyMapOfSquare (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    (M' : Type (max u v)) [AddCommGroup M'] [Module B' M'] (n : ℕ) :
    let _ : Module B M' := Module.compHom M' g
    andreQuillenHomology.{u, v} R B M' n →ₛₗ[g] andreQuillenHomology.{u, v} R' B' M' n :=
  let _ : Module B M' := Module.compHom M' g
  PaperLib.ModuleCat.tensorHomologySemilinearOfBaseChange g
    (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.of B' M') n

/-- Unfolding lemma for `andreQuillenHomologyMapOfSquare` via `cotangentComplexBaseChange`. -/
lemma andreQuillenHomologyMapOfSquare_def (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    (M' : Type (max u v)) [AddCommGroup M'] [Module B' M'] (n : ℕ) :
    let _ : Module B M' := Module.compHom M' g
    andreQuillenHomologyMapOfSquare.{u, v} f g h M' n =
      PaperLib.ModuleCat.tensorHomologySemilinearOfBaseChange g
        (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.of B' M') n := rfl

/-- Contravariant `B`-linear map `D^n(B'/R', M') ⟶ D^n(B/R, M')` in `ModuleCat B` induced by a
commutative ring square `(f : R →+* R', g : B →+* B')` for any `B'`-module `M'`. -/
@[expose] noncomputable def andreQuillenCohomologyMapOfSquare (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    (M' : Type (max u v)) [AddCommGroup M'] [Module B' M'] (n : ℕ) :
    (_root_.ModuleCat.restrictScalars g).obj (andreQuillenCohomology.{u, v} R' B' M' n) ⟶
      @andreQuillenCohomology.{u, v} R _ B _ _ M' _ (Module.compHom M' g) n :=
  let _ : Module B M' := Module.compHom M' g
  PaperLib.ModuleCat.homCohomologyMapOfBaseChange g
    (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.of B' M') n

/-- Unfolding lemma for `andreQuillenCohomologyMapOfSquare` via `cotangentComplexBaseChange`. -/
lemma andreQuillenCohomologyMapOfSquare_def (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    (M' : Type (max u v)) [AddCommGroup M'] [Module B' M'] (n : ℕ) :
    let _ : Module B M' := Module.compHom M' g
    andreQuillenCohomologyMapOfSquare.{u, v} f g h M' n =
      PaperLib.ModuleCat.homCohomologyMapOfBaseChange g
        (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.of B' M') n := rfl
end VaryingBase

section CoefficientSequences
universe u v
variable (R : Type u) [CommRing R] (B : Type (max u v)) [CommRing B] [_root_.Algebra R B]

/-- The functor `M ↦ L_{B/R} ⊗_B M` from `ModuleCat B` to `ChainComplex (ModuleCat B) ℕ`. -/
@[expose, simps] noncomputable def cotangentComplexTensorRightFunctor :
    _root_.ModuleCat.{max u v} B ⥤ ChainComplex (_root_.ModuleCat.{max u v} B) ℕ where
  obj M := ((tensorRight M).mapHomologicalComplex _).obj (cotangentComplex.{u, v} R B)
  map f :=
    { f n := (cotangentComplex.{u, v} R B).X n ◁ f
      comm' i j _ := MonoidalCategory.whisker_exchange ((cotangentComplex.{u, v} R B).d i j) f }
  map_id M := HomologicalComplex.Hom.ext (funext fun n ↦
    MonoidalCategory.whiskerLeft_id ((cotangentComplex.{u, v} R B).X n) M)
  map_comp f g := HomologicalComplex.Hom.ext (funext fun n ↦
    MonoidalCategory.whiskerLeft_comp ((cotangentComplex.{u, v} R B).X n) f g)

/-- `cotangentComplexTensorRightFunctor` is additive. -/
instance : (cotangentComplexTensorRightFunctor.{u, v} R B).Additive where
  map_add {_ _ f g} := HomologicalComplex.Hom.ext (funext fun n ↦
    MonoidalPreadditive.whiskerLeft_add (X := (cotangentComplex.{u, v} R B).X n) f g)

/-- `cotangentComplexTensorRightFunctor` is `B`-linear. -/
instance : (cotangentComplexTensorRightFunctor.{u, v} R B).Linear B where
  map_smul {_ _} f b := HomologicalComplex.Hom.ext (funext fun n ↦
    MonoidalLinear.whiskerLeft_smul ((cotangentComplex.{u, v} R B).X n) b f)

/-- `Hom_B(L_{B/R}, -)` is `B`-linear. -/
instance : ((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B).Linear B where
  map_smul {Y Z} g b := by
    ext n (a : (cotangentComplex.{u, v} R B).X n ⟶ Y)
    have h1 := (cotangentComplex.{u, v} R B).linearYonedaObjMap_f_hom_apply B (b • g) n a
    have h2 : (((b • ((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B).map g)).f n) a =
        b • (((cotangentComplex.{u, v} R B).linearYonedaObjMap B g).f n a) := rfl
    exact h1.trans ((Linear.comp_smul _ _ _ a b g).trans ((congrArg (b • ·)
      ((cotangentComplex.{u, v} R B).linearYonedaObjMap_f_hom_apply B g n a).symm).trans h2.symm))

/-- Covariant `B`-linear functor `M ↦ D_n(B/R, M)` on `ModuleCat B`. -/
@[expose] noncomputable def andreQuillenHomologyFunctor (n : ℕ) :
    _root_.ModuleCat.{max u v} B ⥤ _root_.ModuleCat.{max u v} B :=
  cotangentComplexTensorRightFunctor.{u, v} R B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B) (ComplexShape.down ℕ) n

/-- Unfolding lemma for `andreQuillenHomologyFunctor` as the composite of tensoring with `L_{B/R}`
and taking degree-`n` homology. -/
lemma andreQuillenHomologyFunctor_def (n : ℕ) : andreQuillenHomologyFunctor.{u, v} R B n =
    cotangentComplexTensorRightFunctor.{u, v} R B ⋙
      HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B) (ComplexShape.down ℕ) n :=
  rfl

/-- Evaluating `andreQuillenHomologyFunctor` at `ModuleCat.of B M` recovers `D_n(B/R, M)`. -/
@[simp, grind =]
lemma andreQuillenHomologyFunctor_obj (M : Type (max u v)) [AddCommGroup M]
    [Module B M] (n : ℕ) :
    (andreQuillenHomologyFunctor.{u, v} R B n).obj (_root_.ModuleCat.of B M) =
      andreQuillenHomology.{u, v} R B M n := rfl

/-- `andreQuillenHomologyFunctor` is additive. -/
instance (n : ℕ) : (andreQuillenHomologyFunctor.{u, v} R B n).Additive :=
  inferInstanceAs ((cotangentComplexTensorRightFunctor.{u, v} R B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
      (ComplexShape.down ℕ) n).Additive)

/-- `andreQuillenHomologyFunctor` is `B`-linear. -/
instance (n : ℕ) : (andreQuillenHomologyFunctor.{u, v} R B n).Linear B :=
  inferInstanceAs ((cotangentComplexTensorRightFunctor.{u, v} R B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
      (ComplexShape.down ℕ) n).Linear B)

/-- `andreQuillenHomologyFunctor` preserves finite biproducts. -/
instance (n : ℕ) : PreservesFiniteBiproducts (andreQuillenHomologyFunctor.{u, v} R B n) :=
  Functor.preservesFiniteBiproductsOfAdditive (andreQuillenHomologyFunctor.{u, v} R B n)

/-- Covariant `B`-linear functor `M ↦ D^n(B/R, M)` on `ModuleCat B`. -/
@[expose] noncomputable def andreQuillenCohomologyFunctor (n : ℕ) :
    _root_.ModuleCat.{max u v} B ⥤ _root_.ModuleCat.{max u v} B :=
  (cotangentComplex.{u, v} R B).linearYonedaObjFunctor B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B) (ComplexShape.up ℕ) n

/-- Unfolding lemma for `andreQuillenCohomologyFunctor` as the composite of `Hom_B(L_{B/R}, -)`
and taking degree-`n` cohomology. -/
lemma andreQuillenCohomologyFunctor_def (n : ℕ) : andreQuillenCohomologyFunctor.{u, v} R B n =
    (cotangentComplex.{u, v} R B).linearYonedaObjFunctor B ⋙
      HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B) (ComplexShape.up ℕ) n :=
  rfl

/-- Evaluating `andreQuillenCohomologyFunctor` at `ModuleCat.of B M` recovers `D^n(B/R, M)`. -/
@[simp, grind =]
lemma andreQuillenCohomologyFunctor_obj (M : Type (max u v)) [AddCommGroup M]
    [Module B M] (n : ℕ) :
    (andreQuillenCohomologyFunctor.{u, v} R B n).obj (_root_.ModuleCat.of B M) =
      andreQuillenCohomology.{u, v} R B M n := rfl

/-- `andreQuillenCohomologyFunctor` is additive. -/
instance (n : ℕ) : (andreQuillenCohomologyFunctor.{u, v} R B n).Additive :=
  inferInstanceAs (((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
      (ComplexShape.up ℕ) n).Additive)

/-- `andreQuillenCohomologyFunctor` is `B`-linear. -/
instance (n : ℕ) : (andreQuillenCohomologyFunctor.{u, v} R B n).Linear B :=
  inferInstanceAs (((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B ⋙
    HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
      (ComplexShape.up ℕ) n).Linear B)

/-- `andreQuillenCohomologyFunctor` preserves finite biproducts. -/
instance (n : ℕ) : PreservesFiniteBiproducts (andreQuillenCohomologyFunctor.{u, v} R B n) :=
  Functor.preservesFiniteBiproductsOfAdditive (andreQuillenCohomologyFunctor.{u, v} R B n)

section ShortExact
variable {R B} {S : ShortComplex (_root_.ModuleCat.{max u v} B)} (hS : S.ShortExact)
include hS

/-- Applying `Hom_B(L_{B/R}, -)` to a short exact sequence yields a short exact cochain sequence. -/
theorem shortExact_cotangentComplex_linearYonedaObjFunctor :
    (S.map ((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B)).ShortExact :=
  (cotangentComplex.{u, v} R B).shortExact_map_linearYonedaObjFunctor B hS

/-- Applying `L_{B/R} ⊗_B -` to a short exact sequence yields a short exact chain sequence. -/
theorem shortExact_cotangentComplex_tensorRightFunctor :
    (S.map (cotangentComplexTensorRightFunctor.{u, v} R B)).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.ShortExact.mk'
      (Module.Flat.lTensor_shortComplex_exact ((cotangentComplex.{u, v} R B).X n) S hS.exact)
      (inferInstanceAs (Mono ((tensorLeft ((cotangentComplex.{u, v} R B).X n)).map S.f)))
      (inferInstanceAs (Epi ((tensorLeft ((cotangentComplex.{u, v} R B).X n)).map S.g)))

/-- Connecting homomorphism `δ^n : D^n(B/R, S.X₃) ⟶ D^{n+1}(B/R, S.X₁)`. -/
@[expose] noncomputable def andreQuillenCohomologyδ (n : ℕ) :
    (andreQuillenCohomologyFunctor.{u, v} R B n).obj S.X₃ ⟶
      (andreQuillenCohomologyFunctor.{u, v} R B (n + 1)).obj S.X₁ :=
  (shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).δ n (n + 1) rfl

/-- Injectivity `0 → D^0(B/R, S.X₁) → D^0(B/R, S.X₂)` in degree `0`. -/
theorem mono_andreQuillenCohomologyFunctor_zero :
    Mono ((andreQuillenCohomologyFunctor.{u, v} R B 0).map S.f) := by
  have := (shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).mono_f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
    ((S.map ((cotangentComplex.{u, v} R B).linearYonedaObjFunctor B)).f) 0 Nat.succ_ne_zero

/-- Exactness of `D^n(B/R, S.X₁) ⟶ D^n(B/R, S.X₂) ⟶ D^n(B/R, S.X₃)`. -/
theorem andreQuillenCohomology_exact₂ (n : ℕ) :
    (S.map (andreQuillenCohomologyFunctor.{u, v} R B n)).Exact :=
  (shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).homology_exact₂ n

/-- Exactness of `D^n(B/R, S.X₂) ⟶ D^n(B/R, S.X₃) ⟶ D^{n+1}(B/R, S.X₁)`. -/
theorem andreQuillenCohomology_exact₃ (n : ℕ) :
    (ShortComplex.mk ((andreQuillenCohomologyFunctor.{u, v} R B n).map S.g)
      (andreQuillenCohomologyδ (R := R) hS n)
      ((shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).comp_δ n (n + 1)
        rfl)).Exact :=
  (shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).homology_exact₃ n (n + 1) rfl

/-- Exactness of `D^n(B/R, S.X₃) ⟶ D^{n+1}(B/R, S.X₁) ⟶ D^{n+1}(B/R, S.X₂)`. -/
theorem andreQuillenCohomology_exact₁ (n : ℕ) :
    (ShortComplex.mk (andreQuillenCohomologyδ (R := R) hS n)
      ((andreQuillenCohomologyFunctor.{u, v} R B (n + 1)).map S.f)
      ((shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).δ_comp n (n + 1)
        rfl)).Exact :=
  (shortExact_cotangentComplex_linearYonedaObjFunctor (R := R) hS).homology_exact₁ n (n + 1) rfl

/-- Connecting homomorphism `∂_{n+1} : D_{n+1}(B/R, S.X₃) ⟶ D_n(B/R, S.X₁)`. -/
@[expose] noncomputable def andreQuillenHomologyδ (n : ℕ) :
    (andreQuillenHomologyFunctor.{u, v} R B (n + 1)).obj S.X₃ ⟶
      (andreQuillenHomologyFunctor.{u, v} R B n).obj S.X₁ :=
  (shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).δ (n + 1) n rfl

/-- Surjectivity `D_0(B/R, S.X₂) → D_0(B/R, S.X₃) → 0` in degree `0`. -/
theorem epi_andreQuillenHomologyFunctor_zero :
    Epi ((andreQuillenHomologyFunctor.{u, v} R B 0).map S.g) := by
  have := (shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).epi_g
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    ((S.map (cotangentComplexTensorRightFunctor.{u, v} R B)).g) 0 Nat.succ_ne_zero

/-- Exactness of `D_n(B/R, S.X₁) ⟶ D_n(B/R, S.X₂) ⟶ D_n(B/R, S.X₃)`. -/
theorem andreQuillenHomology_exact₂ (n : ℕ) :
    (S.map (andreQuillenHomologyFunctor.{u, v} R B n)).Exact :=
  (shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).homology_exact₂ n

/-- Exactness of `D_{n+1}(B/R, S.X₂) ⟶ D_{n+1}(B/R, S.X₃) ⟶ D_n(B/R, S.X₁)`. -/
theorem andreQuillenHomology_exact₃ (n : ℕ) :
    (ShortComplex.mk ((andreQuillenHomologyFunctor.{u, v} R B (n + 1)).map S.g)
      (andreQuillenHomologyδ (R := R) hS n)
      ((shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).comp_δ (n + 1) n rfl)).Exact :=
  (shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).homology_exact₃ (n + 1) n rfl

/-- Exactness of `D_{n+1}(B/R, S.X₃) ⟶ D_n(B/R, S.X₁) ⟶ D_n(B/R, S.X₂)`. -/
theorem andreQuillenHomology_exact₁ (n : ℕ) :
    (ShortComplex.mk (andreQuillenHomologyδ (R := R) hS n)
      ((andreQuillenHomologyFunctor.{u, v} R B n).map S.f)
      ((shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).δ_comp (n + 1) n rfl)).Exact :=
  (shortExact_cotangentComplex_tensorRightFunctor (R := R) hS).homology_exact₁ (n + 1) n rfl
end ShortExact
end CoefficientSequences

section VaryingBaseNaturality
universe u v
variable {R R' : Type u} [CommRing R] [CommRing R']
  {B B' : Type (max u v)} [CommRing B] [CommRing B'] [_root_.Algebra R B] [_root_.Algebra R' B']

/-- Naturality of `andreQuillenHomologyMapOfSquare` in the `B'`-module `M'`. -/
lemma andreQuillenHomologyMapOfSquare_naturality (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    {M' N' : Type (max u v)} [AddCommGroup M'] [Module B' M'] [AddCommGroup N'] [Module B' N']
    (u : M' →ₗ[B'] N') (n : ℕ)
    (z : @andreQuillenHomology.{u, v} R _ B _ _ M' _ (Module.compHom M' g) n) :
    let _ : Module B M' := Module.compHom M' g
    let _ : Module B N' := Module.compHom N' g
    let uB : _root_.ModuleCat.of B M' ⟶ _root_.ModuleCat.of B N' :=
      _root_.ModuleCat.ofHom ⟨⟨u, u.map_add⟩, fun b m ↦ u.map_smul (g b) m⟩
    andreQuillenHomologyMapOfSquare.{u, v} f g h N' n
        ((andreQuillenHomologyFunctor.{u, v} R B n).map uB z) =
      (andreQuillenHomologyFunctor.{u, v} R' B' n).map (_root_.ModuleCat.ofHom u)
        (andreQuillenHomologyMapOfSquare.{u, v} f g h M' n z) :=
  let _ : Module B M' := Module.compHom M' g
  let _ : Module B N' := Module.compHom N' g
  PaperLib.ModuleCat.tensorHomologySemilinearOfBaseChange_naturality g
    (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.ofHom u) n z

/-- Naturality of `andreQuillenCohomologyMapOfSquare` in the `B'`-module `M'`. -/
lemma andreQuillenCohomologyMapOfSquare_naturality (f : R →+* R') (g : B →+* B')
    (h : g.comp (algebraMap R B) = (algebraMap R' B').comp f)
    {M' N' : Type (max u v)} [AddCommGroup M'] [Module B' M'] [AddCommGroup N'] [Module B' N']
    (u : M' →ₗ[B'] N') (n : ℕ) :
    let _ : Module B M' := Module.compHom M' g
    let _ : Module B N' := Module.compHom N' g
    let uB : _root_.ModuleCat.of B M' ⟶ _root_.ModuleCat.of B N' :=
      _root_.ModuleCat.ofHom ⟨⟨u, u.map_add⟩, fun b m ↦ u.map_smul (g b) m⟩
    (_root_.ModuleCat.restrictScalars g).map
        ((andreQuillenCohomologyFunctor.{u, v} R' B' n).map (_root_.ModuleCat.ofHom u)) ≫
      andreQuillenCohomologyMapOfSquare.{u, v} f g h N' n =
    andreQuillenCohomologyMapOfSquare.{u, v} f g h M' n ≫
      (andreQuillenCohomologyFunctor.{u, v} R B n).map uB :=
  let _ : Module B M' := Module.compHom M' g
  let _ : Module B N' := Module.compHom N' g
  PaperLib.ModuleCat.homCohomologyMapOfBaseChange_naturality g
    (cotangentComplexBaseChange.{u, v} f g h) (_root_.ModuleCat.ofHom u) n
end VaryingBaseNaturality

section KroneckerAndUCT
universe u v
variable (R : Type u) [CommRing R] (B : Type (max u v)) [CommRing B] [_root_.Algebra R B]
  (M : Type (max u v)) [AddCommGroup M] [Module B M]

/-- Natural `B`-linear Kronecker map `κ_n : D^n(B/R, M) →ₗ[B] (H_n(L_{B/R}) ⟶ ModuleCat.of B M)`. -/
@[expose] noncomputable def andreQuillenKronecker (n : ℕ) :
    andreQuillenCohomology.{u, v} R B M n →ₗ[B]
      (cotangentHomology.{u, v} R B n ⟶ _root_.ModuleCat.of B M) :=
  TauCeti.ChainComplex.kronecker B (cotangentComplex.{u, v} R B) (_root_.ModuleCat.of B M) n

/-- Unfolding lemma for `andreQuillenKronecker` as the chain-complex Kronecker evaluation map on
`cotangentComplex R B`. -/
lemma andreQuillenKronecker_def (n : ℕ) : andreQuillenKronecker.{u, v} R B M n =
    TauCeti.ChainComplex.kronecker B (cotangentComplex.{u, v} R B) (_root_.ModuleCat.of B M) n :=
  rfl

/-- `LinearMap`-valued Kronecker evaluation map `D^n(B/R, M) →ₗ[B] (H_n(L_{B/R}) →ₗ[B] M)`. -/
@[expose] noncomputable def andreQuillenKroneckerLinear (n : ℕ) :
    andreQuillenCohomology.{u, v} R B M n →ₗ[B]
      ((cotangentHomology.{u, v} R B n : Type (max u v)) →ₗ[B] M) :=
  _root_.ModuleCat.homLinearEquiv.toLinearMap.comp (andreQuillenKronecker.{u, v} R B M n)

/-- Applying `andreQuillenKroneckerLinear` returns the underlying `B`-linear map of
`andreQuillenKronecker`. -/
@[simp, grind =]
lemma andreQuillenKroneckerLinear_apply (n : ℕ)
    (x : andreQuillenCohomology.{u, v} R B M n) :
    andreQuillenKroneckerLinear.{u, v} R B M n x =
      (andreQuillenKronecker.{u, v} R B M n x).hom := rfl

/-- Naturality of `andreQuillenKronecker` in the coefficient `B`-module. -/
theorem andreQuillenKronecker_naturality {N : Type (max u v)} [AddCommGroup N] [Module B N]
    (g : M →ₗ[B] N) (n : ℕ) (x : andreQuillenCohomology.{u, v} R B M n) :
    andreQuillenKronecker.{u, v} R B N n
        ((andreQuillenCohomologyFunctor.{u, v} R B n).map (_root_.ModuleCat.ofHom g) x) =
      andreQuillenKronecker.{u, v} R B M n x ≫ _root_.ModuleCat.ofHom g :=
  TauCeti.ChainComplex.kronecker_coefficient_naturality (_root_.ModuleCat.ofHom g) n x

/-- In degree `0`, `κ_0 : D^0(B/R, M) → Hom_B(H_0(L_{B/R}), M)` is always bijective. -/
theorem andreQuillenKronecker_zero_bijective :
    Function.Bijective (andreQuillenKronecker.{u, v} R B M 0) :=
  TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- Canonical `B`-linear equivalence `D^0(B/R, M) ≃ₗ[B] (H_0(L_{B/R}) ⟶ ModuleCat.of B M)`. -/
@[expose] noncomputable def andreQuillenKroneckerZeroEquiv :
    andreQuillenCohomology.{u, v} R B M 0 ≃ₗ[B]
      (cotangentHomology.{u, v} R B 0 ⟶ _root_.ModuleCat.of B M) :=
  LinearEquiv.ofBijective (andreQuillenKronecker.{u, v} R B M 0)
    (andreQuillenKronecker_zero_bijective R B M)

/-- Evaluating `andreQuillenKroneckerZeroEquiv` agrees with `andreQuillenKronecker` in
degree `0`. -/
@[simp, grind =]
lemma andreQuillenKroneckerZeroEquiv_apply
    (x : andreQuillenCohomology.{u, v} R B M 0) :
    andreQuillenKroneckerZeroEquiv.{u, v} R B M x = andreQuillenKronecker.{u, v} R B M 0 x := rfl

/-- When `M` is injective in `ModuleCat B`, `κ_n` is bijective in every degree `n : ℕ`. -/
theorem andreQuillenKronecker_bijective_of_injective
    [_root_.CategoryTheory.Injective (_root_.ModuleCat.of B M)] (n : ℕ) :
    Function.Bijective (andreQuillenKronecker.{u, v} R B M n) :=
  TauCeti.ChainComplex.kronecker_bijective n

/-- Canonical `B`-linear equivalence `D^n(B/R, M) ≃ₗ[B] (H_n(L_{B/R}) ⟶ ModuleCat.of B M)` for
injective `M`. -/
@[expose] noncomputable def andreQuillenKroneckerInjectiveEquiv
    [_root_.CategoryTheory.Injective (_root_.ModuleCat.of B M)] (n : ℕ) :
    andreQuillenCohomology.{u, v} R B M n ≃ₗ[B]
      (cotangentHomology.{u, v} R B n ⟶ _root_.ModuleCat.of B M) :=
  TauCeti.ChainComplex.kroneckerEquiv B (cotangentComplex.{u, v} R B) (_root_.ModuleCat.of B M) n

/-- Evaluating `andreQuillenKroneckerInjectiveEquiv` agrees with `andreQuillenKronecker`. -/
@[simp, grind =]
lemma andreQuillenKroneckerInjectiveEquiv_apply
    [_root_.CategoryTheory.Injective (_root_.ModuleCat.of B M)] (n : ℕ)
    (x : andreQuillenCohomology.{u, v} R B M n) :
    andreQuillenKroneckerInjectiveEquiv.{u, v} R B M n x =
      andreQuillenKronecker.{u, v} R B M n x :=
  TauCeti.ChainComplex.kroneckerEquiv_apply
    (k := B) (X := cotangentComplex.{u, v} R B) (Y := _root_.ModuleCat.of B M) n x

/-- If `H_j(L_{B/R})` is projective in `ModuleCat B` for all `j < n`, then `κ_n` is bijective. -/
theorem andreQuillenKronecker_bijective_of_projective_lt (n : ℕ)
    (h : ∀ j < n, _root_.CategoryTheory.Projective (cotangentHomology.{u, v} R B j)) :
    Function.Bijective (andreQuillenKronecker.{u, v} R B M n) :=
  TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

/-- Bundled `B`-linear equivalence `D^n(B/R, M) ≃ₗ[B] (H_n(L_{B/R}) ⟶ ModuleCat.of B M)` when
`H_j(L_{B/R})` is projective for all `j < n`. -/
@[expose] noncomputable def andreQuillenKroneckerEquivOfProjectiveLt (n : ℕ)
    (h : ∀ j < n, _root_.CategoryTheory.Projective (cotangentHomology.{u, v} R B j)) :
    andreQuillenCohomology.{u, v} R B M n ≃ₗ[B]
      (cotangentHomology.{u, v} R B n ⟶ _root_.ModuleCat.of B M) :=
  LinearEquiv.ofBijective (andreQuillenKronecker.{u, v} R B M n)
    (andreQuillenKronecker_bijective_of_projective_lt R B M n h)

/-- Evaluating `andreQuillenKroneckerEquivOfProjectiveLt` agrees with `andreQuillenKronecker`. -/
@[simp, grind =]
lemma andreQuillenKroneckerEquivOfProjectiveLt_apply (n : ℕ)
    (h : ∀ j < n, _root_.CategoryTheory.Projective (cotangentHomology.{u, v} R B j))
    (x : andreQuillenCohomology.{u, v} R B M n) :
    andreQuillenKroneckerEquivOfProjectiveLt.{u, v} R B M n h x =
      andreQuillenKronecker.{u, v} R B M n x := rfl

/-- Surjectivity of `κ_n` whenever `Z_n(L_{B/R}) ↪ L_n(B/R)` splits. -/
theorem andreQuillenKronecker_surjective_of_isSplitMono (n : ℕ)
    [IsSplitMono ((cotangentComplex.{u, v} R B).iCycles n)] :
    Function.Surjective (andreQuillenKronecker.{u, v} R B M n) :=
  TauCeti.ChainComplex.kronecker_surjective_of_isSplitMono n

/-- Universal coefficient `Ext^1` map `Ext^1_B(H_j(L_{B/R}), M) →ₗ[B] D^{j+1}(B/R, M)`. -/
@[expose] noncomputable def andreQuillenExtToCohomology (j : ℕ)
    [_root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).cycles j)]
    [IsSplitMono ((cotangentComplex.{u, v} R B).iCycles j)] :
    Abelian.Ext.{max u v} (cotangentHomology.{u, v} R B j) (_root_.ModuleCat.of B M) 1 →ₗ[B]
      andreQuillenCohomology.{u, v} R B M (j + 1) :=
  TauCeti.ChainComplex.extToHomology.{max u v} B (cotangentComplex.{u, v} R B)
    (_root_.ModuleCat.of B M) (j + 1) j

/-- Injectivity of `Ext^1_B(H_j(L_{B/R}), M) →ₗ[B] D^{j+1}(B/R, M)`. -/
theorem andreQuillenExtToCohomology_injective (j : ℕ)
    [_root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).cycles j)]
    [IsSplitMono ((cotangentComplex.{u, v} R B).iCycles j)] :
    Function.Injective (andreQuillenExtToCohomology.{u, v} R B M j) :=
  TauCeti.ChainComplex.extToHomology_injective rfl

/-- Exactness of `0 → Ext^1_B(H_j(L_{B/R}), M) → D^{j+1}(B/R, M) → Hom_B(H_{j+1}(L_{B/R}), M)`. -/
theorem exact_andreQuillenExtToCohomology_kronecker (j : ℕ)
    [_root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).cycles j)]
    [IsSplitMono ((cotangentComplex.{u, v} R B).iCycles j)] :
    Function.Exact (andreQuillenExtToCohomology.{u, v} R B M j)
      (andreQuillenKronecker.{u, v} R B M (j + 1)) :=
  TauCeti.ChainComplex.exact_extToHomology_kronecker rfl

/-- In degree `0`, `Z_0(L_{B/R}) ↪ L_0(B/R)` splits unconditionally. -/
instance instIsSplitMonoCotangentComplexICyclesZero :
    IsSplitMono ((cotangentComplex.{u, v} R B).iCycles 0) :=
  IsSplitMono.of_iso ((cotangentComplex.{u, v} R B).iCycles 0)

/-- In degree `0`, `Z_0(L_{B/R}) ≅ L_0(B/R)` is projective in `ModuleCat B` unconditionally. -/
instance instProjectiveCotangentComplexCyclesZero :
    _root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).cycles 0) :=
  _root_.CategoryTheory.Projective.of_iso (asIso ((cotangentComplex.{u, v} R B).iCycles 0)).symm
    (inferInstance : _root_.CategoryTheory.Projective ((cotangentComplex.{u, v} R B).X 0))

/-- Unconditional `Ext^1` map `Ext^1_B(H_0(L_{B/R}), M) →ₗ[B] D^1(B/R, M)` for arbitrary `B/R`. -/
@[expose] noncomputable def andreQuillenExtToCohomologyOne :
    Abelian.Ext.{max u v} (cotangentHomology.{u, v} R B 0) (_root_.ModuleCat.of B M) 1 →ₗ[B]
      andreQuillenCohomology.{u, v} R B M 1 :=
  andreQuillenExtToCohomology.{u, v} R B M 0

/-- Unconditional injectivity of `Ext^1_B(H_0(L_{B/R}), M) →ₗ[B] D^1(B/R, M)`. -/
theorem andreQuillenExtToCohomologyOne_injective :
    Function.Injective (andreQuillenExtToCohomologyOne.{u, v} R B M) :=
  andreQuillenExtToCohomology_injective R B M 0

/-- Unconditional exactness of `0 → Ext^1_B(H_0(L_{B/R}), M) → D^1(B/R, M) →
Hom_B(H_1(L_{B/R}), M)`. -/
theorem exact_andreQuillenExtToCohomologyOne_kronecker :
    Function.Exact (andreQuillenExtToCohomologyOne.{u, v} R B M)
      (andreQuillenKronecker.{u, v} R B M 1) :=
  exact_andreQuillenExtToCohomology_kronecker R B M 0
end KroneckerAndUCT

section PolynomialAndRetracts
universe u v
private lemma isZero_of_retract {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C}
    (r : Retract X Y) (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← r.retract, hY.eq_of_tgt r.i 0, zero_comp]

section PolynomialContractibility
variable (R : Type u) [CommRing R] (ι : Type (max u v))

/-- Right-end contraction on `P ⊗_{P_•(P/R)} Ω_{P_•(P/R)/R} → P ⊗_P Ω_{P/R}` for `P = R[X_ι]`. -/
noncomputable def cotangentRightContractionMvPolynomial :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering _ _).obj
        (PaperLib.CommAlgCat.overCotangentFunctor R
          (_root_.CommAlgCat.of R (MvPolynomial ι R)))).obj
          (PaperLib.CommAlgCat.polynomialOverAugmentedResolution.{u, v} R
            (_root_.CommAlgCat.of R (MvPolynomial ι R)))) :=
  (PaperLib.CommAlgCat.polynomialOverRightContractionFree.{u, v} R ι).map
    (PaperLib.CommAlgCat.overCotangentFunctor R (_root_.CommAlgCat.of R (MvPolynomial ι R)))

/-- Explicit `R[X_ι]`-linear chain homotopy equivalence `L_{R[X_ι]/R} ≃ Ω[R[X_ι]⁄R][0]`. -/
noncomputable def cotangentComplexMvPolynomialHomotopyEquiv :
    HomotopyEquiv (cotangentComplex.{u, v} R (MvPolynomial ι R))
      ((ChainComplex.single₀ (_root_.ModuleCat.{max u v} (MvPolynomial ι R))).obj
        (_root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R])) :=
  (cotangentRightContractionMvPolynomial.{u, v} R ι).homotopyEquiv.trans <| HomotopyEquiv.ofIso <|
    (ChainComplex.single₀ (_root_.ModuleCat.{max u v} (MvPolynomial ι R))).mapIso
      (PaperLib.CommAlgCat.overCotangentIdIso R (_root_.CommAlgCat.of R (MvPolynomial ι R)))

/-- Canonical `R[X_ι]`-module isomorphism `H_0(L_{R[X_ι]/R}) ≅ Ω[R[X_ι]⁄R]`. -/
noncomputable def cotangentHomologyZeroMvPolynomialIso :
    cotangentHomology.{u, v} R (MvPolynomial ι R) 0 ≅
      _root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R] :=
  (cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι).toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _

/-- Canonical `R[X_ι]`-linear equivalence `H_0(L_{R[X_ι]/R}) ≃ₗ[R[X_ι]] Ω[R[X_ι]⁄R]`. -/
noncomputable def cotangentHomologyZeroMvPolynomialLinearEquiv :
    (cotangentHomology.{u, v} R (MvPolynomial ι R) 0 : Type (max u v)) ≃ₗ[MvPolynomial ι R]
      Ω[MvPolynomial ι R⁄R] :=
  (cotangentHomologyZeroMvPolynomialIso.{u, v} R ι).toLinearEquiv

/-- Higher cotangent homology `H_{n+1}(L_{R[X_ι]/R})` vanishes on polynomial algebras. -/
theorem isZero_cotangentHomology_succ_mvPolynomial (n : ℕ) :
    IsZero (cotangentHomology.{u, v} R (MvPolynomial ι R) (n + 1)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
    ((cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι).toHomologyIso (n + 1))

/-- Subsingleton instance for `H_{n+1}(L_{R[X_ι]/R})`. -/
instance instSubsingletonCotangentHomologySuccMvPolynomial (n : ℕ) :
    Subsingleton (cotangentHomology.{u, v} R (MvPolynomial ι R) (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_cotangentHomology_succ_mvPolynomial.{u, v} R ι n)

/-- Canonical `R[X_ι]`-module isomorphism `D_0(R[X_ι]/R, M) ≅ Ω[R[X_ι]⁄R] ⊗_{R[X_ι]} M`. -/
noncomputable def andreQuillenHomologyZeroMvPolynomialIso
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] :
    andreQuillenHomology.{u, v} R (MvPolynomial ι R) M 0 ≅
      _root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R] ⊗
        _root_.ModuleCat.of (MvPolynomial ι R) M :=
  ((tensorRight (_root_.ModuleCat.of (MvPolynomial ι R) M)).mapHomotopyEquiv
    (cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι)).toHomologyIso 0 ≪≫
    HomologicalComplex.homologyMapIso
      ((HomologicalComplex.singleMapHomologicalComplex (tensorRight (_root_.ModuleCat.of _ M))
        (ComplexShape.down ℕ) 0).app _) 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _

/-- Canonical `R[X_ι]`-module isomorphism `D^0(R[X_ι]/R, M) ≅ Hom_{R[X_ι]}(Ω[R[X_ι]⁄R], M)`. -/
noncomputable def andreQuillenCohomologyZeroMvPolynomialIso
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] :
    andreQuillenCohomology.{u, v} R (MvPolynomial ι R) M 0 ≅
      _root_.ModuleCat.of (MvPolynomial ι R)
        (_root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R] ⟶
          _root_.ModuleCat.of (MvPolynomial ι R) M) :=
  ((cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι).linearYonedaFunctorMap
    (MvPolynomial ι R) (_root_.ModuleCat.of (MvPolynomial ι R) M)).symm.toHomologyIso 0 ≪≫
    HomologicalComplex.homologyMapIso
      (TauCeti.ChainComplex.linearYonedaObjSingle₀Iso (MvPolynomial ι R)
        (_root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R])
        (_root_.ModuleCat.of (MvPolynomial ι R) M)) 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _

/-- Higher André–Quillen homology `D_{n+1}(R[X_ι]/R, M)` vanishes on polynomial algebras. -/
theorem isZero_andreQuillenHomology_succ_mvPolynomial
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] (n : ℕ) :
    IsZero (andreQuillenHomology.{u, v} R (MvPolynomial ι R) M (n + 1)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
    (((tensorRight (_root_.ModuleCat.of (MvPolynomial ι R) M)).mapHomotopyEquiv
      (cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι)).toHomologyIso (n + 1) ≪≫
      HomologicalComplex.homologyMapIso
        ((HomologicalComplex.singleMapHomologicalComplex (tensorRight (_root_.ModuleCat.of _ M))
          (ComplexShape.down ℕ) 0).app _) (n + 1))

/-- Subsingleton instance for `D_{n+1}(R[X_ι]/R, M)`. -/
instance instSubsingletonAndreQuillenHomologySuccMvPolynomial
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] (n : ℕ) :
    Subsingleton (andreQuillenHomology.{u, v} R (MvPolynomial ι R) M (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_andreQuillenHomology_succ_mvPolynomial.{u, v} R ι M n)

/-- Higher André–Quillen cohomology `D^{n+1}(R[X_ι]/R, M)` vanishes on polynomial algebras. -/
theorem isZero_andreQuillenCohomology_succ_mvPolynomial
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] (n : ℕ) :
    IsZero (andreQuillenCohomology.{u, v} R (MvPolynomial ι R) M (n + 1)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
    ((((cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι).linearYonedaFunctorMap
      (MvPolynomial ι R) (_root_.ModuleCat.of (MvPolynomial ι R) M)).symm).toHomologyIso (n + 1) ≪≫
      HomologicalComplex.homologyMapIso
        (TauCeti.ChainComplex.linearYonedaObjSingle₀Iso (MvPolynomial ι R)
          (_root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R])
          (_root_.ModuleCat.of (MvPolynomial ι R) M)) (n + 1))

/-- Subsingleton instance for `D^{n+1}(R[X_ι]/R, M)`. -/
instance instSubsingletonAndreQuillenCohomologySuccMvPolynomial
    (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial ι R) M] (n : ℕ) :
    Subsingleton (andreQuillenCohomology.{u, v} R (MvPolynomial ι R) M (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_andreQuillenCohomology_succ_mvPolynomial.{u, v} R ι M n)
end PolynomialContractibility

section PolynomialRetracts
variable {R : Type u} [CommRing R] {B : Type (max u v)} [CommRing B] [_root_.Algebra R B]
  {ι : Type (max u v)}

private lemma cotangentComplexBaseChange_eq_id_of_eq (f : R →+* R) (g : B →+* B)
    (h : g.comp (algebraMap R B) = (algebraMap R B).comp f)
    (hf : f = RingHom.id R) (hg : g = RingHom.id B) :
    eqToHom (congrArg (fun φ : B →+* B ↦
      ((_root_.ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cotangentComplex.{u, v} R B)) hg.symm) ≫ cotangentComplexBaseChange.{u, v} f g h =
    ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsId B)
      (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom := by
  subst hf; subst hg; exact (Category.id_comp _).trans (cotangentComplexBaseChange_id.{u, v} R B)

/-- If `B` is an `R`-algebra retract of `P = MvPolynomial ι R` via `s : B →ₐ[R] P` and
`r : P →ₐ[R] B` (`r.comp s = AlgHom.id R B`), then `L_{B/R}` is a retract of `B ⊗_P L_{P/R}` in
`ChainComplex (ModuleCat B) ℕ`. -/
noncomputable def cotangentComplexRetractOfAlgRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B) :
    Retract (cotangentComplex.{u, v} R B)
      (((_root_.ModuleCat.extendScalars r.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (cotangentComplex.{u, v} R (MvPolynomial ι R))) where
  i :=
    have hcomp : r.toRingHom.comp s.toRingHom = RingHom.id B := congrArg AlgHom.toRingHom hrs
    ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsId B)
      (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).inv ≫
      eqToHom (congrArg (fun φ : B →+* B ↦
        ((_root_.ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (cotangentComplex.{u, v} R B)) hcomp.symm) ≫
      ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsComp s.toRingHom r.toRingHom)
        (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom ≫
      ((_root_.ModuleCat.extendScalars r.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (cotangentComplexAlgMap.{u, v} s)
  r := cotangentComplexAlgMap.{u, v} r
  retract := by
    have hcomp : r.toRingHom.comp s.toRingHom = RingHom.id B := congrArg AlgHom.toRingHom hrs
    have h1 := cotangentComplexBaseChange_comp.{u, v}
      (RingHom.id R) s.toRingHom (RingHom.ext s.commutes)
      (RingHom.id R) r.toRingHom (RingHom.ext r.commutes)
    let isoApp := (NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsId B)
      (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)
    let eqH := eqToHom (congrArg (fun φ : B →+* B ↦
      ((_root_.ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cotangentComplex.{u, v} R B)) hcomp.symm)
    have htail :
        ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsComp s.toRingHom r.toRingHom)
          (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom ≫
        ((_root_.ModuleCat.extendScalars r.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (cotangentComplexAlgMap.{u, v} s) ≫ cotangentComplexAlgMap.{u, v} r =
        cotangentComplexBaseChange.{u, v} ((RingHom.id R).comp (RingHom.id R))
          (r.toRingHom.comp s.toRingHom) _ := h1.symm
    change (isoApp.inv ≫ eqH ≫
        ((NatIso.mapHomologicalComplex (_root_.ModuleCat.extendScalarsComp s.toRingHom r.toRingHom)
          (ComplexShape.down ℕ)).app (cotangentComplex.{u, v} R B)).hom ≫
        ((_root_.ModuleCat.extendScalars r.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (cotangentComplexAlgMap.{u, v} s)) ≫ cotangentComplexAlgMap.{u, v} r = 𝟙 _
    rw [Category.assoc, Category.assoc, Category.assoc, htail]
    have hsq : (r.toRingHom.comp s.toRingHom).comp (algebraMap R B) =
        (algebraMap R B).comp ((RingHom.id R).comp (RingHom.id R)) := by rw [hcomp]; rfl
    have hid := cotangentComplexBaseChange_eq_id_of_eq.{u, v}
      ((RingHom.id R).comp (RingHom.id R)) (r.toRingHom.comp s.toRingHom) hsq rfl hcomp
    change isoApp.inv ≫ (eqH ≫ cotangentComplexBaseChange.{u, v} _ _ _) = _
    rw [hid]; exact isoApp.inv_hom_id

/-- For `P = MvPolynomial ι R` and `r : P →ₐ[R] B`, `B ⊗_P L_{P/R} ≃ (B ⊗_P Ω[P⁄R])[0]`. -/
noncomputable def extendScalarsCotangentComplexMvPolynomialHomotopyEquiv
    (r : MvPolynomial ι R →ₐ[R] B) :
    HomotopyEquiv
      (((_root_.ModuleCat.extendScalars r.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (cotangentComplex.{u, v} R (MvPolynomial ι R)))
      ((ChainComplex.single₀ (_root_.ModuleCat.{max u v} B)).obj
        ((_root_.ModuleCat.extendScalars r.toRingHom).obj
          (_root_.ModuleCat.of (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R]))) :=
  ((_root_.ModuleCat.extendScalars r.toRingHom).mapHomotopyEquiv
    (cotangentComplexMvPolynomialHomotopyEquiv.{u, v} R ι)).trans <| HomotopyEquiv.ofIso <|
      (HomologicalComplex.singleMapHomologicalComplex (_root_.ModuleCat.extendScalars r.toRingHom)
        (ComplexShape.down ℕ) 0).app _

/-- If `B` is an `R`-algebra retract of `MvPolynomial ι R`, then `H_{n+1}(L_{B/R}) = 0`. -/
theorem isZero_cotangentHomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B) (n : ℕ) :
    IsZero (cotangentHomology.{u, v} R B (n + 1)) :=
  isZero_of_retract
    ((cotangentComplexRetractOfAlgRetract.{u, v} s r hrs).map
      (HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
        (ComplexShape.down ℕ) (n + 1)))
    (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
      ((extendScalarsCotangentComplexMvPolynomialHomotopyEquiv.{u, v} r).toHomologyIso (n + 1)))

/-- If `B` is an `R`-algebra retract of `MvPolynomial ι R`, then `D_{n+1}(B/R, M) = 0`. -/
theorem isZero_andreQuillenHomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B)
    (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    IsZero (andreQuillenHomology.{u, v} R B M (n + 1)) :=
  isZero_of_retract
    ((cotangentComplexRetractOfAlgRetract.{u, v} s r hrs).map
      ((tensorRight (_root_.ModuleCat.of B M)).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
          (ComplexShape.down ℕ) (n + 1)))
    (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
      (((tensorRight (_root_.ModuleCat.of B M)).mapHomotopyEquiv
        (extendScalarsCotangentComplexMvPolynomialHomotopyEquiv.{u, v} r)).toHomologyIso (n + 1) ≪≫
        HomologicalComplex.homologyMapIso
          ((HomologicalComplex.singleMapHomologicalComplex (tensorRight (_root_.ModuleCat.of B M))
            (ComplexShape.down ℕ) 0).app _) (n + 1)))

/-- If `B` is an `R`-algebra retract of `MvPolynomial ι R`, then `D^{n+1}(B/R, M) = 0`. -/
theorem isZero_andreQuillenCohomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B)
    (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    IsZero (andreQuillenCohomology.{u, v} R B M (n + 1)) :=
  isZero_of_retract
    ((cotangentComplexRetractOfAlgRetract.{u, v} s r hrs).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor B (_root_.ModuleCat.of B M) ⋙
        HomologicalComplex.homologyFunctor (_root_.ModuleCat.{max u v} B)
          (ComplexShape.up ℕ) (n + 1)))
    (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology _ 0 _ (n + 1) (Nat.succ_ne_zero n))
      ((((extendScalarsCotangentComplexMvPolynomialHomotopyEquiv.{u, v} r).linearYonedaFunctorMap
        B (_root_.ModuleCat.of B M)).symm).toHomologyIso (n + 1) ≪≫
        HomologicalComplex.homologyMapIso
          (TauCeti.ChainComplex.linearYonedaObjSingle₀Iso B _ (_root_.ModuleCat.of B M)) (n + 1)))

/-- Subsingleton form of `isZero_cotangentHomology_succ_of_algRetract`. -/
theorem subsingleton_cotangentHomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B) (n : ℕ) :
    Subsingleton (cotangentHomology.{u, v} R B (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_cotangentHomology_succ_of_algRetract.{u, v} s r hrs n)

/-- Subsingleton form of `isZero_andreQuillenHomology_succ_of_algRetract`. -/
theorem subsingleton_andreQuillenHomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B)
    (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    Subsingleton (andreQuillenHomology.{u, v} R B M (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_andreQuillenHomology_succ_of_algRetract.{u, v} s r hrs M n)

/-- Subsingleton form of `isZero_andreQuillenCohomology_succ_of_algRetract`. -/
theorem subsingleton_andreQuillenCohomology_succ_of_algRetract
    (s : B →ₐ[R] MvPolynomial ι R) (r : MvPolynomial ι R →ₐ[R] B)
    (hrs : r.comp s = AlgHom.id R B)
    (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ) :
    Subsingleton (andreQuillenCohomology.{u, v} R B M (n + 1)) :=
  _root_.ModuleCat.subsingleton_of_isZero
    (isZero_andreQuillenCohomology_succ_of_algRetract.{u, v} s r hrs M n)
end PolynomialRetracts

section SelfVanishing
variable (R : Type u) [CommRing R]
/-- Higher cotangent homology `H_{n+1}(L_{R/R})` vanishes for every commutative ring `R`. -/
theorem isZero_cotangentHomology_succ_self (n : ℕ) :
    IsZero (cotangentHomology.{u, u} R R (n + 1)) :=
  isZero_cotangentHomology_succ_of_algRetract.{u, u}
    (_root_.Algebra.ofId R (MvPolynomial PEmpty.{u + 1} R)) (MvPolynomial.aeval PEmpty.elim)
    (AlgHom.ext fun _ ↦ MvPolynomial.aeval_C _ _) n

/-- Higher André–Quillen homology `D_{n+1}(R/R, M)` vanishes for every `R`-module `M`. -/
theorem isZero_andreQuillenHomology_succ_self (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    IsZero (andreQuillenHomology.{u, u} R R M (n + 1)) :=
  isZero_andreQuillenHomology_succ_of_algRetract.{u, u}
    (_root_.Algebra.ofId R (MvPolynomial PEmpty.{u + 1} R)) (MvPolynomial.aeval PEmpty.elim)
    (AlgHom.ext fun _ ↦ MvPolynomial.aeval_C _ _) M n

/-- Higher André–Quillen cohomology `D^{n+1}(R/R, M)` vanishes for every `R`-module `M`. -/
theorem isZero_andreQuillenCohomology_succ_self (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) : IsZero (andreQuillenCohomology.{u, u} R R M (n + 1)) :=
  isZero_andreQuillenCohomology_succ_of_algRetract.{u, u}
    (_root_.Algebra.ofId R (MvPolynomial PEmpty.{u + 1} R)) (MvPolynomial.aeval PEmpty.elim)
    (AlgHom.ext fun _ ↦ MvPolynomial.aeval_C _ _) M n
end SelfVanishing
end PolynomialAndRetracts

section Witnesses
/-- Concrete nontriviality witness: `D_0(ℤ[X]/ℤ, ℤ[X])` is nontrivial while `D_1` vanishes. -/
private theorem nontrivial_andreQuillenHomology_zero_mvPolynomial_int :
    Nontrivial (andreQuillenHomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0) := by
  let P := MvPolynomial Unit ℤ
  let iso0 := andreQuillenHomologyZeroMvPolynomialIso.{0, 0} ℤ Unit P
  let eTensor := (ρ_ (_root_.ModuleCat.of P Ω[P⁄ℤ])).toLinearEquiv
  let eBasis : Ω[P⁄ℤ] ≃ₗ[P] (Unit →₀ P) := KaehlerDifferential.mvPolynomialEquiv ℤ Unit
  have hFinsupp : Nontrivial (Unit →₀ P) := ⟨0, Finsupp.single () 1, fun h0 ↦ by
    have h1 := congrArg (fun f : Unit →₀ P ↦ f ()) h0; simp at h1⟩
  exact @Equiv.nontrivial _ _ (iso0.toLinearEquiv.trans (eTensor.trans eBasis)).toEquiv hFinsupp

/-- Concrete nontriviality witness: `D^0(ℤ[X]/ℤ, ℤ[X])` is nontrivial while `D^1` vanishes. -/
private theorem nontrivial_andreQuillenCohomology_zero_mvPolynomial_int :
    Nontrivial (andreQuillenCohomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0) := by
  let P := MvPolynomial Unit ℤ
  let iso0 := andreQuillenCohomologyZeroMvPolynomialIso.{0, 0} ℤ Unit P
  let b := KaehlerDifferential.mvPolynomialBasis ℤ Unit
  have hHom : Nontrivial (_root_.ModuleCat.of P Ω[P⁄ℤ] ⟶ _root_.ModuleCat.of P P) :=
    ⟨0, _root_.ModuleCat.ofHom (b.constr P fun _ ↦ (1 : P)), fun h0 ↦ by
      have h1 : (0 : _root_.ModuleCat.of P Ω[P⁄ℤ] ⟶ _root_.ModuleCat.of P P) (b ()) =
          (_root_.ModuleCat.ofHom (b.constr P fun _ ↦ (1 : P))) (b ()) :=
        congrArg (fun f : _root_.ModuleCat.of P Ω[P⁄ℤ] ⟶ _root_.ModuleCat.of P P ↦ f (b ())) h0
      change (0 : P) = b.constr P (fun _ ↦ (1 : P)) (b ()) at h1
      rw [Module.Basis.constr_basis] at h1; exact zero_ne_one h1⟩
  exact @Equiv.nontrivial _ _ iso0.toLinearEquiv.toEquiv hHom

/-- Separating degree-`0` nontriviality and degree-`1` vanishing of André–Quillen homology and
cohomology on `ℤ[X]` over `ℤ`. -/
private theorem nontrivial_zero_and_isZero_one_andreQuillen_int :
    Nontrivial (andreQuillenHomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0) ∧
    Nontrivial (andreQuillenCohomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0) ∧
    IsZero (andreQuillenHomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1) ∧
    IsZero (andreQuillenCohomology.{0, 0} ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1) :=
  ⟨nontrivial_andreQuillenHomology_zero_mvPolynomial_int,
    nontrivial_andreQuillenCohomology_zero_mvPolynomial_int,
    isZero_andreQuillenHomology_succ_mvPolynomial.{0, 0} ℤ Unit (MvPolynomial Unit ℤ) 0,
    isZero_andreQuillenCohomology_succ_mvPolynomial.{0, 0} ℤ Unit (MvPolynomial Unit ℤ) 0⟩
end Witnesses

end PaperLib.Algebra
