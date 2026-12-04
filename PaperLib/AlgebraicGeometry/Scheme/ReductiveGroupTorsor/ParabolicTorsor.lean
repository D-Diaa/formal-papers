module

public import PaperLib.Algebra.CentralSimple.InvolutionIndex
public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Product
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Semisimple.Basic
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.FiniteType
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Clifford.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

import Mathlib.RingTheory.SimpleRing.Matrix
import PaperLib.FieldTheory.QuadraticForm.RationalAnisotropic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Trivial
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Parabolic Reduction of Hopf–Galois Torsors, Strong Isotropy, and Classical Criteria

Develops (under standard Lean axioms) infrastructure for parabolic reduction of Hopf–Galois torsors,
strongly isotropic semisimple algebraic groups, Dynkin-type and almost-simple classification
predicates, and concrete KMRT / quadratic-form / central-simple-algebra strong-isotropy criteria
over `TauCeti.SemisimpleCommHopfAlgCat`, `TauCeti.HopfIdeal.IsParabolic`, `TauCeti.DynkinType`,
`TauCeti.BrauerGroup`, and `TauCeti.RegularFormClass`.

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicGeometry`:

- **Parabolic reduction and strong isotropy**: `coactReductionTargetMap`,
  `HopfGaloisTorsor.AdmitsReductionTo`, `HopfTorsorClass.AdmitsReductionTo`,
  `HopfGaloisTorsor.IsIsotropic`, `HopfTorsorClass.IsIsotropic`,
  `IsStronglyIsotropicFiniteTypeHopf`, `IsStronglyIsotropicGroup`,
  `trivialSemisimpleCommHopfAlg`.
- **Chevalley models, quotients, almost-simplicity, and Dynkin types**:
  `chevalleyFiniteTypeHopfAlg`, `HasQuotientMorphism`, `IsAlmostSimpleGroup`, `HasDynkinType`,
  `HasSquarefreeTypeAFactors`, `IsTitsStronglyIsotropicValidType`.
- **Concrete KMRT / quadratic-form criteria and group identifications**: `brauerClass`,
  `IsGLnDModMuDStronglyIsotropic`, `IsOuterTypeAStronglyIsotropic`, `IsPGSpStronglyIsotropic`,
  `IsSpAStronglyIsotropic`, `IsSOEvenStronglyIsotropic`, `IsSO10StronglyIsotropic`,
  `IsSpinQStronglyIsotropic`, `IsQuadraticCliffordCenter`, `ObstructsSpinEvenStrongIsotropy`,
  `HasNonSplitEvenCliffordObstruction`, `HasSplittingFieldEvenAdjointObstruction`,
  `IsOddSpinCliffordDataOf`, `IsSplitSymplecticGroup`, `soCoordinateHopfAlgebra`, `IsSpinGroupOf`,
  `IsSLnDModMuDGroup`, `slProdSemisimpleHopfAlg`, `slProdPointsMulEquiv`, `IsSLProdQuotientGroup`.

## Main results

- **Parabolic reduction and trivial-group sharpness**: `coactReductionTargetMap_tmul`,
  `HopfGaloisTorsor.AdmitsReductionTo.congr`, `HopfGaloisTorsor.admitsReductionTo_trivial`,
  `HopfGaloisTorsor.mk_eq_one_of_admitsReductionTo_augmentation`,
  `HopfTorsorClass.admitsReductionTo_mk`, `HopfTorsorClass.isIsotropic_mk`,
  `HopfTorsorClass.isIsotropic_one_iff`, `isStronglyIsotropicGroup_iff`,
  `not_isStronglyIsotropicGroup_trivial`.
- **Structure theory and Tits valid types**: `baseChangeAlgClosureSemisimple`,
  `hasQuotientMorphism_iff`, `hasQuotientMorphism_refl`, `not_isAlmostSimpleGroup_trivial`,
  `HasDynkinType.valid`, `IsTitsStronglyIsotropicValidType.valid`, and constructor
  characterizations for types `A_n`, `B_n`, `C_n`, `D_n`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`.
- **Sharpness and empty-product base case**:
  `not_isSO10StronglyIsotropic_of_quaternionClass_ne_one`, `isSLProdQuotientGroup_zero`.

## References

- A. Borel & J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), 55–151,
  DOI `10.1007/BF02684375`.
- J. Tits, *Strongly inner anisotropic forms of simple algebraic groups*, J. Algebra 131 (1990),
  no. 2, 648–677, DOI `10.1016/0021-8693(90)90201-X`.
- R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS (2016; orig.
  1968), DOI `10.1090/ulect/066`.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer
  (1991), DOI `10.1007/978-1-4612-0941-6`.
- M.-A. Knus, A. Merkurjev, M. Rost & J.-P. Tignol, *The Book of Involutions*, AMS Colloq. Publ.
  44 (1998), DOI `10.1090/coll/044`.
- S. A. Amitsur, *Generic Splitting Fields of Central Simple Algebras*, Ann. of Math. (2) 62
  (1955), 8–43, DOI `10.2307/2007098`.
-/

public section

open CategoryTheory TauCeti PaperLib.HopfAlgebra PaperLib.ComoduleAlgebra
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

private noncomputable def quotientAugmentationEquiv (k : Type u) [Field k]
    (H : _root_.CommHopfAlgCat.{u} k) :
    _root_.CommHopfAlgCat.quotient H (HopfIdeal.augmentation k H) ≃ₐ[k] k :=
  let I := HopfIdeal.augmentation k H
  let Q := _root_.CommHopfAlgCat.quotient H I
  let counit : H →ₐ[k] k := Bialgebra.counitAlgHom k H
  have hker : ∀ x ∈ I.toIdeal, counit x = 0 := fun x hx ↦
    (TauCeti.HopfIdeal.mem_augmentation (R := k) (H := H)).mp
      (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
  let φQ : Q →ₐ[k] k := Ideal.Quotient.liftₐ I.toIdeal counit hker
  let ψQ : k →ₐ[k] Q := Algebra.ofId k Q
  AlgEquiv.ofAlgHom φQ ψQ
    (AlgHom.ext fun c ↦ φQ.commutes c)
    (AlgHom.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk I.toIdeal (algebraMap k H (counit x)) =
        Ideal.Quotient.mk I.toIdeal x
      rw [Ideal.Quotient.eq]
      apply TauCeti.HopfIdeal.mem_toIdeal.mpr
      rw [TauCeti.HopfIdeal.mem_augmentation]
      simp [counit])

/-! ### 1. Parabolic Reduction of Hopf–Galois Torsors and Strong Isotropy -/

section ParabolicReduction

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]

/-- Target ring homomorphism `T_carrier ⊗[k] H →+* T₀_carrier ⊗[K] Q` induced by a
`K`-algebra homomorphism `π : T_carrier →ₐ[K] T₀_carrier` and the quotient projection
`H → (K ⊗[k] H) ⧸ I`. -/
noncomputable def coactReductionTargetMap {T_carrier T₀_carrier : Type u}
    [CommRing T_carrier] [Algebra k T_carrier] [Algebra K T_carrier]
    [IsScalarTower k K T_carrier] [CommRing T₀_carrier] [Algebra K T₀_carrier]
    (π : T_carrier →ₐ[K] T₀_carrier)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    T_carrier ⊗[k] H →+*
      T₀_carrier ⊗[K]
        (_root_.CommHopfAlgCat.quotient
          (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)) I :
          Type u) :=
  let HK := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)
  let Q := _root_.CommHopfAlgCat.quotient HK I
  let qK : HK →ₐc[K] Q := (_root_.CommHopfAlgCat.mkQuotient HK I).hom
  let _ : Algebra k (T₀_carrier ⊗[K] Q) := Algebra.restrictScalars k K (T₀_carrier ⊗[K] Q)
  let πk : T_carrier →ₐ[k] T₀_carrier ⊗[K] Q :=
    { toFun := fun a ↦ π a ⊗ₜ[K] (1 : Q)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b ↦ by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun a b ↦ by rw [map_add, TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        change π (algebraMap k T_carrier r) ⊗ₜ[K] (1 : Q) =
          algebraMap K (T₀_carrier ⊗[K] Q) (algebraMap k K r)
        rw [IsScalarTower.algebraMap_apply k K T_carrier r, π.commutes,
          Algebra.TensorProduct.algebraMap_apply] }
  let qk : H →ₐ[k] T₀_carrier ⊗[K] Q :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := K) (A := T₀_carrier) (B := Q)).toRingHom.comp
          (qK.toAlgHom.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := H)).toRingHom)
      commutes' := fun r ↦ by
        change (1 : T₀_carrier) ⊗ₜ[K] qK ((1 : K) ⊗ₜ[k] algebraMap k H r) =
          algebraMap K (T₀_carrier ⊗[K] Q) (algebraMap k K r)
        have hr : ((1 : K) ⊗ₜ[k] algebraMap k H r : HK) =
            algebraMap K HK (algebraMap k K r) := by
          change (1 : K) ⊗ₜ[k] algebraMap k H r = algebraMap k K r ⊗ₜ[k] (1 : H)
          simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        rw [hr, AlgHomClass.commutes qK, Algebra.algebraMap_eq_smul_one (R := K) (A := Q),
          TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          ← Algebra.algebraMap_eq_smul_one (R := K) (A := T₀_carrier)]
        exact (Algebra.TensorProduct.algebraMap_apply (R := K) (A := T₀_carrier) (B := Q)
          (algebraMap k K r)).symm }
  (Algebra.TensorProduct.lift πk qk (fun _ _ ↦ Commute.all _ _)).toRingHom

/-- Evaluation of `coactReductionTargetMap` on a pure tensor `a ⊗ₜ[k] h`. -/
@[simp]
theorem coactReductionTargetMap_tmul {T_carrier T₀_carrier : Type u}
    [CommRing T_carrier] [Algebra k T_carrier] [Algebra K T_carrier]
    [IsScalarTower k K T_carrier] [CommRing T₀_carrier] [Algebra K T₀_carrier]
    (π : T_carrier →ₐ[K] T₀_carrier)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)))
    (a : T_carrier) (h : H) :
    coactReductionTargetMap π I (a ⊗ₜ[k] h) =
      π a ⊗ₜ[K]
        (_root_.CommHopfAlgCat.mkQuotient
          (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)) I).hom
          ((1 : K) ⊗ₜ[k] h) := by
  unfold coactReductionTargetMap
  dsimp only
  let _ : Algebra k
      (T₀_carrier ⊗[K]
        (_root_.CommHopfAlgCat.quotient
          (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)) I)) :=
    Algebra.restrictScalars k K _
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  change (π a ⊗ₜ[K] (1 : _)) * ((1 : T₀_carrier) ⊗ₜ[K] _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- A `HopfGaloisTorsor k H K` `T` **admits reduction** to a closed subgroup of `K ⊗[k] H` cut out
by a Hopf ideal `I` if there exists a torsor `T₀` under `(K ⊗[k] H) ⧸ I` over `K` together
with a `K`-algebra homomorphism `π : T.carrier →ₐ[K] T₀.carrier` intertwining the right
coactions along `h ↦ [1 ⊗ₜ[k] h]`. -/
@[expose]
def HopfGaloisTorsor.AdmitsReductionTo (T : HopfGaloisTorsor k H K)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    Prop :=
  ∃ (T₀ : HopfGaloisTorsor K
      (_root_.CommHopfAlgCat.quotient
        (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)) I) K),
    let _ : Algebra K T₀.carrier := T₀.algebraBase
    ∃ π : T.carrier →ₐ[K] T₀.carrier,
      ∀ a : T.carrier,
        TauCeti.Comodule.coact (R := K)
          (C := (_root_.CommHopfAlgCat.quotient
            (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)) I))
          (π a) =
          coactReductionTargetMap π I (TauCeti.Comodule.coact (R := k) (C := H) a)

/-- Equivariantly isomorphic `HopfGaloisTorsor`s admit reduction to the same Hopf ideals. -/
theorem HopfGaloisTorsor.AdmitsReductionTo.congr {T₁ T₂ : HopfGaloisTorsor k H K}
    (e : HopfGaloisTorsorEquiv T₁ T₂)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    T₁.AdmitsReductionTo I ↔ T₂.AdmitsReductionTo I := by
  have hstep {A B : HopfGaloisTorsor k H K} (eAB : HopfGaloisTorsorEquiv A B) :
      B.AdmitsReductionTo I → A.AdmitsReductionTo I := by
    rintro ⟨T₀, π, hπ⟩
    let _ : Algebra K T₀.carrier := T₀.algebraBase
    refine ⟨T₀, π.comp eAB.toAlgEquiv.toAlgHom, fun a ↦ ?_⟩
    rw [AlgHom.comp_apply, hπ]
    erw [eAB.map_coact a]
    induction TauCeti.Comodule.coact (R := k) (C := H) a using TensorProduct.inductionOn with
    | tmul x h =>
      rw [Algebra.TensorProduct.map_tmul]
      rw [coactReductionTargetMap_tmul, coactReductionTargetMap_tmul]
      rfl
    | add u v hu hv =>
      rw [map_add, (coactReductionTargetMap π I).map_add,
        (coactReductionTargetMap (π.comp eAB.toAlgEquiv.toAlgHom) I).map_add, hu, hv]
  exact ⟨fun h ↦ hstep e.symm h, fun h ↦ hstep e h⟩

/-- The trivial torsor admits reduction to every Hopf ideal of `K ⊗[k] H`. -/
theorem HopfGaloisTorsor.admitsReductionTo_trivial
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    (HopfGaloisTorsor.trivial k H K).AdmitsReductionTo I := by
  let HK := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)
  let Q := (_root_.CommHopfAlgCat.quotient HK I)
  let hkF : ∀ r : k, algebraMap k H r ∈ TauCeti.ComoduleAlgebra.coinvariants k H H :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k H H).algebraMap_mem r
  let hQF : ∀ r : K, algebraMap K Q r ∈ TauCeti.ComoduleAlgebra.coinvariants K Q Q :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants K Q Q).algebraMap_mem r
  have _ : Nontrivial H := (Bialgebra.counitAlgHom k H).domain_nontrivial
  have _ : Nontrivial Q := (Bialgebra.counitAlgHom K Q).domain_nontrivial
  let T_triv : HopfGaloisTorsor k H K :=
    let _ : TauCeti.ComoduleAlgebra k H (K ⊗[k] H) := TauCeti.ComoduleAlgebra.baseChange K hkF
    { carrier := K ⊗[k] H
      isHopfGaloisOver :=
        { faithfullyFlat := inferInstance
          algebraMap_mem_coinvariants :=
            TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hkF
          bijective_galoisMap := TauCeti.ComoduleAlgebra.galoisMap_baseChange_self_bijective K } }
  let T₀_triv : HopfGaloisTorsor K Q K :=
    let _ : TauCeti.ComoduleAlgebra K Q (K ⊗[K] Q) := TauCeti.ComoduleAlgebra.baseChange K hQF
    { carrier := K ⊗[K] Q
      isHopfGaloisOver :=
        { faithfullyFlat := inferInstance
          algebraMap_mem_coinvariants :=
            TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hQF
          bijective_galoisMap := TauCeti.ComoduleAlgebra.galoisMap_baseChange_self_bijective K } }
  obtain ⟨e⟩ := (HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom T_triv).mpr
    ⟨Algebra.TensorProduct.lift (AlgHom.id K K)
      ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k H)) fun _ _ ↦ Commute.all _ _⟩
  rw [← HopfGaloisTorsor.AdmitsReductionTo.congr e I]
  let qK : HK →ₐc[K] Q := (_root_.CommHopfAlgCat.mkQuotient HK I).hom
  let π : K ⊗[k] H →ₐ[K] K ⊗[K] Q :=
    (Algebra.TensorProduct.includeRight (R := K) (A := K) (B := Q)).comp qK.toAlgHom
  refine ⟨T₀_triv, π, fun a ↦ ?_⟩
  induction a using TensorProduct.inductionOn with
  | tmul c h =>
    change TauCeti.ComoduleAlgebra.baseChangeCoact K hQF (π (c ⊗ₜ[k] h)) =
      coactReductionTargetMap π I (TauCeti.ComoduleAlgebra.baseChangeCoact K hkF (c ⊗ₜ[k] h))
    simp only [π, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      Algebra.TensorProduct.includeRight_apply, TauCeti.ComoduleAlgebra.baseChangeCoact_tmul]
    change (Algebra.TensorProduct.assoc K K K K Q Q).symm
        (1 ⊗ₜ[K] Coalgebra.comul (R := K) (qK (c ⊗ₜ[k] h))) =
      coactReductionTargetMap π I
        ((Algebra.TensorProduct.assoc k k K K H H).symm (c ⊗ₜ[k] Coalgebra.comul (R := k) h))
    rw [← CoalgHomClass.map_comp_comul_apply qK (c ⊗ₜ[k] h),
      TauCeti.Coalgebra.baseChange_comul_tmul]
    generalize Coalgebra.comul (R := k) h = ch
    induction ch using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul]
      change (Algebra.TensorProduct.assoc K K K K Q Q).symm
          ((1 : K) ⊗ₜ[K] (qK (c ⊗ₜ[k] h₁) ⊗ₜ[K] qK ((1 : K) ⊗ₜ[k] h₂))) =
        coactReductionTargetMap π I
          ((Algebra.TensorProduct.assoc k k K K H H).symm (c ⊗ₜ[k] (h₁ ⊗ₜ[k] h₂)))
      rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.assoc_symm_tmul]
      erw [coactReductionTargetMap_tmul]
      rfl
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add]
      rw [map_add, map_add, TensorProduct.tmul_add, map_add,
        map_add, (coactReductionTargetMap π I).map_add, hu, hv]
  | add x y hx hy =>
    change TauCeti.ComoduleAlgebra.baseChangeCoact K hQF (π (x + y)) =
      coactReductionTargetMap π I (TauCeti.ComoduleAlgebra.baseChangeCoact K hkF (x + y))
    rw [map_add, map_add, map_add, (coactReductionTargetMap π I).map_add]
    exact congrArg₂ (· + ·) hx hy

/-- Reduction to the augmentation ideal forces triviality of the torsor class. -/
theorem HopfGaloisTorsor.mk_eq_one_of_admitsReductionTo_augmentation
    {T : HopfGaloisTorsor k H K}
    (hred : T.AdmitsReductionTo
      (HopfIdeal.augmentation K
        (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)))) :
    HopfTorsorClass.mk T = 1 := by
  let HK := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)
  let I := HopfIdeal.augmentation K HK
  let Q := (_root_.CommHopfAlgCat.quotient HK I)
  obtain ⟨T₀, π, -⟩ := hred
  let eQ : Q ≃ₐ[K] K := quotientAugmentationEquiv K HK
  have hfinQ : Module.Finite K Q := Module.Finite.equiv eQ.toLinearEquiv.symm
  have hrankQ : Module.finrank K Q = 1 := by
    rw [eQ.toLinearEquiv.finrank_eq, Module.finrank_self]
  let _ : Algebra K T₀.carrier := T₀.algebraBase
  have halg : T₀.algebra = T₀.algebraBase := Algebra.algebra_ext _ _ fun c ↦
    (@IsScalarTower.algebraMap_apply K K T₀.carrier _ _ _ (Algebra.id K)
      T₀.algebra T₀.algebraBase T₀.isScalarTower c).symm
  have hrankT₀ : @Module.finrank K T₀.carrier _ _ T₀.algebraBase.toModule = 1 := by
    have h := @IsHopfGaloisOver.finrank_eq K Q K T₀.carrier
      _ _ _ hfinQ _ (Algebra.id K) T₀.commRing T₀.algebraBase T₀.algebra T₀.isScalarTower
      T₀.comoduleAlgebra T₀.isHopfGaloisOver
    rw [halg] at h
    exact h.trans hrankQ
  have hfinT₀ : @Module.Finite K T₀.carrier _ _ T₀.algebraBase.toModule := by
    have h := @IsHopfGaloisOver.finite K Q K T₀.carrier
      _ _ _ hfinQ _ (Algebra.id K) T₀.commRing T₀.algebraBase T₀.algebra T₀.isScalarTower
      T₀.comoduleAlgebra T₀.isHopfGaloisOver
    rwa [halg] at h
  have hntT₀ : Nontrivial T₀.carrier :=
    @IsHopfGaloisOver.nontrivial K Q K T₀.carrier
      _ _ _ _ inferInstance (Algebra.id K) T₀.commRing T₀.algebraBase T₀.algebra
      T₀.isScalarTower T₀.comoduleAlgebra T₀.isHopfGaloisOver
  have hinj : Function.Injective (algebraMap K T₀.carrier) := RingHom.injective _
  have htop : LinearMap.range (Algebra.linearMap K T₀.carrier) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective (Algebra.linearMap K T₀.carrier) hinj).finrank_eq.symm.trans
        (hrankT₀.trans (Module.finrank_self K).symm).symm)
  have hsurj : Function.Surjective (algebraMap K T₀.carrier) :=
    LinearMap.range_eq_top.mp htop
  let σ : T₀.carrier →ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K T₀.carrier) ⟨hinj, hsurj⟩).symm.toAlgHom
  exact HopfTorsorClass.mk_eq_one_iff_nonempty_algHom.mpr ⟨σ.comp π⟩

/-- Pointed-class lift of `HopfGaloisTorsor.AdmitsReductionTo`. -/
@[expose]
def HopfTorsorClass.AdmitsReductionTo (α : HopfTorsorClass k H K)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    Prop :=
  ∃ T : HopfGaloisTorsor k H K, HopfTorsorClass.mk T = α ∧ T.AdmitsReductionTo I

/-- Reduction of a representative class `HopfTorsorClass.mk T`. -/
@[simp, grind =]
theorem HopfTorsorClass.admitsReductionTo_mk (T : HopfGaloisTorsor k H K)
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H))) :
    (HopfTorsorClass.mk T).AdmitsReductionTo I ↔ T.AdmitsReductionTo I := by
  constructor
  · rintro ⟨T', hT', hred⟩
    obtain ⟨e⟩ := HopfTorsorClass.mk_eq_mk_iff.mp hT'
    exact (HopfGaloisTorsor.AdmitsReductionTo.congr e I).mp hred
  · intro hred
    exact ⟨T, rfl, hred⟩

/-- A torsor under a finite-type commutative Hopf algebra `H` over `K / k` is **isotropic** if it
admits reduction to a proper `K`-parabolic subgroup of `K ⊗[k] H`. -/
@[expose]
def HopfGaloisTorsor.IsIsotropic {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (T : HopfGaloisTorsor k H.obj K) : Prop :=
  ∃ I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj,
    HopfIdeal.IsParabolic K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj I ∧
      I ≠ ⊥ ∧ T.AdmitsReductionTo I

/-- Isotropy of a `HopfTorsorClass` under a finite-type commutative Hopf algebra `H`. -/
@[expose]
def HopfTorsorClass.IsIsotropic {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (α : HopfTorsorClass k H.obj K) : Prop :=
  ∃ I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj,
    HopfIdeal.IsParabolic K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj I ∧
      I ≠ ⊥ ∧ α.AdmitsReductionTo I

/-- Isotropy of `HopfTorsorClass.mk T` agrees with isotropy of `T`. -/
@[simp, grind =]
theorem HopfTorsorClass.isIsotropic_mk {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (T : HopfGaloisTorsor k H.obj K) :
    (HopfTorsorClass.mk T).IsIsotropic ↔ T.IsIsotropic := by
  simp [HopfTorsorClass.IsIsotropic, HopfGaloisTorsor.IsIsotropic]

/-- The trivial torsor over `K` is isotropic iff `K ⊗[k] H` admits a proper parabolic
`K`-subgroup. -/
theorem HopfTorsorClass.isIsotropic_one_iff {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    (1 : HopfTorsorClass k H.obj K).IsIsotropic ↔
      ∃ I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj,
        HopfIdeal.IsParabolic K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj I ∧
          I ≠ ⊥ := by
  rw [HopfTorsorClass.one_def, HopfTorsorClass.isIsotropic_mk]
  exact ⟨fun ⟨I, hP, hne, _⟩ ↦ ⟨I, hP, hne⟩,
    fun ⟨I, hP, hne⟩ ↦ ⟨I, hP, hne, HopfGaloisTorsor.admitsReductionTo_trivial I⟩⟩

end ParabolicReduction

section StrongIsotropyDefs

/-- A finite-type affine group scheme `Spec H` over `k` is **strongly isotropic** if for every
field extension `K / k`, every `H_K`-torsor over `K` is isotropic. -/
@[expose]
def IsStronglyIsotropicFiniteTypeHopf (k : Type u) [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (α : HopfTorsorClass k H.obj K), α.IsIsotropic

/-- A semisimple algebraic group `H : SemisimpleCommHopfAlgCat k` is **strongly isotropic** if for
every field extension `K / k`, every `H_K`-torsor over `K` reduces to a proper `K`-parabolic
subgroup of `H_K`. -/
def IsStronglyIsotropicGroup (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  IsStronglyIsotropicFiniteTypeHopf k H.obj

/-- Unfolding of `IsStronglyIsotropicGroup`. -/
@[grind =]
theorem isStronglyIsotropicGroup_iff (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) :
    IsStronglyIsotropicGroup k H ↔
      ∀ (K : Type u) [Field K] [Algebra k K] (α : HopfTorsorClass k H.obj.obj K),
        α.IsIsotropic :=
  Iff.rfl

private lemma trivialSemisimpleCommHopfAlg_property (k : Type u) [Field k] :
    TauCeti.semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k k) := by
  let K := AlgebraicClosure k
  let Hk := (FiniteTypeCommHopfAlgCat.of k k).obj
  let HK :=
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.of k k)).obj
  have hsmooth : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.of k k) := inferInstance
  have hconn : geometricallyConnectedCommHopfAlgProperty k Hk := by
    rw [geometricallyConnectedCommHopfAlgProperty_iff]
    intro L _ _
    let eRing : (k ⊗[k] L) ≃+* L := (Algebra.TensorProduct.lid k L).toRingEquiv
    let eHomeo := (PrimeSpectrum.homeomorphOfRingEquiv eRing).symm
    exact eHomeo.surjective.connectedSpace eHomeo.continuous
  let ebAlg : HK ≃ₐ[K] K :=
    { toRingEquiv := (Algebra.TensorProduct.rid k K K).toRingEquiv
      commutes' := fun c ↦ by simp }
  have htmul_eq (c : K) (r : Hk) :
      (c ⊗ₜ[k] r : HK) = algebraMap K HK (c * algebraMap k K (r : k)) := by
    have hr : r = algebraMap k Hk (r : k) := rfl
    conv_lhs => rw [hr]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_comm, Algebra.TensorProduct.algebraMap_apply]
    rfl
  let eb : HK ≃ₐc[K] K :=
    BialgEquiv.ofAlgEquiv ebAlg
      (AlgHom.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c r =>
          rw [htmul_eq]
          change Coalgebra.counit (R := K) (algebraMap K HK (c * algebraMap k K (r : k))) =
            ebAlg (algebraMap K HK (c * algebraMap k K (r : k)))
          rw [Bialgebra.counit_algebraMap, ebAlg.commutes]
          rfl
        | add u v hu hv => simp only [map_add, hu, hv])
      (AlgHom.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c r =>
          rw [htmul_eq]
          let s := c * algebraMap k K (r : k)
          change (Algebra.TensorProduct.map ebAlg.toAlgHom ebAlg.toAlgHom)
              ((Bialgebra.comulAlgHom K HK) (algebraMap K HK s)) =
            (Bialgebra.comulAlgHom K K) (ebAlg (algebraMap K HK s))
          rw [(Bialgebra.comulAlgHom K HK).commutes, ebAlg.commutes,
            (Bialgebra.comulAlgHom K K).commutes, AlgHom.commutes]
        | add u v hu hv => simp only [map_add, hu, hv])
  let e : HK ≅ _root_.CommHopfAlgCat.of K K :=
    { hom := _root_.CommHopfAlgCat.ofHom eb.toBialgHom
      inv := _root_.CommHopfAlgCat.ofHom eb.symm.toBialgHom
      hom_inv_id :=
        _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eb.symm_apply_apply x)
      inv_hom_id :=
        _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eb.apply_symm_apply x) }
  refine semisimpleCommHopfAlgProperty_of_geometricFiber_iso k _ (_root_.CommHopfAlgCat.of K K)
    hsmooth hconn e fun I _ _ _ _ ↦ ?_
  apply le_antisymm
    (TauCeti.HopfIdeal.le_augmentation (R := K) (H := _root_.CommHopfAlgCat.of K K) I)
  intro x hx
  rw [TauCeti.HopfIdeal.mem_augmentation] at hx
  have hx0 : x = 0 := by simpa [Bialgebra.counit_algebraMap] using hx
  rw [hx0]
  exact I.toIdeal.zero_mem

/-- The trivial semisimple group `Spec k` over a field `k`. -/
noncomputable def trivialSemisimpleCommHopfAlg (k : Type u) [Field k] :
    SemisimpleCommHopfAlgCat.{u} k :=
  ⟨FiniteTypeCommHopfAlgCat.of k k, trivialSemisimpleCommHopfAlg_property k⟩

/-- Sharpness base case: the trivial group `Spec k` is not strongly isotropic. -/
theorem not_isStronglyIsotropicGroup_trivial (k : Type u) [Field k] :
    ¬ IsStronglyIsotropicGroup k (trivialSemisimpleCommHopfAlg k) := by
  intro hstr
  obtain ⟨I, _, hne, _⟩ :=
    hstr k (1 : HopfTorsorClass k (trivialSemisimpleCommHopfAlg k).obj.obj k)
  apply hne
  let Hk := (trivialSemisimpleCommHopfAlg k).obj.obj
  let H0 := (FiniteTypeCommHopfAlgCat.baseChange (K := k) (trivialSemisimpleCommHopfAlg k).obj).obj
  let ε : Hk →ₐ[k] k := Bialgebra.counitAlgHom k Hk
  have hr_eq : ∀ r : Hk, r = algebraMap k Hk (ε r) := fun r ↦
    (ε.commutes (r : k)).symm
  have hz_eq : ∀ z : H0, z = algebraMap k H0 (Coalgebra.counit (R := k) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c r =>
      have hzr : (c ⊗ₜ[k] r : H0) = algebraMap k H0 (c * ε r) := by
        conv_lhs => rw [hr_eq r]
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_comm, Algebra.TensorProduct.algebraMap_apply]
        rfl
      rw [hzr, Bialgebra.counit_algebraMap]
    | add u v hu hv =>
      rw [map_add, map_add, ← hu, ← hv]
  ext x
  constructor
  · intro hx
    have haug := TauCeti.HopfIdeal.le_augmentation (R := k) (H := H0) I hx
    rw [TauCeti.HopfIdeal.mem_augmentation] at haug
    rw [hz_eq x, haug, map_zero]
    exact (⊥ : HopfIdeal k H0).toIdeal.zero_mem
  · intro hx
    rw [Ideal.mem_bot.mp (TauCeti.HopfIdeal.mem_toIdeal.mp hx)]
    exact I.toIdeal.zero_mem

end StrongIsotropyDefs

/-! ### 2. Chevalley Models, Quotients, Almost-Simplicity, and Dynkin Types -/

section StructureTheory

/-- The canonical split simply connected finite-type coordinate Hopf algebra over `k` of a valid
Dynkin type `t` (`G_sc(t)_k`). -/
@[expose]
noncomputable def chevalleyFiniteTypeHopfAlg (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Type u) [Field k] : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k :=
  TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := k)
    (TauCeti.UniversalEnvelopingAlgebra.kostantToralFiniteTypeCoordinateHopfAlgebra
      (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      (t.scChevalleyDatum ht).representation (t.scChevalleyDatum ht).lattice
      (t.scChevalleyDatum ht).representation_mem_lattice
      (t.scChevalleyDatum ht).isNilpotent_representation_rootGenerator
      (t.scChevalleyDatum ht).basis (t.scChevalleyDatum ht).coordinateWeight)

/-- Base change of a semisimple group to `AlgebraicClosure k` remains semisimple. -/
theorem baseChangeAlgClosureSemisimple {k : Type u} [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) :
    TauCeti.semisimpleCommHopfAlgProperty (AlgebraicClosure k)
      (TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) := by
  rw [TauCeti.semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_eq_augmentation]
  have hsem :=
    (semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation
      k H.obj).mp H.property
  have _ : Algebra.Smooth k H.obj := hsem.1
  refine ⟨Algebra.Smooth.baseChange k H.obj (AlgebraicClosure k), ?_, ?_⟩
  · exact TauCeti.geometricallyConnectedCommHopfAlgProperty.baseChange k (AlgebraicClosure k)
      H.obj.obj hsem.2.1
  · exact hsem.2.2

/-- `Q` is a semisimple quotient group of `H` (`H → Q`), represented contravariantly by a
faithful (injective) morphism `f : Q ⟶ H` of coordinate Hopf algebras whose kernel subgroup
scheme is smooth (equivalently, `H → Q` is a surjective, separable homomorphism). -/
def HasQuotientMorphism (k : Type u) [Field k]
    (H Q : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  ∃ f : Q ⟶ H, Function.Injective f.hom.hom.hom ∧
    Algebra.Smooth k
      (_root_.CommHopfAlgCat.quotient H.obj.obj
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal f.hom.hom))

/-- Characterization of `HasQuotientMorphism`. -/
@[grind =]
theorem hasQuotientMorphism_iff (k : Type u) [Field k]
    (H Q : SemisimpleCommHopfAlgCat.{u} k) :
    HasQuotientMorphism k H Q ↔
      ∃ f : Q ⟶ H, Function.Injective f.hom.hom.hom ∧
        Algebra.Smooth k
          (_root_.CommHopfAlgCat.quotient H.obj.obj
            (TauCeti.CommHopfAlgCat.kernelHopfIdeal f.hom.hom)) :=
  Iff.rfl

/-- Reflexivity of `HasQuotientMorphism` witnessed by the identity morphism. -/
theorem hasQuotientMorphism_refl (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) : HasQuotientMorphism k H H := by
  refine ⟨𝟙 H, Function.injective_id, ?_⟩
  have hker : TauCeti.CommHopfAlgCat.kernelHopfIdeal (𝟙 H : H ⟶ H).hom.hom =
      HopfIdeal.augmentation k H.obj.obj :=
    TauCeti.CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ Function.surjective_id
  rw [hker]
  exact Algebra.Smooth.of_equiv (quotientAugmentationEquiv k H.obj.obj).symm

/-- A semisimple group `H` over `k` is **almost simple** (geometrically almost simple) when it is
nontrivial (`augmentation ≠ ⊥`) and its geometric fiber `H_{k̄}` admits no nontrivial proper
smooth connected normal closed subgroup. -/
@[expose]
def IsAlmostSimpleGroup (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  HopfIdeal.augmentation k H.obj ≠ ⊥ ∧
    ∀ I : HopfIdeal (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj),
      I.IsNormal →
        geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.quotient
            (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) I).obj →
        Algebra.Smooth (AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.quotient
            (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) I) →
        I = ⊥ ∨
          I = HopfIdeal.augmentation (AlgebraicClosure k)
            (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)

/-- The trivial group `Spec k` is not almost simple. -/
theorem not_isAlmostSimpleGroup_trivial (k : Type u) [Field k] :
    ¬ IsAlmostSimpleGroup k (trivialSemisimpleCommHopfAlg k) := by
  rintro ⟨hne, -⟩
  apply hne
  let H0 := (trivialSemisimpleCommHopfAlg k).obj.obj
  have hz_eq (z : H0) : z = algebraMap k H0 (Coalgebra.counit (R := k) z) :=
    (Bialgebra.counit_algebraMap (R := k) (A := H0) (z : k)).symm
  ext x
  constructor
  · intro hx
    rw [TauCeti.HopfIdeal.mem_augmentation] at hx
    rw [hz_eq x, hx, map_zero]
    exact (⊥ : HopfIdeal k H0).toIdeal.zero_mem
  · intro hx
    rw [Ideal.mem_bot.mp (TauCeti.HopfIdeal.mem_toIdeal.mp hx)]
    exact (HopfIdeal.augmentation k H0).toIdeal.zero_mem

/-- `H : SemisimpleCommHopfAlgCat k` has **Dynkin type** `t` when `t.Valid` and its geometric
fiber admits a central isogeny from the split simply connected Chevalley group `G_sc(t)_{k̄}`. -/
@[expose]
def HasDynkinType (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) (t : TauCeti.DynkinType) : Prop :=
  ∃ (ht : t.Valid)
    (φ : (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj).obj ⟶
      (chevalleyFiniteTypeHopfAlg t ht (AlgebraicClosure k)).obj),
    TauCeti.CommHopfAlgCat.IsCentralIsogeny φ

/-- Every `H` with `HasDynkinType k H t` has valid Dynkin type `t.Valid`. -/
theorem HasDynkinType.valid {k : Type u} [Field k] {H : SemisimpleCommHopfAlgCat.{u} k}
    {t : TauCeti.DynkinType} (h : HasDynkinType k H t) : t.Valid :=
  h.1

/-- `H` has **squarefree Type A factors** (hypothesis of Blinstein–Merkurjev / Ofek Theorem 1.4)
when every almost-simple quotient `Q` of `H` of Dynkin type `A_l` satisfies `Squarefree (l + 1)`. -/
@[expose]
def HasSquarefreeTypeAFactors (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  ∀ (Q : SemisimpleCommHopfAlgCat.{u} k),
    HasQuotientMorphism k H Q →
    IsAlmostSimpleGroup k Q →
    ∀ l : ℕ, HasDynkinType k Q (.A l) → Squarefree (l + 1)

/-- The valid Dynkin types for which the split simply connected group `G_sc(t)` is strongly
isotropic according to Tits's theorem: `A_l` (`1 ≤ l`), `B_2` (`≅ C_2`), `C_l` (`3 ≤ l`), and
`D_5`. -/
@[expose]
def IsTitsStronglyIsotropicValidType (t : TauCeti.DynkinType) : Prop :=
  t.Valid ∧ ((∃ n, t = .A n) ∨ t = .B 2 ∨ (∃ n, t = .C n) ∨ t = .D 5)

/-- Any type satisfying `IsTitsStronglyIsotropicValidType` is valid. -/
theorem IsTitsStronglyIsotropicValidType.valid {t : TauCeti.DynkinType}
    (h : IsTitsStronglyIsotropicValidType t) : t.Valid :=
  h.1

@[simp]
theorem isTitsStronglyIsotropicValidType_A (n : ℕ) :
    IsTitsStronglyIsotropicValidType (.A n) ↔ 1 ≤ n := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem isTitsStronglyIsotropicValidType_B (n : ℕ) :
    IsTitsStronglyIsotropicValidType (.B n) ↔ n = 2 := by
  simp only [IsTitsStronglyIsotropicValidType, TauCeti.DynkinType.valid_B, reduceCtorEq,
    exists_false, TauCeti.DynkinType.B.injEq, false_or, or_false]
  omega

@[simp]
theorem isTitsStronglyIsotropicValidType_C (n : ℕ) :
    IsTitsStronglyIsotropicValidType (.C n) ↔ 3 ≤ n := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem isTitsStronglyIsotropicValidType_D (n : ℕ) :
    IsTitsStronglyIsotropicValidType (.D n) ↔ n = 5 := by
  simp only [IsTitsStronglyIsotropicValidType, TauCeti.DynkinType.valid_D, reduceCtorEq,
    exists_false, TauCeti.DynkinType.D.injEq, false_or]
  omega

@[simp]
theorem not_isTitsStronglyIsotropicValidType_E6 :
    ¬ IsTitsStronglyIsotropicValidType .E6 := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem not_isTitsStronglyIsotropicValidType_E7 :
    ¬ IsTitsStronglyIsotropicValidType .E7 := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem not_isTitsStronglyIsotropicValidType_E8 :
    ¬ IsTitsStronglyIsotropicValidType .E8 := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem not_isTitsStronglyIsotropicValidType_F4 :
    ¬ IsTitsStronglyIsotropicValidType .F4 := by
  simp [IsTitsStronglyIsotropicValidType]

@[simp]
theorem not_isTitsStronglyIsotropicValidType_G2 :
    ¬ IsTitsStronglyIsotropicValidType .G2 := by
  simp [IsTitsStronglyIsotropicValidType]

end StructureTheory

/-! ### 3. Concrete KMRT / Quadratic-Form Criteria and Classical Group Identifications -/

section ConcreteCriteria

open TauCeti.Algebra PaperLib.Algebra

attribute [local instance] starRingOfComm
local instance instTrivialStarConcrete {R : Type*} [CommSemiring R] : TrivialStar R := ⟨fun _ ↦ rfl⟩

/-- Brauer class of a finite-dimensional central simple `K`-algebra `A`. -/
@[expose]
noncomputable def brauerClass (K A : Type u) [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] : BrauerGroup.{u, u} K :=
  TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A)

/-- Concrete KMRT strong-isotropy criterion for `SL_n(D)/μ_d`: over every field extension
`K / k`, every central simple `K`-algebra `A` of degree `n * deg k D` whose Brauer difference
`[A] - [D_K]` is `d`-torsion satisfies
`index K A ≠ gcd (index K A) (index (baseChange k K [D])) * n`. -/
@[expose]
def IsGLnDModMuDStronglyIsotropic (k D : Type u) [Field k] [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (n d : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (A : Type u) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A],
    deg K A = n * deg k D →
    (brauerClass K A * (TauCeti.BrauerGroup.baseChange k K (brauerClass k D))⁻¹) ^ d = 1 →
    TauCeti.Algebra.index K A ≠
      Nat.gcd (TauCeti.Algebra.index K A)
        (PaperLib.BrauerGroup.index (TauCeti.BrauerGroup.baseChange k K (brauerClass k D))) * n

/-- Concrete KMRT strong-isotropy criterion for outer Type A groups associated to a quadratic
extension `E / k` with nontrivial automorphism `ι`, an `E`-central simple algebra `B` with
`E / k`-unitary involution, and central quotient order `d`. -/
@[expose]
def IsOuterTypeAStronglyIsotropic (k E B : Type u) [Field k] [Field E] [Algebra k E]
    (ι : E ≃ₐ[k] E) [Ring B] [Algebra k B] [Algebra E B]
    [Algebra.IsCentral E B] [IsSimpleRing B] [FiniteDimensional E B] [StarRing B]
    (d : ℕ) : Prop :=
  IsUnitaryInvolution k E ι B ∧
    (∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra K L]
        (e : (K ⊗[k] E) ≃ₐ[K] L) (A : Type u) [Ring A] [Algebra K A] [Algebra L A]
        [IsScalarTower K L A] [Algebra.IsCentral L A] [IsSimpleRing A] [FiniteDimensional L A]
        [StarRing A],
        let ιL : L ≃ₐ[K] L :=
          e.symm.trans ((AlgEquiv.ofRingEquiv
            (f := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) ι).toRingEquiv)
            (fun c ↦ by simp)).trans e)
        IsUnitaryInvolution K L ιL A →
        deg L A = deg E B →
        (let _ : Algebra E L := (e.toAlgHom.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E)).toRingHom).toAlgebra
        (brauerClass L A * (TauCeti.BrauerGroup.baseChange E L (brauerClass E B))⁻¹) ^ d = 1) →
        ∃ r ∈ involutionIndex L A, 0 < r) ∧
      (∀ (K : Type u) [Field K] [Algebra k K] (φ : E →ₐ[k] K) (A : Type u) [Ring A]
        [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A],
        deg K A = deg E B →
        (let _ : Algebra E K := φ.toRingHom.toAlgebra
        (brauerClass K A * (TauCeti.BrauerGroup.baseChange E K (brauerClass E B))⁻¹) ^ d = 1) →
        index K A < deg K A)

/-- Concrete KMRT strong-isotropy criterion for adjoint Type C (`PGSp_{2n}`): over every `K / k`,
every central simple `K`-algebra of degree `2n` with symplectic involution is isotropic. -/
@[expose]
def IsPGSpStronglyIsotropic (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (A : Type u) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [StarRing A] [StarModule K A],
    deg K A = 2 * n → IsSymplecticInvolution K A → ∃ r ∈ involutionIndex K A, 0 < r

/-- Concrete KMRT strong-isotropy criterion for simply connected Type C (`Sp(A, σ)`): over every
`K / k`, every symplectic involution on `K ⊗[k] A` is isotropic. -/
@[expose]
def IsSpAStronglyIsotropic (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [StarRing A] [StarModule k A] : Prop :=
  IsSymplecticInvolution k A ∧
    ∀ (K : Type u) [Field K] [Algebra k K] [StarRing (K ⊗[k] A)] [StarModule K (K ⊗[k] A)],
      IsSymplecticInvolution K (K ⊗[k] A) → ∃ r ∈ involutionIndex K (K ⊗[k] A), 0 < r

/-- Concrete quadratic-form strong-isotropy criterion for `SO_{2n}`: every `2n`-dimensional
regular quadratic form over `K / k` with trivial signed discriminant is isotropic. -/
@[expose]
def IsSOEvenStronglyIsotropic (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Invertible (2 : K)] (q : RegularFormClass K),
    q.rank = 2 * n → q.signedDiscr = 0 → ¬ q.Anisotropic

/-- Concrete quadratic-form strong-isotropy criterion for `SO_{10}`: every `10`-dimensional
regular quadratic form over `K / k` with trivial signed discriminant is isotropic. -/
@[expose]
def IsSO10StronglyIsotropic (k : Type u) [Field k] : Prop :=
  IsSOEvenStronglyIsotropic k 5

/-- Sharpness counterexample: whenever `k` supports a nontrivial quaternion class, `SO_{10}` is
not strongly isotropic over `k` (under standard Lean axioms via `TauCeti.RegularFormClass`). -/
theorem not_isSO10StronglyIsotropic_of_quaternionClass_ne_one {k : Type u} [Field k]
    [Invertible (2 : k)] {a b : kˣ} (hq : BrauerGroup.quaternionClass a b ≠ 1) :
    ¬ IsSO10StronglyIsotropic k := by
  intro hso
  obtain ⟨L, _, _, _, q, hani, hrk, hdisc, _⟩ :=
    PaperLib.RegularFormClass.exists_anisotropic_rank_ten_cliffordInvariant_quaternion hq
  exact hso L q hrk hdisc hani

/-- Concrete quadratic-form strong-isotropy criterion for `Spin(q)`: every form `q'` over `K / k`
with the same rank, signed discriminant, and Clifford invariant as `q_K` is isotropic. -/
@[expose]
def IsSpinQStronglyIsotropic (k : Type u) [Field k] [Invertible (2 : k)]
    (q : RegularFormClass k) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Invertible (2 : K)] (q' : RegularFormClass K),
    q'.rank = q.rank →
    q'.signedDiscr = (q.baseChange K).signedDiscr →
    q'.cliffordInvariant = (q.baseChange K).cliffordInvariant →
    ¬ q'.Anisotropic

/-- A field extension `Z₁ / k` realizes the quadratic Clifford center of signed discriminant
`δ : kˣ` if either `δ` is a square in `k` and `Z₁ ≃ₐ[k] k`, or `δ` is non-square and
`Z₁ ≃ₐ[k] QuadraticAlgebra k δ 0`. -/
@[expose]
def IsQuadraticCliffordCenter (k : Type u) [Field k] (δ : kˣ)
    (Z₁ : Type u) [Field Z₁] [Algebra k Z₁] : Prop :=
  (IsSquare (δ : k) ∧ Nonempty (Z₁ ≃ₐ[k] k)) ∨
    ∃ hδ : ¬ IsSquare (δ : k),
      let _ : Fact (∀ r : k, r ^ 2 ≠ (δ : k) + 0 * r) :=
        ⟨fun r hr ↦ hδ ⟨r, by simpa [_root_.sq] using hr.symm⟩⟩
      Nonempty (Z₁ ≃ₐ[k] QuadraticAlgebra k (δ : k) 0)

/-- A nondegenerate quadratic form `Q` over a field extension `K / k` obstructs strong isotropy of
`H` in rank `2n` if every anisotropic `2n`-dimensional regular form `q'` over an extension `L / K`
with the same signed discriminant and Clifford invariant as `Q_L` forces
`¬ IsStronglyIsotropicGroup k H`. -/
@[expose]
def ObstructsSpinEvenStrongIsotropy {k K : Type u} [Field k] [Field K]
    [Invertible (2 : K)] (n : ℕ) (H : SemisimpleCommHopfAlgCat.{u} k)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Invertible (2 : L)] (q' : RegularFormClass L),
    q'.rank = 2 * n →
    q'.signedDiscr = ((formClass Q hQ).baseChange L).signedDiscr →
    q'.cliffordInvariant = ((formClass Q hQ).baseChange L).cliffordInvariant →
    q'.Anisotropic → ¬ IsStronglyIsotropicGroup k H

/-- `H` admits a non-split even Clifford obstruction in rank `2n` if some field extension `K / k`
(`char K ≠ 2`) carries a nondegenerate `2n`-dimensional quadratic form `Q` whose even Clifford
algebra is not split as `M_{2^(n-1)}(K) × M_{2^(n-1)}(K)` and which satisfies
`ObstructsSpinEvenStrongIsotropy n`. -/
@[expose]
def HasNonSplitEvenCliffordObstruction (k : Type u) [Field k] (n : ℕ)
    (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Invertible (2 : K))
    (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate),
    Module.finrank K V = 2 * n ∧
    ¬ Nonempty (CliffordAlgebra.even Q ≃ₐ[K]
      Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) K ×
        Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) K) ∧
    ObstructsSpinEvenStrongIsotropy n H Q hQ

/-- Over every splitting field `K / k` (`char K ≠ 2`) of `A`, there exists a nondegenerate
`2n`-dimensional quadratic form `Q` with signed discriminant `[δ_K]` satisfying
`ObstructsSpinEvenStrongIsotropy n` whose Clifford invariant splits over the center of
`CliffordAlgebra.even Q` whenever `brauerClass Z₁ C₁ = 1`. -/
@[expose]
def HasSplittingFieldEvenAdjointObstruction (k : Type u) [Field k] (n : ℕ)
    (H : SemisimpleCommHopfAlgCat.{u} k) (A : Type u) [Ring A] [Algebra k A] (δ : kˣ)
    (Z₁ : Type u) [Field Z₁] (C₁ : Type u) [Ring C₁] [Algebra Z₁ C₁] [Algebra.IsCentral Z₁ C₁]
    [IsSimpleRing C₁] [FiniteDimensional Z₁ C₁] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Invertible (2 : K)],
    IsSplittingField k A K →
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (Q : QuadraticForm K V) (hQ : Q.Nondegenerate),
      Module.finrank K V = 2 * n ∧
      (formClass Q hQ).signedDiscr =
        squareClass (Units.map (algebraMap k K).toMonoidHom δ) ∧
      (brauerClass Z₁ C₁ = 1 →
        ∀ (Z_C : Type u) [Field Z_C] [Algebra K Z_C],
          Nonempty (Z_C ≃ₐ[K] Subalgebra.center K (CliffordAlgebra.even Q)) →
          TauCeti.BrauerGroup.baseChange K Z_C (formClass Q hQ).cliffordInvariant = 1) ∧
      ObstructsSpinEvenStrongIsotropy n H Q hQ

/-- `(δ, Z₁, C₁)` is the KMRT signed-discriminant and Clifford-algebra datum of a degree-`2n`
(odd `n`) central simple `k`-algebra `A` with orthogonal involution `σ`: `Z₁` is the quadratic
Clifford center of `δ`, `deg Z₁ C₁ = 2 ^ (n - 1)`, `[C₁] ^ 2 = [A_{Z₁}]` (KMRT Thm. 9.12 for odd
`n`), and every splitting `(K ⊗[k] A, σ_K) ≃⋆ₐ[K] (M_{2n}(K), ad_h)` (`char K ≠ 2`) matches signed
discriminant `δ_K` and even Clifford algebra `(K ⊗[k] C₁) × (K ⊗[k] C₁)ᵐᵒᵖ` (if `IsSquare δ`) or
`K ⊗[k] C₁` (otherwise). -/
@[expose]
def IsOddSpinCliffordDataOf (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [Algebra.IsCentral k A] [IsSimpleRing A] [FiniteDimensional k A]
    [StarRing A] [StarModule k A] (n : ℕ) (δ : kˣ) (Z₁ : Type u) [Field Z₁] [Algebra k Z₁]
    (C₁ : Type u) [Ring C₁] [Algebra k C₁] [Algebra Z₁ C₁]
    [Algebra.IsCentral Z₁ C₁] [IsSimpleRing C₁] [FiniteDimensional Z₁ C₁] : Prop :=
  IsScalarTower k Z₁ C₁ ∧
    IsOrthogonalInvolution k A ∧
    deg k A = 2 * n ∧
    IsQuadraticCliffordCenter k δ Z₁ ∧
    deg Z₁ C₁ = 2 ^ (n - 1) ∧
    brauerClass Z₁ C₁ ^ 2 = TauCeti.BrauerGroup.baseChange k Z₁ (brauerClass k A) ∧
    ∀ (K : Type u) [Field K] [Algebra k K] [Invertible (2 : K)] (h : Fin (2 * n) → Kˣ),
      let instKA : StarRing (K ⊗[k] A) := baseChangeStarRing k K A
      let instMat : StarRing (Matrix (Fin (2 * n)) (Fin (2 * n)) K) :=
        PaperLib.Matrix.hermitianDiagStarRing h fun _ ↦ rfl
      Nonempty (@StarAlgEquiv K (K ⊗[k] A) (Matrix (Fin (2 * n)) (Fin (2 * n)) K)
          _ _ _ _ _ _ instKA.toStar instMat.toStar) →
        RegularFormClass.signedDiscr (Quotient.mk (regularFormSetoid K) ⟨2 * n, h⟩) =
          squareClass (Units.map (algebraMap k K).toMonoidHom δ) ∧
        (IsSquare (δ : k) →
          Nonempty (((K ⊗[k] C₁) × (K ⊗[k] C₁)ᵐᵒᵖ) ≃ₐ[K]
            CliffordAlgebra.even
              (QuadraticMap.weightedSumSquares K (fun i : Fin (2 * n) ↦ (h i : K))))) ∧
        (¬ IsSquare (δ : k) →
          Nonempty ((K ⊗[k] C₁) ≃ₐ[K]
            CliffordAlgebra.even
              (QuadraticMap.weightedSumSquares K (fun i : Fin (2 * n) ↦ (h i : K)))))

/-- `H` is isomorphic in `SemisimpleCommHopfAlgCat k` to the split symplectic group `Sp_{2n}`. -/
@[expose]
def IsSplitSymplecticGroup (k : Type u) [Field k] (H : SemisimpleCommHopfAlgCat.{u} k)
    (n : ℕ) : Prop :=
  Nonempty (H ≅ ⟨TauCeti.Symplectic.finiteTypeCoordinateHopfAlgebra k n,
    TauCeti.Symplectic.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n⟩)

/-- Finite-type coordinate Hopf algebra of `SO(p)` for a diagonal regular quadratic-form
presentation `p` over `k`. -/
@[expose]
noncomputable def soCoordinateHopfAlgebra (k : Type u) [Field k] (p : RegularFormPresentation k) :
    FiniteTypeCommHopfAlgCat.{u, u} k :=
  FiniteTypeCommHopfAlgCat.quotient
    (⟨GeneralLinear.coordinateHopfAlgebra k p.1,
      inferInstanceAs (Algebra.FiniteType k (GeneralLinear.coordinateHopfAlgebra k p.1))⟩ :
      FiniteTypeCommHopfAlgCat k)
    (TauCeti.ConstantForm.definingHopfIdeal k p.1 (Matrix.diagonal fun i ↦ (p.2 i : k)) ⊔
      TauCeti.SpecialLinear.definingHopfIdeal k p.1)

/-- `H` is the spin group `Spin(q)` of a regular quadratic form `q : RegularFormClass k` when `H`
is simply connected and admits a central isogeny onto `SO(p)` for a presentation `p` of `q`. -/
@[expose]
def IsSpinGroupOf (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) (q : RegularFormClass k) : Prop :=
  simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
    ∃ (p : RegularFormPresentation k) (φ : (soCoordinateHopfAlgebra k p).obj ⟶ H.obj.obj),
      Quotient.mk (regularFormSetoid k) p = q ∧ TauCeti.CommHopfAlgCat.IsCentralIsogeny φ

/-- `H` is the inner Type A quotient group `SL_n(D)/μ_d` over `k` when `d ∣ n * deg k D` and `H`
is centrally isogenous under a simply connected group `H_sc` of Type `A_{n * deg D - 1}` whose
kernel has rank `d` and whose functor of field-extension points is naturally isomorphic to
`reducedNormOneSubgroup K (K ⊗[k] Matrix (Fin n) (Fin n) D)`. -/
@[expose]
def IsSLnDModMuDGroup (k D : Type u) [Field k] [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D]
    (H : SemisimpleCommHopfAlgCat.{u} k) (n d : ℕ) [NeZero n] : Prop :=
  2 ≤ n * deg k D ∧ 1 ≤ d ∧ d ∣ n * deg k D ∧
    ∃ (H_sc : SemisimpleCommHopfAlgCat.{u} k) (φ : H.obj.obj ⟶ H_sc.obj.obj),
      simplyConnectedSemisimpleCommHopfAlgProperty k H_sc ∧
      HasDynkinType k H_sc (.A (n * deg k D - 1)) ∧
      TauCeti.CommHopfAlgCat.IsCentralIsogeny φ ∧
      Module.finrank k
        (H_sc.obj.obj ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ).toIdeal) = d ∧
      (have _ : Algebra.IsCentral k (Matrix (Fin n) (Fin n) D) :=
          Algebra.IsCentral.matrix k D (Fin n)
        have _ : IsSimpleRing (Matrix (Fin n) (Fin n) D) := inferInstance
        ∃ pt : ∀ (K : Type u) [Field K] [Algebra k K],
            WithConv (H_sc.obj.obj →ₐ[k] K) ≃*
              reducedNormOneSubgroup K (K ⊗[k] Matrix (Fin n) (Fin n) D),
          ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
            (σ : K →ₐ[k] L) (g : WithConv (H_sc.obj.obj →ₐ[k] K)),
            let _ : Algebra K L := σ.toRingHom.toAlgebra
            let _ : IsScalarTower k K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
            pt L (mapPoint σ g) =
              reducedNormOneSubgroupCongr
                (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k K
                  (Matrix (Fin n) (Fin n) D) L)
                (reducedNormOneSubgroupBaseChange K
                  (K ⊗[k] Matrix (Fin n) (Fin n) D) L (pt K g)))

/-- The finite product `∏ j : Fin r, SL_{n j}` as a semisimple commutative Hopf algebra over `k`,
built recursively from `trivialSemisimpleCommHopfAlg k` and
`FiniteTypeCommHopfAlgCat.tensorProduct`. -/
@[expose]
noncomputable def slProdSemisimpleHopfAlg (k : Type u) [Field k] :
    {r : ℕ} → (Fin r → ℕ) → SemisimpleCommHopfAlgCat.{u} k
  | 0, _ => trivialSemisimpleCommHopfAlg k
  | _ + 1, n =>
      let head := TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra k (n 0)
      let tail := slProdSemisimpleHopfAlg k (Fin.tail n)
      ⟨FiniteTypeCommHopfAlgCat.tensorProduct head tail.obj,
        TauCeti.semisimpleCommHopfAlgProperty.tensorProduct head tail.obj
          (TauCeti.SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k
            (n 0))
          tail.property⟩

/-- Functor-of-points multiplicative equivalence identifying `A`-points of
`slProdSemisimpleHopfAlg k n` with `∀ j : Fin r, Matrix.SpecialLinearGroup (Fin (n j)) A`. -/
noncomputable def slProdPointsMulEquiv (k : Type u) [Field k] (A : Type u)
    [CommRing A] [Algebra k A] :
    {r : ℕ} → (n : Fin r → ℕ) →
      WithConv ((slProdSemisimpleHopfAlg k n).obj.obj →ₐ[k] A) ≃*
        ∀ j : Fin r, Matrix.SpecialLinearGroup (Fin (n j)) A
  | 0, _ =>
      (TauCeti.TrivialGroup.pointsMulEquiv (R := k) (A := A)).trans MulEquiv.ofUnique
  | _ + 1, n =>
      let head := TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra k (n 0)
      let tail := slProdSemisimpleHopfAlg k (Fin.tail n)
      let eProd :
          WithConv ((FiniteTypeCommHopfAlgCat.tensorProduct head tail.obj).obj →ₐ[k] A) ≃*
            WithConv (head.obj →ₐ[k] A) × WithConv (tail.obj.obj →ₐ[k] A) :=
        FiniteTypeCommHopfAlgCat.pointsMulEquiv (CommAlgCat.of k A) head tail.obj
      let eIso : head.obj ≅ TauCeti.SpecialLinear.coordinateHopfAlgebra k (n 0) :=
        eqToIso (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k (n 0))
      let eHeadPts : WithConv (head.obj →ₐ[k] A) ≃*
          WithConv (TauCeti.SpecialLinear.coordinateHopfAlgebra k (n 0) →ₐ[k] A) :=
        { toFun :=
            ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.inv).app (CommAlgCat.of k A)).hom
          invFun :=
            ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.hom).app (CommAlgCat.of k A)).hom
          left_inv := fun p ↦ by
            change ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.hom).app (CommAlgCat.of k A))
                (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.inv).app
                  (CommAlgCat.of k A)) p) = p
            rw [← _root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, eIso.hom_inv_id,
              _root_.CommHopfAlgCat.Hom.mapPointsFunctor_id]
            rfl
          right_inv := fun p ↦ by
            change ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.inv).app (CommAlgCat.of k A))
                (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.hom).app
                  (CommAlgCat.of k A)) p) = p
            rw [← _root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, eIso.inv_hom_id,
              _root_.CommHopfAlgCat.Hom.mapPointsFunctor_id]
            rfl
          map_mul' := fun p q ↦ map_mul
            ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor eIso.inv).app (CommAlgCat.of k A)).hom
            p q }
      let eHead : WithConv (head.obj →ₐ[k] A) ≃* Matrix.SpecialLinearGroup (Fin (n 0)) A :=
        eHeadPts.trans (TauCeti.SpecialLinear.pointsMulEquiv (R := k) (A := A) (n 0))
      let eTail : WithConv (tail.obj.obj →ₐ[k] A) ≃*
          ∀ i, Matrix.SpecialLinearGroup (Fin (Fin.tail n i)) A :=
        slProdPointsMulEquiv k A (Fin.tail n)
      let eFin : Matrix.SpecialLinearGroup (Fin (n 0)) A ×
          (∀ i, Matrix.SpecialLinearGroup (Fin (Fin.tail n i)) A) ≃*
          ∀ j, Matrix.SpecialLinearGroup (Fin (n j)) A :=
        { toFun := fun p ↦ Fin.cases p.1 p.2
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl))
          map_mul' := fun _ _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl)) }
      eProd.trans ((eHead.prodCongr eTail).trans eFin)

/-- `H` is the central quotient `(∏ j, SL_{n j}) / ker(M)` of a finite product of split special
linear groups by the diagonalizable central subgroup cut out by a character submodule `M ≤ ℤ^r`
with `∀ j, 0 < n j`. -/
@[expose]
def IsSLProdQuotientGroup (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) {r : ℕ} (n : Fin r → ℕ)
    (M : Submodule ℤ (Fin r → ℤ)) : Prop :=
  (∀ j, 0 < n j) ∧
    ∃ φ : H.obj.obj ⟶ (slProdSemisimpleHopfAlg k n).obj.obj,
      TauCeti.CommHopfAlgCat.IsCentralIsogeny φ ∧
        ∀ (A : Type u) [CommRing A] [Algebra k A]
          (p : WithConv ((slProdSemisimpleHopfAlg k n).obj.obj →ₐ[k] A)),
          (∀ x ∈ (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ).toIdeal, p.ofConv x = 0) ↔
            ∃ ζ : ∀ j : Fin r, rootsOfUnity (n j) A,
              (∀ j : Fin r,
                slProdPointsMulEquiv k A n p j =
                  TauCeti.SpecialLinear.rootsOfUnityScalarSL (n j) (ζ j)) ∧
                ∀ m ∈ M, ∏ j : Fin r, (ζ j : Aˣ) ^ m j = 1

/-- Base case (`r = 0`): `trivialSemisimpleCommHopfAlg k` realizes the empty-product quotient
`IsSLProdQuotientGroup` for every `n : Fin 0 → ℕ` and `M : Submodule ℤ (Fin 0 → ℤ)`. -/
theorem isSLProdQuotientGroup_zero (k : Type u) [Field k]
    (n : Fin 0 → ℕ) (M : Submodule ℤ (Fin 0 → ℤ)) :
    IsSLProdQuotientGroup k (trivialSemisimpleCommHopfAlg k) n M := by
  let H0 := (trivialSemisimpleCommHopfAlg k).obj.obj
  let φ : H0 ⟶ (slProdSemisimpleHopfAlg k n).obj.obj := 𝟙 H0
  refine ⟨fun j ↦ Fin.elim0 j, φ, TauCeti.CommHopfAlgCat.isCentralIsogeny_id H0, fun A _ _ p ↦ ?_⟩
  constructor
  · intro _
    exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun _ _ ↦ by simp⟩
  · intro _ x hx
    have hker : TauCeti.CommHopfAlgCat.kernelHopfIdeal φ = HopfIdeal.augmentation k H0 :=
      TauCeti.CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ Function.surjective_id
    rw [hker] at hx
    have haug : Coalgebra.counit (R := k) (x : H0) = 0 :=
      (TauCeti.HopfIdeal.mem_augmentation (R := k) (H := H0)).mp
        (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
    have hx_eq : (x : H0) = algebraMap k H0 (Coalgebra.counit (R := k) (x : H0)) :=
      (Bialgebra.counit_algebraMap (R := k) (A := H0) (x : k)).symm
    have hpx : p.ofConv x = p.ofConv (algebraMap k H0 (Coalgebra.counit (R := k) (x : H0))) :=
      congrArg p.ofConv hx_eq
    exact hpx.trans (by rw [haug, map_zero]; exact map_zero p.ofConv)

end ConcreteCriteria

end PaperLib.AlgebraicGeometry
