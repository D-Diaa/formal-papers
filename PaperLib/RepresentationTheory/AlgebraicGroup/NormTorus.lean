module

public import PaperLib.Algebra.DualNumber.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Norm-One Group Schemes, Quadratic Cayley–Hilbert 90 Parametrization, and Jet Norm Kernels

Let `k` be a commutative ring and `k'` a commutative `k`-algebra that is free and finitely
generated as a `k`-module of rank `d = Module.finrank k k'`. Building on
`TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic`, this module promotes `TauCeti.NormTorus.normHom`
to a `k`-bialgebra morphism, constructs the norm-one affine group scheme `R^{(1)}_{k'/k} 𝔾ₘ` and
its functor-of-points isomorphism, and develops the quadratic Cayley stereographic parametrization,
quadratic Hilbert's Theorem 90, hyperbolic splitting, and dual-number jet norm kernel decomposition.

## Main definitions

* `PaperLib.NormTorus.normCoordHom`, `PaperLib.NormTorus.normBialgHom`: `CommHopfAlgCat` morphism
  and `k`-bialgebra homomorphism enhancing `TauCeti.NormTorus.normHom`.
* `PaperLib.NormTorus.normOneHopfIdeal`, `PaperLib.NormTorus.normOneCoordHopfAlgebra`,
  `PaperLib.NormTorus.normOneGroupScheme`, `PaperLib.NormTorus.normOneGroupSchemeι`: kernel Hopf
  ideal, coordinate Hopf algebra, and closed subgroup scheme representing `R^{(1)}_{k'/k} 𝔾ₘ`.
* `PaperLib.NormTorus.normOnePointsMulEquiv`: natural group isomorphism
  `WithConv (normOneCoordHopfAlgebra k k' →ₐ[k] R) ≃* normOne k k' R`.
* `PaperLib.NormTorus.quadraticNormOne`, `PaperLib.NormTorus.quadraticTensorAlgEquiv`,
  `PaperLib.NormTorus.normOneQuadraticMulEquiv`: scalar extension and norm-one unit group for
  `QuadraticAlgebra k d 0`.
* `PaperLib.NormTorus.cayleyElem`, `PaperLib.NormTorus.cayleyUnit`,
  `PaperLib.NormTorus.cayleyParamEquiv`: stereographic Cayley elements, units, and birational chart
  bijection when `IsUnit (2 : R)`.
* `PaperLib.NormTorus.hyperbolicSplitMulEquiv`: hyperbolic splitting
  `quadraticNormOne (c ^ 2) ≃* Rˣ`.
* `PaperLib.NormTorus.dualNumberTensorAlgEquiv`, `PaperLib.NormTorus.normOneDualNumberMulEquiv`,
  `PaperLib.NormTorus.unipotentEmbed`: dual-number scalar extension, norm-kernel decomposition, and
  unipotent additive embedding.

## Main results

* `PaperLib.NormTorus.normBialgHom_toAlgHom`,
  `PaperLib.NormTorus.pointsMulEquiv_comp_normBialgHom`,
  `PaperLib.NormTorus.isPullback_normOneGroupScheme`,
  `PaperLib.NormTorus.normOnePointsMulEquiv_mapValue`: bialgebra compatibility, pullback kernel
  property, and functoriality of `R^{(1)}_{k'/k} 𝔾ₘ`.
* `PaperLib.NormTorus.comap_unitsMap_includeRight_normOne`,
  `PaperLib.NormTorus.preimage_unitsMap_includeRight_normOne`: diagonal preimage
  `rootsOfUnity d R`.
* `PaperLib.NormTorus.coe_norm_quadraticAlgebra`, `PaperLib.NormTorus.norm_cayleyElem`,
  `PaperLib.NormTorus.one_sub_mul_sq_mul_one_add_re`,
  `PaperLib.NormTorus.cayleyElem_im_mul_inv`: quadratic norm compatibility and Cayley identities.
* `PaperLib.NormTorus.quadratic_hilbert90`, `PaperLib.NormTorus.norm_neg_one_quadratic_zero`,
  `PaperLib.NormTorus.not_exists_star_mul_inv_eq_neg_one`: quadratic Hilbert's Theorem 90 and its
  sharp failure at `d = 0`.
* `PaperLib.NormTorus.coe_norm_dualNumber`, `PaperLib.NormTorus.norm_dualNumber_comp_units`,
  `PaperLib.NormTorus.unipotentEmbed_injective`,
  `PaperLib.NormTorus.unipotentEmbed_rat_zpow_eq_one_iff`,
  `PaperLib.NormTorus.card_rootsOfUnity_two_rat`: dual-number norm formula and infinite-order
  unipotent witness over `ℚ`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag, 1979.
  DOI: 10.1007/978-1-4612-6217-6.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017.
  DOI: 10.1017/9781316711736.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Springer-Verlag, 1991.
  DOI: 10.1007/978-1-4612-0941-6.
-/

public section

open CategoryTheory CategoryTheory.Limits WithConv QuadraticAlgebra DualNumber TrivSqZeroExt
open scoped LaurentPolynomial TensorProduct

namespace PaperLib.NormTorus
open TauCeti TauCeti.NormTorus

universe u w w'

/-! ### 1. Weil-restricted norm bialgebra morphism and representability of `R^{(1)}_{k'/k} 𝔾ₘ` -/

section NormScheme
variable (k k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
  [Module.Free k k'] [Module.Finite k k']

private noncomputable def normPointsNatTrans :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := Algebra.WeilRestriction k k' k'[T;T⁻¹]) ⟶
      HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := k[T;T⁻¹]) where
  app A := GrpCat.ofHom <|
    ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm.toMonoidHom.comp
      ((norm k k' A).comp
        (Algebra.WeilRestriction.multiplicativeGroupPoints k k' A).toMonoidHom))
  naturality {A B} φ := by
    apply GrpCat.ext; intro (f : WithConv (Algebra.WeilRestriction k k' k'[T;T⁻¹] →ₐ[k] A))
    apply (MultiplicativeGroup.pointsMulEquiv (R := k) (A := B)).injective
    change MultiplicativeGroup.pointsMulEquiv (R := k) (A := B)
        ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := B)).symm
          (norm k k' B (Algebra.WeilRestriction.multiplicativeGroupPoints k k' B
            (AlgHom.mapValue (H := Algebra.WeilRestriction k k' k'[T;T⁻¹]) φ.hom f)))) =
      MultiplicativeGroup.pointsMulEquiv (R := k) (A := B)
        (AlgHom.mapValue (H := k[T;T⁻¹]) φ.hom
          ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm
            (norm k k' A (Algebra.WeilRestriction.multiplicativeGroupPoints k k' A f))))
    rw [MultiplicativeGroup.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, AlgHom.mapValue_apply,
      Algebra.WeilRestriction.multiplicativeGroupPoints_naturality, norm_unitsMap_lTensor]

/-- Bundled morphism of commutative Hopf `k`-algebras classifying `Res_{k'/k} 𝔾ₘ → 𝔾ₘ`. -/
noncomputable def normCoordHom :
    _root_.CommHopfAlgCat.of k k[T;T⁻¹] ⟶
      _root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹]) :=
  CommHopfAlgCat.homOfPointsMap (normPointsNatTrans k k')

/-- The coordinate map `TauCeti.NormTorus.normHom k k'` promoted to a `k`-bialgebra homomorphism
`k[T;T⁻¹] →ₐc[k] Algebra.WeilRestriction k k' k'[T;T⁻¹]`. -/
noncomputable def normBialgHom :
    k[T;T⁻¹] →ₐc[k] Algebra.WeilRestriction k k' k'[T;T⁻¹] := (normCoordHom k k').hom

/-- Structural definition of `normBialgHom` as the bialgebra morphism underlying `normCoordHom`. -/
theorem normBialgHom_def : normBialgHom k k' = (normCoordHom k k').hom := by rfl

/-- The `k`-algebra homomorphism underlying `normBialgHom k k'` equals `normHom k k'`. -/
@[simp, grind =] theorem normBialgHom_toAlgHom : (normBialgHom k k').toAlgHom = normHom k k' := by
  let W := Algebra.WeilRestriction k k' k'[T;T⁻¹]
  let idPt : WithConv (W →ₐ[k] W) := toConv (AlgHom.id k W)
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k W) (K := _root_.CommHopfAlgCat.of k k[T;T⁻¹])
    (normPointsNatTrans k k')
  have h1 := congrArg (fun α ↦ α.app (CommAlgCat.of k W)
    (idPt : HopfAlgebra.points (R := k) (H := _root_.CommHopfAlgCat.of k W)
      (CommAlgCat.of k W))) h
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv, AlgHom.id_comp] at h1
  have h2 : toConv (normBialgHom k k').toAlgHom =
      (MultiplicativeGroup.pointsMulEquiv (R := k) (A := W)).symm
        (norm k k' W (Algebra.WeilRestriction.multiplicativeGroupPoints k k' W idPt)) := h1
  have h3 : toConv (normHom k k') =
      (MultiplicativeGroup.pointsMulEquiv (R := k) (A := W)).symm
        (norm k k' W (Algebra.WeilRestriction.multiplicativeGroupPoints k k' W idPt)) := by
    apply (MultiplicativeGroup.pointsMulEquiv (R := k) (A := W)).injective
    rw [MulEquiv.apply_symm_apply]
    have hp := pointsMulEquiv_comp_normHom idPt; rwa [ofConv_toConv, AlgHom.id_comp] at hp
  exact WithConv.toConv_injective (h2.trans h3.symm)

/-- Pointwise evaluation of `normBialgHom k k'` agrees with `normHom k k'`. -/
@[simp, grind =] theorem normBialgHom_apply (p : k[T;T⁻¹]) : normBialgHom k k' p = normHom k k' p :=
  DFunLike.congr_fun (normBialgHom_toAlgHom k k') p

/-- Precomposition of `R`-points with `normBialgHom k k'` transports across the evaluation
isomorphisms on `Res_{k'/k} 𝔾ₘ` and `𝔾ₘ` to `norm k k' R`. -/
theorem pointsMulEquiv_comp_normBialgHom {R : Type w} [CommRing R] [Algebra k R]
    (f : WithConv (Algebra.WeilRestriction k k' k'[T;T⁻¹] →ₐ[k] R)) :
    MultiplicativeGroup.pointsMulEquiv (toConv (f.ofConv.comp (normBialgHom k k').toAlgHom)) =
      norm k k' R (Algebra.WeilRestriction.multiplicativeGroupPoints k k' R f) := by
  rw [normBialgHom_toAlgHom, pointsMulEquiv_comp_normHom]

/-- Kernel Hopf ideal in `WeilRestriction k k' k'[T;T⁻¹]` cutting out `R^{(1)}_{k'/k} 𝔾ₘ`. -/
noncomputable def normOneHopfIdeal :
    HopfIdeal k (_root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹])) :=
  CommHopfAlgCat.kernelHopfIdeal (normCoordHom k k')

/-- Defining identity of `normOneHopfIdeal` as `CommHopfAlgCat.kernelHopfIdeal`. -/
theorem normOneHopfIdeal_def :
    normOneHopfIdeal k k' = CommHopfAlgCat.kernelHopfIdeal (normCoordHom k k') := by rfl

/-- Quotient commutative Hopf `k`-algebra representing `R^{(1)}_{k'/k} 𝔾ₘ`. -/
noncomputable abbrev normOneCoordHopfAlgebra : _root_.CommHopfAlgCat.{u} k :=
  _root_.CommHopfAlgCat.quotient
    (_root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹])) (normOneHopfIdeal k k')

/-- Closed affine group scheme `R^{(1)}_{k'/k} 𝔾ₘ` over `Spec k`, constructed as the
scheme-theoretic kernel of `normCoordHom k k'`. -/
noncomputable abbrev normOneGroupScheme :
    Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :=
  CommHopfAlgCat.kernelSpec (normCoordHom k k')

/-- Closed-immersion inclusion of `normOneGroupScheme k k'` into `Res_{k'/k} 𝔾ₘ` over `Spec k`. -/
noncomputable def normOneGroupSchemeι :
    normOneGroupScheme k k' ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹]))) :=
  CommHopfAlgCat.kernelSpecι (normCoordHom k k')

/-- Defining identity of `normOneGroupSchemeι` as `CommHopfAlgCat.kernelSpecι`. -/
theorem normOneGroupSchemeι_def :
    normOneGroupSchemeι k k' = CommHopfAlgCat.kernelSpecι (normCoordHom k k') := by rfl

/-- The norm-one group scheme `normOneGroupScheme k k'` is the group-scheme fibre of
`normCoordHom k k'` over the identity section of `𝔾ₘ`. -/
theorem isPullback_normOneGroupScheme :
    IsPullback (normOneGroupSchemeι k k')
      (0 : normOneGroupScheme k k' ⟶
        Grp.trivial (Over (AlgebraicGeometry.Spec (CommRingCat.of k))))
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map (normCoordHom k k').op)
      (0 : Grp.trivial (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶
        (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj
          (Opposite.op (_root_.CommHopfAlgCat.of k k[T;T⁻¹]))) :=
  CommHopfAlgCat.isPullback_kernelSpec (normCoordHom k k')

section NormOnePoints
variable (R : Type w) [CommRing R] [Algebra k R]

/-- Membership of an `R`-point of `Res_{k'/k} 𝔾ₘ` in the subgroup cut out by `normOneHopfIdeal k k'`
is equivalent to its associated unit lying in `normOne k k' R`. -/
theorem mem_quotientPointsSubgroup_normOneHopfIdeal_iff
    (g : WithConv (Algebra.WeilRestriction k k' k'[T;T⁻¹] →ₐ[k] R)) :
    (g : HopfAlgebra.points (R := k)
        (H := _root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹]))
        (CommAlgCat.of k R)) ∈
      CommHopfAlgCat.quotientPointsSubgroup _ (normOneHopfIdeal k k') (CommAlgCat.of k R) ↔
      Algebra.WeilRestriction.multiplicativeGroupPoints k k' R g ∈ normOne k k' R := by
  rw [normOneHopfIdeal, ← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff]
  change toConv (g.ofConv.comp (normBialgHom k k').toAlgHom) = 1 ↔ _
  rw [normBialgHom_toAlgHom,
    ← (MultiplicativeGroup.pointsMulEquiv (R := k) (A := R)).map_eq_one_iff,
    pointsMulEquiv_comp_normHom, mem_normOne]

private theorem normOnePoints_mem_aux (f : WithConv (normOneCoordHopfAlgebra k k' →ₐ[k] R)) :
    Algebra.WeilRestriction.multiplicativeGroupPoints k k' R
      (CommHopfAlgCat.quotientPointsHom _ (normOneHopfIdeal k k') (CommAlgCat.of k R) f) ∈
        normOne k k' R :=
  (mem_quotientPointsSubgroup_normOneHopfIdeal_iff k k' R _).mp
    (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ (CommAlgCat.of k R) f)

/-- Every unit `u ∈ normOne k k' R` defines an ambient `Res_{k'/k} 𝔾ₘ`-point annihilating
`normOneHopfIdeal k k'`. -/
theorem normOnePoints_vanish (u : normOne k k' R) :
    ∀ h : _root_.CommHopfAlgCat.of k (Algebra.WeilRestriction k k' k'[T;T⁻¹]),
      h ∈ normOneHopfIdeal k k' →
        (((Algebra.WeilRestriction.multiplicativeGroupPoints k k' R).symm u.1 :
          WithConv (Algebra.WeilRestriction k k' k'[T;T⁻¹] →ₐ[k] R)).ofConv) h = 0 := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ (normOneHopfIdeal k k')
    (CommAlgCat.of k R) ((Algebra.WeilRestriction.multiplicativeGroupPoints k k' R).symm u.1)).mp ?_
  rw [mem_quotientPointsSubgroup_normOneHopfIdeal_iff, MulEquiv.apply_symm_apply]
  exact u.2

/-- Canonical group isomorphism between the convolution group of `R`-points of
`normOneCoordHopfAlgebra k k'` and the norm-one subgroup `normOne k k' R ≤ (k' ⊗[k] R)ˣ`. -/
noncomputable def normOnePointsMulEquiv :
    WithConv (normOneCoordHopfAlgebra k k' →ₐ[k] R) ≃* normOne k k' R where
  toFun f := ⟨Algebra.WeilRestriction.multiplicativeGroupPoints k k' R
    (CommHopfAlgCat.quotientPointsHom _ (normOneHopfIdeal k k') (CommAlgCat.of k R) f),
    normOnePoints_mem_aux k k' R f⟩
  invFun u := CommHopfAlgCat.liftQuotientPoint _ (normOneHopfIdeal k k') (CommAlgCat.of k R)
    ((Algebra.WeilRestriction.multiplicativeGroupPoints k k' R).symm u.1)
    (normOnePoints_vanish k k' R u)
  left_inv f := by
    apply CommHopfAlgCat.quotientPointsHom_injective _ (normOneHopfIdeal k k') (CommAlgCat.of k R)
    rw [CommHopfAlgCat.quotientPointsHom_liftQuotientPoint, MulEquiv.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext; dsimp only
    rw [CommHopfAlgCat.quotientPointsHom_liftQuotientPoint, MulEquiv.apply_symm_apply]
  map_mul' f g := by
    apply Subtype.ext
    change Algebra.WeilRestriction.multiplicativeGroupPoints k k' R
      ((CommHopfAlgCat.quotientPointsHom _ (normOneHopfIdeal k k')
        (CommAlgCat.of k R)).hom (f * g)) = _
    rw [map_mul, map_mul]; rfl

variable {k k' R}

/-- Underlying unit in `(k' ⊗[k] R)ˣ` of the image of `f` under `normOnePointsMulEquiv k k' R`. -/
@[grind =]
theorem coe_normOnePointsMulEquiv_apply (f : WithConv (normOneCoordHopfAlgebra k k' →ₐ[k] R)) :
    (normOnePointsMulEquiv k k' R f : (k' ⊗[k] R)ˣ) =
      Algebra.WeilRestriction.multiplicativeGroupPoints k k' R
        (CommHopfAlgCat.quotientPointsHom _ (normOneHopfIdeal k k') (CommAlgCat.of k R) f) := by rfl

/-- Explicit lift formula for the inverse of `normOnePointsMulEquiv k k' R`. -/
@[grind =] theorem normOnePointsMulEquiv_symm_apply (u : normOne k k' R) :
    (normOnePointsMulEquiv k k' R).symm u =
      CommHopfAlgCat.liftQuotientPoint _ (normOneHopfIdeal k k') (CommAlgCat.of k R)
        ((Algebra.WeilRestriction.multiplicativeGroupPoints k k' R).symm u.1)
        (normOnePoints_vanish k k' R u) := by rfl

/-- Including `(normOnePointsMulEquiv k k' R).symm u` into ambient `Res_{k'/k} 𝔾ₘ`-points
recovers the Weil-restriction point associated to `u`. -/
@[simp, grind =] theorem quotientPointsHom_normOnePointsMulEquiv_symm_apply (u : normOne k k' R) :
    CommHopfAlgCat.quotientPointsHom _ (normOneHopfIdeal k k') (CommAlgCat.of k R)
        ((normOnePointsMulEquiv k k' R).symm u) =
      (Algebra.WeilRestriction.multiplicativeGroupPoints k k' R).symm (u : (k' ⊗[k] R)ˣ) :=
  CommHopfAlgCat.quotientPointsHom_liftQuotientPoint _ _ _ _ (normOnePoints_vanish k k' R u)

/-- Naturality of `normOnePointsMulEquiv` along any `k`-algebra homomorphism `h : R →ₐ[k] R'`. -/
theorem normOnePointsMulEquiv_mapValue {R' : Type w'} [CommRing R'] [Algebra k R']
    (h : R →ₐ[k] R') (f : WithConv (normOneCoordHopfAlgebra k k' →ₐ[k] R)) :
    (normOnePointsMulEquiv k k' R' (AlgHom.mapValue h f) : (k' ⊗[k] R')ˣ) =
      Units.map (Algebra.TensorProduct.lTensor (S := k') k' h : k' ⊗[k] R →* k' ⊗[k] R')
        (normOnePointsMulEquiv k k' R f : (k' ⊗[k] R)ˣ) := by
  rw [coe_normOnePointsMulEquiv_apply, coe_normOnePointsMulEquiv_apply,
    ← CommHopfAlgCat.mapValue_quotientPointsHom, AlgHom.mapValue_apply,
    Algebra.WeilRestriction.multiplicativeGroupPoints_naturality]
end NormOnePoints
end NormScheme

section DiagonalPreimage
variable (k k' R : Type*) [CommRing k] [CommRing k'] [Algebra k k'] [Module.Free k k']
  [CommRing R] [Algebra k R]

/-- Subgroup pullback of `normOne k k' R` along the diagonal unit homomorphism
`r ↦ 1 ⊗ r` equals `rootsOfUnity (Module.finrank k k') R`. -/
@[simp, grind =] theorem comap_unitsMap_includeRight_normOne :
    (normOne k k' R).comap
        (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R)) =
      rootsOfUnity (Module.finrank k k') R := by
  ext r; rw [Subgroup.mem_comap, unitsMap_includeRight_mem_normOne_iff, mem_rootsOfUnity]

/-- Set-theoretic preimage of `normOne k k' R` along the diagonal unit homomorphism
`r ↦ 1 ⊗ r` equals `{r : Rˣ | r ^ Module.finrank k k' = 1}`. -/
theorem preimage_unitsMap_includeRight_normOne :
    (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R)) ⁻¹'
        (normOne k k' R : Set (k' ⊗[k] R)ˣ) =
      {r : Rˣ | r ^ Module.finrank k k' = 1} :=
  Set.ext fun _ ↦ unitsMap_includeRight_mem_normOne_iff
end DiagonalPreimage

/-! ### 2. Pure quadratic algebras, scalar extension, and Cayley birational bijection -/

section QuadraticNormOne
variable {R : Type*} [CommRing R]

/-- Subgroup `{v ∈ (QuadraticAlgebra R d 0)ˣ | N_d(v) = 1}` of units of quadratic norm `1`. -/
def quadraticNormOne (d : R) : Subgroup (QuadraticAlgebra R d 0)ˣ :=
  (Units.map (QuadraticAlgebra.norm (R := R) (a := d) (b := 0))).ker

/-- Defining identity for `quadraticNormOne`. -/
theorem quadraticNormOne_def (d : R) :
    quadraticNormOne d =
      (Units.map (QuadraticAlgebra.norm (R := R) (a := d) (b := 0))).ker := by rfl

/-- A unit `u ∈ (QuadraticAlgebra R d 0)ˣ` belongs to `quadraticNormOne d` if and only if
`QuadraticAlgebra.norm u = 1`. -/
@[simp, grind =] theorem mem_quadraticNormOne_iff {d : R} {u : (QuadraticAlgebra R d 0)ˣ} :
    u ∈ quadraticNormOne d ↔ QuadraticAlgebra.norm (u : QuadraticAlgebra R d 0) = 1 :=
  MonoidHom.mem_ker.trans Units.ext_iff
end QuadraticNormOne

section PureQuadratic
variable (k : Type*) [CommRing k] (d : k) (R : Type*) [CommRing R] [Algebra k R]

private noncomputable def baseChangePureAlgEquiv :
    R ⊗[k] QuadraticAlgebra k d 0 ≃ₐ[R] QuadraticAlgebra R (algebraMap k R d) (0 : R) :=
  (QuadraticAlgebra.baseChangeEquiv R d (0 : k)).trans <|
    AlgEquiv.ofRingEquiv (f :=
      { toFun := fun z ↦ ⟨z.re, z.im⟩
        invFun := fun z ↦ ⟨z.re, z.im⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ by ext <;> simp
        map_add' := fun _ _ ↦ by ext <;> simp }) (fun _ ↦ by ext <;> simp)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Scalar-extension `R`-algebra isomorphism
`QuadraticAlgebra k d 0 ⊗[k] R ≃ₐ[R] QuadraticAlgebra R (algebraMap k R d) 0` sending
`(x + y ω) ⊗ r ↦ r • x_R + (r • y_R) ω`. -/
noncomputable def quadraticTensorAlgEquiv :
    QuadraticAlgebra k d 0 ⊗[k] R ≃ₐ[R] QuadraticAlgebra R (algebraMap k R d) (0 : R) :=
  (Algebra.TensorProduct.commRight k R (QuadraticAlgebra k d 0)).symm.trans
    (baseChangePureAlgEquiv k d R)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Real coordinate of `quadraticTensorAlgEquiv k d R (z ⊗ₜ r)`. -/
@[simp, grind =] theorem re_quadraticTensorAlgEquiv_tmul (z : QuadraticAlgebra k d 0) (r : R) :
    (quadraticTensorAlgEquiv k d R (z ⊗ₜ[k] r)).re = r * algebraMap k R z.re := by
  simp [quadraticTensorAlgEquiv, baseChangePureAlgEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Imaginary coordinate of `quadraticTensorAlgEquiv k d R (z ⊗ₜ r)`. -/
@[simp, grind =] theorem im_quadraticTensorAlgEquiv_tmul (z : QuadraticAlgebra k d 0) (r : R) :
    (quadraticTensorAlgEquiv k d R (z ⊗ₜ[k] r)).im = r * algebraMap k R z.im := by
  simp [quadraticTensorAlgEquiv, baseChangePureAlgEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Formula for `(quadraticTensorAlgEquiv k d R).symm` on a coordinate pair `⟨x, y⟩`. -/
@[simp, grind =] theorem quadraticTensorAlgEquiv_symm_mk (x y : R) :
    (quadraticTensorAlgEquiv k d R).symm ⟨x, y⟩ =
      (1 : QuadraticAlgebra k d 0) ⊗ₜ[k] x + ω ⊗ₜ[k] y := by
  apply (quadraticTensorAlgEquiv k d R).injective
  rw [AlgEquiv.apply_symm_apply, map_add]; ext <;> simp

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under `quadraticTensorAlgEquiv`, the Weil-restricted algebra norm on
`(QuadraticAlgebra k d 0 ⊗[k] R)ˣ` agrees with `QuadraticAlgebra.norm`. -/
theorem coe_norm_quadraticAlgebra (u : (QuadraticAlgebra k d 0 ⊗[k] R)ˣ) :
    (norm k (QuadraticAlgebra k d 0) R u : R) =
      QuadraticAlgebra.norm
        (quadraticTensorAlgEquiv k d R (u : QuadraticAlgebra k d 0 ⊗[k] R)) := by
  rw [coe_norm, ← Algebra.norm_eq_of_algEquiv (baseChangePureAlgEquiv k d R),
    Algebra.norm_quadraticAlgebra_apply]; rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Canonical group isomorphism between `normOne k (QuadraticAlgebra k d 0) R` and
`quadraticNormOne (algebraMap k R d)`. -/
noncomputable def normOneQuadraticMulEquiv :
    normOne k (QuadraticAlgebra k d 0) R ≃* quadraticNormOne (algebraMap k R d) :=
  let e : (QuadraticAlgebra k d 0 ⊗[k] R)ˣ ≃* (QuadraticAlgebra R (algebraMap k R d) 0)ˣ :=
    Units.mapEquiv (quadraticTensorAlgEquiv k d R).toMulEquiv
  (e.subgroupMap (normOne k (QuadraticAlgebra k d 0) R)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun v ↦ by
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mem_normOne, Units.ext_iff, coe_norm_quadraticAlgebra, Units.val_one] at hu
        exact mem_quadraticNormOne_iff.mpr hu
      · intro hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        rw [mem_normOne, Units.ext_iff, coe_norm_quadraticAlgebra, Units.val_one]
        have hev : quadraticTensorAlgEquiv k d R (e.symm v : QuadraticAlgebra k d 0 ⊗[k] R) =
            (v : QuadraticAlgebra R (algebraMap k R d) 0) :=
          (quadraticTensorAlgEquiv k d R).apply_symm_apply _
        rw [hev]; exact mem_quadraticNormOne_iff.mp hv

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Underlying algebra element of `normOneQuadraticMulEquiv k d R u`. -/
@[grind =]
theorem coe_normOneQuadraticMulEquiv_apply (u : normOne k (QuadraticAlgebra k d 0) R) :
    ((normOneQuadraticMulEquiv k d R u : (QuadraticAlgebra R (algebraMap k R d) 0)ˣ) :
        QuadraticAlgebra R (algebraMap k R d) 0) =
      quadraticTensorAlgEquiv k d R (u : (QuadraticAlgebra k d 0 ⊗[k] R)ˣ) := by rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Underlying tensor-algebra element of `(normOneQuadraticMulEquiv k d R).symm v`. -/
@[grind =]
theorem coe_normOneQuadraticMulEquiv_symm_apply (v : quadraticNormOne (algebraMap k R d)) :
    (((normOneQuadraticMulEquiv k d R).symm v : (QuadraticAlgebra k d 0 ⊗[k] R)ˣ) :
        QuadraticAlgebra k d 0 ⊗[k] R) =
      (quadraticTensorAlgEquiv k d R).symm
        ((v : (QuadraticAlgebra R (algebraMap k R d) 0)ˣ) :
          QuadraticAlgebra R (algebraMap k R d) 0) := by rfl
end PureQuadratic

section Cayley
variable {R : Type*} [CommRing R]

/-- Stereographic Cayley element `c_d(t) = (1 + d t²)(1 - d t²)⁻¹ + 2 t (1 - d t²)⁻¹ ω` in
`QuadraticAlgebra R d 0` associated to `t : R` with `IsUnit (1 - d * t ^ 2)`. -/
noncomputable def cayleyElem (d t : R) (ht : IsUnit (1 - d * t ^ 2)) : QuadraticAlgebra R d 0 :=
  ⟨(1 + d * t ^ 2) * (ht.unit⁻¹ : Rˣ), 2 * t * (ht.unit⁻¹ : Rˣ)⟩

/-- Coordinate constructor definition of `cayleyElem`. -/
theorem cayleyElem_def (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    cayleyElem d t ht = ⟨(1 + d * t ^ 2) * (ht.unit⁻¹ : Rˣ), 2 * t * (ht.unit⁻¹ : Rˣ)⟩ := by rfl

/-- Real coordinate `(1 + d t²)(1 - d t²)⁻¹` of `cayleyElem d t ht`. -/
@[grind =] theorem re_cayleyElem (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (cayleyElem d t ht).re = (1 + d * t ^ 2) * (ht.unit⁻¹ : Rˣ) := by rfl

/-- Imaginary coordinate `2 t (1 - d t²)⁻¹` of `cayleyElem d t ht`. -/
@[grind =] theorem im_cayleyElem (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (cayleyElem d t ht).im = 2 * t * (ht.unit⁻¹ : Rˣ) := by rfl

/-- Every Cayley element `cayleyElem d t ht` has quadratic norm `1`. -/
@[simp, grind =] theorem norm_cayleyElem (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    QuadraticAlgebra.norm (cayleyElem d t ht) = 1 := by
  rw [QuadraticAlgebra.norm_def, re_cayleyElem, im_cayleyElem]
  linear_combination ((1 - d * t ^ 2) * (ht.unit⁻¹ : Rˣ) + 1) * ht.mul_val_inv

/-- Bundled unit in `(QuadraticAlgebra R d 0)ˣ` corresponding to `cayleyElem d t ht`, with explicit
inverse `star (cayleyElem d t ht)`. -/
noncomputable def cayleyUnit (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (QuadraticAlgebra R d 0)ˣ where
  val := cayleyElem d t ht
  inv := star (cayleyElem d t ht)
  val_inv := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_cayleyElem, map_one]
  inv_val := by
    rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_cayleyElem, map_one]

/-- Underlying quadratic-algebra element of `cayleyUnit d t ht`. -/
@[grind =] theorem val_cayleyUnit (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (cayleyUnit d t ht : QuadraticAlgebra R d 0) = cayleyElem d t ht := by rfl

/-- Underlying element of `(cayleyUnit d t ht)⁻¹` is `star (cayleyElem d t ht)`. -/
@[grind =] theorem val_inv_cayleyUnit (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (((cayleyUnit d t ht)⁻¹ : (QuadraticAlgebra R d 0)ˣ) : QuadraticAlgebra R d 0) =
      star (cayleyElem d t ht) := by rfl

/-- Every Cayley unit `cayleyUnit d t ht` has quadratic norm `1`. -/
@[grind =] theorem norm_cayleyUnit (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    QuadraticAlgebra.norm (cayleyUnit d t ht : QuadraticAlgebra R d 0) = 1 :=
  norm_cayleyElem d t ht

/-- Identity `1 + re(c_d(t)) = 2 (1 - d t²)⁻¹` for the Cayley stereographic element. -/
theorem one_add_re_cayleyElem (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    1 + (cayleyElem d t ht).re = 2 * (ht.unit⁻¹ : Rˣ) := by
  rw [re_cayleyElem]; linear_combination -ht.mul_val_inv

/-- When `IsUnit (2 : R)` and `IsUnit (1 - d * t ^ 2)`, `1 + re(c_d(t))` is a unit in `R`. -/
theorem isUnit_one_add_re_cayleyElem (h2 : IsUnit (2 : R)) (d t : R)
    (ht : IsUnit (1 - d * t ^ 2)) : IsUnit (1 + (cayleyElem d t ht).re) := by
  rw [one_add_re_cayleyElem]; exact h2.mul (Units.isUnit _)

/-- Stereographic coordinate recovery `im(c_d(t)) * (1 + re(c_d(t)))⁻¹ = t` when `2 ∈ Rˣ`. -/
theorem im_cayleyElem_mul_inv (h2 : IsUnit (2 : R)) (d t : R) (ht : IsUnit (1 - d * t ^ 2)) :
    (cayleyElem d t ht).im * (((isUnit_one_add_re_cayleyElem h2 d t ht).unit⁻¹ : Rˣ) : R) = t := by
  set v : R := (((isUnit_one_add_re_cayleyElem h2 d t ht).unit⁻¹ : Rˣ) : R)
  have h1 : (1 + (cayleyElem d t ht).re) * v = 1 :=
    (isUnit_one_add_re_cayleyElem h2 d t ht).mul_val_inv
  rw [one_add_re_cayleyElem] at h1; rw [im_cayleyElem]; linear_combination t * h1

/-- Key algebraic relation `(1 - d t²)(1 + x) = 2` for `t = y (1 + x)⁻¹` at any `u = x + y ω` of
quadratic norm `1` with `1 + x ∈ Rˣ`. -/
theorem one_sub_mul_sq_mul_one_add_re {d : R} {u : QuadraticAlgebra R d 0}
    (hnorm : QuadraticAlgebra.norm u = 1) (hx : IsUnit (1 + u.re)) :
    (1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) * (1 + u.re) = 2 := by
  have hnorm' : u.re * u.re - d * u.im * u.im = 1 := by simpa [norm_def] using hnorm
  have hinv : (1 + u.re) * (hx.unit⁻¹ : Rˣ) = 1 := hx.mul_val_inv
  have hsq : (1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) * (1 + u.re) ^ 2 = 2 * (1 + u.re) := by
    linear_combination (d * u.im ^ 2 * ((1 + u.re) * (hx.unit⁻¹ : Rˣ) + 1)) * (-hinv) + hnorm'
  calc (1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) * (1 + u.re)
      = (1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) * (1 + u.re) ^ 2 * (hx.unit⁻¹ : Rˣ) := by
          linear_combination -(1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) * (1 + u.re) * hinv
    _ = 2 * (1 + u.re) * (hx.unit⁻¹ : Rˣ) := by rw [hsq]
    _ = 2 := by linear_combination 2 * hinv

/-- When `2 ∈ Rˣ`, `N_d(u) = 1`, and `1 + re(u) ∈ Rˣ`, the stereographic parameter
`t = im(u) (1 + re(u))⁻¹` satisfies `1 - d t² ∈ Rˣ`. -/
theorem isUnit_one_sub_mul_sq_of_norm_eq_one (h2 : IsUnit (2 : R)) {d : R}
    {u : QuadraticAlgebra R d 0} (hnorm : QuadraticAlgebra.norm u = 1) (hx : IsUnit (1 + u.re)) :
    IsUnit (1 - d * (u.im * (hx.unit⁻¹ : Rˣ)) ^ 2) := by
  refine isUnit_of_mul_isUnit_left (y := (1 + u.re) * (h2.unit⁻¹ : Rˣ)) ?_
  rw [← mul_assoc, one_sub_mul_sq_mul_one_add_re hnorm hx, h2.mul_val_inv]; exact isUnit_one

/-- Evaluating `cayleyElem` at `t = im(u) (1 + re(u))⁻¹` recovers any norm-one element `u` with
`1 + re(u) ∈ Rˣ` when `2 ∈ Rˣ`. -/
theorem cayleyElem_im_mul_inv (h2 : IsUnit (2 : R)) {d : R} {u : QuadraticAlgebra R d 0}
    (hnorm : QuadraticAlgebra.norm u = 1) (hx : IsUnit (1 + u.re)) :
    cayleyElem d (u.im * (hx.unit⁻¹ : Rˣ))
      (isUnit_one_sub_mul_sq_of_norm_eq_one h2 hnorm hx) = u := by
  set t : R := u.im * (hx.unit⁻¹ : Rˣ)
  set ht : IsUnit (1 - d * t ^ 2) := isUnit_one_sub_mul_sq_of_norm_eq_one h2 hnorm hx
  have hrel : (1 - d * t ^ 2) * (1 + u.re) = 2 := one_sub_mul_sq_mul_one_add_re hnorm hx
  have h2' : (2 : R) * (h2.unit⁻¹ : Rˣ) = 1 := h2.mul_val_inv
  have hx' : (1 + u.re) * (hx.unit⁻¹ : Rˣ) = 1 := hx.mul_val_inv
  have hw : ((ht.unit⁻¹ : Rˣ) : R) = (h2.unit⁻¹ : Rˣ) * (1 + u.re) := by
    linear_combination (h2.unit⁻¹ : Rˣ) * (1 + u.re) * ht.mul_val_inv -
      (ht.unit⁻¹ : Rˣ) * (h2.unit⁻¹ : Rˣ) * hrel - (ht.unit⁻¹ : Rˣ) * h2'
  ext
  · rw [re_cayleyElem, hw]; linear_combination -(h2.unit⁻¹ : Rˣ) * hrel + u.re * h2'
  · rw [im_cayleyElem, hw]; linear_combination 2 * (h2.unit⁻¹ : Rˣ) * u.im * hx' + u.im * h2'

/-- Explicit Cayley birational chart equivalence between `{t : R // IsUnit (1 - d * t ^ 2)}` and
`{u : (QuadraticAlgebra R d 0)ˣ // N_d(u) = 1 ∧ IsUnit (1 + u.re)}` when `IsUnit (2 : R)`. -/
noncomputable def cayleyParamEquiv (h2 : IsUnit (2 : R)) (d : R) :
    {t : R // IsUnit (1 - d * t ^ 2)} ≃
      {u : (QuadraticAlgebra R d 0)ˣ //
        QuadraticAlgebra.norm (u : QuadraticAlgebra R d 0) = 1 ∧
          IsUnit (1 + (u : QuadraticAlgebra R d 0).re)} where
  toFun t := ⟨cayleyUnit d t.1 t.2,
    norm_cayleyUnit d t.1 t.2, isUnit_one_add_re_cayleyElem h2 d t.1 t.2⟩
  invFun u := ⟨(u.1 : QuadraticAlgebra R d 0).im * (u.2.2.unit⁻¹ : Rˣ),
    isUnit_one_sub_mul_sq_of_norm_eq_one h2 u.2.1 u.2.2⟩
  left_inv t := Subtype.ext (im_cayleyElem_mul_inv h2 d t.1 t.2)
  right_inv u := Subtype.ext (Units.ext (cayleyElem_im_mul_inv h2 u.2.1 u.2.2))

/-- Forward evaluation of `cayleyParamEquiv h2 d` returns `cayleyElem d t.1 t.2`. -/
@[grind =] theorem coe_cayleyParamEquiv_apply (h2 : IsUnit (2 : R)) (d : R)
    (t : {t : R // IsUnit (1 - d * t ^ 2)}) :
    ((cayleyParamEquiv h2 d t).1 : QuadraticAlgebra R d 0) = cayleyElem d t.1 t.2 := by rfl

/-- Inverse evaluation of `cayleyParamEquiv h2 d` computes `im(u) * (1 + re(u))⁻¹`. -/
@[grind =] theorem coe_cayleyParamEquiv_symm_apply (h2 : IsUnit (2 : R)) (d : R)
    (u : {u : (QuadraticAlgebra R d 0)ˣ //
      QuadraticAlgebra.norm (u : QuadraticAlgebra R d 0) = 1 ∧
        IsUnit (1 + (u : QuadraticAlgebra R d 0).re)}) :
    ((cayleyParamEquiv h2 d).symm u : R) =
      (u.1 : QuadraticAlgebra R d 0).im * (u.2.2.unit⁻¹ : Rˣ) := by rfl
end Cayley

/-! ### 3. Quadratic Hilbert's Theorem 90, non-étale failure at `d = 0`, and hyperbolic splitting -/

section Hilbert90AndSplitting
/-- **Quadratic Hilbert's Theorem 90**: over a field `K` with `2 ≠ 0` and `d ≠ 0`, a unit
`u ∈ (QuadraticAlgebra K d 0)ˣ` has quadratic norm `1` if and only if `u = star z * z⁻¹` for some
unit `z ∈ (QuadraticAlgebra K d 0)ˣ`. -/
theorem quadratic_hilbert90 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (u : (QuadraticAlgebra K d 0)ˣ) :
    QuadraticAlgebra.norm (u : QuadraticAlgebra K d 0) = 1 ↔
      ∃ z : (QuadraticAlgebra K d 0)ˣ, u = star z * z⁻¹ := by
  constructor
  · intro hnorm
    have hmul : (u : QuadraticAlgebra K d 0) * star (u : QuadraticAlgebra K d 0) = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
    by_cases hx : 1 + (u : QuadraticAlgebra K d 0).re ≠ 0
    · let z0 : QuadraticAlgebra K d 0 := 1 + star (u : QuadraticAlgebra K d 0)
      have hz0_norm : QuadraticAlgebra.norm z0 = 2 * (1 + (u : QuadraticAlgebra K d 0).re) := by
        have hnorm' : (u : QuadraticAlgebra K d 0).re * (u : QuadraticAlgebra K d 0).re -
            d * (u : QuadraticAlgebra K d 0).im * (u : QuadraticAlgebra K d 0).im = 1 := by
          simpa [norm_def] using hnorm
        simp only [z0, QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_star, zero_mul, add_zero, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_one, QuadraticAlgebra.im_star, zero_add]
        linear_combination hnorm'
      have hz0_unit : IsUnit z0 := by
        rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hz0_norm]
        exact (mul_ne_zero h2 hx).isUnit
      refine ⟨hz0_unit.unit, eq_mul_inv_iff_mul_eq.mpr (Units.ext ?_)⟩
      simp only [Units.val_mul, Units.coe_star, IsUnit.unit_spec, z0, star_add, star_one, star_star]
      rw [mul_add, mul_one, hmul, add_comm]
    · push Not at hx
      have hre : (u : QuadraticAlgebra K d 0).re = -1 := by linear_combination hx
      have him : (u : QuadraticAlgebra K d 0).im = 0 := by
        have hnorm' : (u : QuadraticAlgebra K d 0).re * (u : QuadraticAlgebra K d 0).re -
            d * (u : QuadraticAlgebra K d 0).im * (u : QuadraticAlgebra K d 0).im = 1 := by
          simpa [norm_def] using hnorm
        rw [hre] at hnorm'
        have hdy : d * ((u : QuadraticAlgebra K d 0).im * (u : QuadraticAlgebra K d 0).im) = 0 := by
          linear_combination -hnorm'
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hd)
      have hu_neg : (u : QuadraticAlgebra K d 0) = -1 := by ext <;> simp [hre, him]
      have hω_unit : IsUnit (ω : QuadraticAlgebra K d 0) := by
        rw [isUnit_iff_norm_isUnit,
          show QuadraticAlgebra.norm (ω : QuadraticAlgebra K d 0) = -d by simp [norm_def]]
        exact (neg_ne_zero.mpr hd).isUnit
      refine ⟨hω_unit.unit, eq_mul_inv_iff_mul_eq.mpr (Units.ext ?_)⟩
      simp only [Units.val_mul, Units.coe_star, IsUnit.unit_spec, hu_neg, neg_one_mul]
      ext <;> simp
  · rintro ⟨z, rfl⟩
    have hmul : QuadraticAlgebra.norm (z : QuadraticAlgebra K d 0) *
        QuadraticAlgebra.norm ((z⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [Units.val_mul, map_mul, Units.coe_star, QuadraticAlgebra.norm_star, hmul]

/-- In the degenerate quadratic algebra `QuadraticAlgebra K 0 0`, the unit `-1` has norm `1`. -/
@[grind =] theorem norm_neg_one_quadratic_zero (K : Type*) [CommRing K] :
    QuadraticAlgebra.norm ((-1 : (QuadraticAlgebra K 0 0)ˣ) : QuadraticAlgebra K 0 0) = 1 := by
  simp [Units.val_neg, Units.val_one]

/-- **Sharp failure of Hilbert's Theorem 90 at `d = 0`**: over any field `K` with `2 ≠ 0`,
`-1 ∈ (QuadraticAlgebra K 0 0)ˣ` has norm `1`, yet cannot be written as `star z * z⁻¹` for any
unit `z ∈ (QuadraticAlgebra K 0 0)ˣ`. -/
theorem not_exists_star_mul_inv_eq_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ z : (QuadraticAlgebra K 0 0)ˣ, (-1 : (QuadraticAlgebra K 0 0)ˣ) = star z * z⁻¹ := by
  rintro ⟨z, hz⟩
  have hval : -(z : QuadraticAlgebra K 0 0) = star (z : QuadraticAlgebra K 0 0) := by
    simpa [Units.val_mul] using congrArg Units.val (eq_mul_inv_iff_mul_eq.mp hz)
  have hre : -(z : QuadraticAlgebra K 0 0).re = (z : QuadraticAlgebra K 0 0).re := by
    simpa using congrArg QuadraticAlgebra.re hval
  have h2re : (2 : K) * (z : QuadraticAlgebra K 0 0).re = 0 := by linear_combination -hre
  have hre0 : (z : QuadraticAlgebra K 0 0).re = 0 := (mul_eq_zero.mp h2re).resolve_left h2
  have hzn : IsUnit (QuadraticAlgebra.norm (z : QuadraticAlgebra K 0 0)) :=
    isUnit_iff_norm_isUnit.mp z.isUnit
  have hzn0 : QuadraticAlgebra.norm (z : QuadraticAlgebra K 0 0) = 0 := by simp [norm_def, hre0]
  exact not_isUnit_zero (hzn0 ▸ hzn)

private theorem hyperbolic_inv_norm {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {c : R}
    (hc : IsUnit c) (μ : Rˣ) :
    QuadraticAlgebra.norm
      (⟨(h2.unit⁻¹ : Rˣ) * ((μ : R) + (μ⁻¹ : Rˣ)),
        (h2.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ))⟩ :
          QuadraticAlgebra R (c ^ 2) 0) = 1 := by
  rw [QuadraticAlgebra.norm_def]
  linear_combination
    -(c * (hc.unit⁻¹ : Rˣ) + 1) *
        ((h2.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ))) ^ 2 * hc.mul_val_inv +
      (2 * (h2.unit⁻¹ : Rˣ) + 1) * ((μ : R) * (μ⁻¹ : Rˣ)) * h2.mul_val_inv + μ.mul_inv

private theorem hyperbolic_val_inv {R : Type*} [CommRing R] {c : R}
    (u : quadraticNormOne (c ^ 2)) :
    ((u.1 : QuadraticAlgebra R (c ^ 2) 0).re + c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im) *
      ((u.1 : QuadraticAlgebra R (c ^ 2) 0).re - c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im) =
      1 := by
  have hnorm : (u.1 : QuadraticAlgebra R (c ^ 2) 0).re * (u.1 : QuadraticAlgebra R (c ^ 2) 0).re -
      c ^ 2 * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im =
      1 := by simpa [QuadraticAlgebra.norm_def] using mem_quadraticNormOne_iff.mp u.2
  linear_combination hnorm

/-- **Hyperbolic splitting over commutative rings**: when `2 ∈ Rˣ` and `c ∈ Rˣ`, the character
`x + y ω ↦ x + c y` restricts to a group isomorphism `quadraticNormOne (c ^ 2) ≃* Rˣ` with explicit
inverse `μ ↦ 2⁻¹ (μ + μ⁻¹) + (2 c)⁻¹ (μ - μ⁻¹) ω`. -/
noncomputable def hyperbolicSplitMulEquiv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {c : R}
    (hc : IsUnit c) : quadraticNormOne (c ^ 2) ≃* Rˣ where
  toFun u :=
    { val := (u.1 : QuadraticAlgebra R (c ^ 2) 0).re + c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im
      inv := (u.1 : QuadraticAlgebra R (c ^ 2) 0).re - c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im
      val_inv := hyperbolic_val_inv u
      inv_val := by rw [mul_comm]; exact hyperbolic_val_inv u }
  invFun μ :=
    let z : QuadraticAlgebra R (c ^ 2) 0 :=
      ⟨(h2.unit⁻¹ : Rˣ) * ((μ : R) + (μ⁻¹ : Rˣ)),
        (h2.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ))⟩
    have hnorm : QuadraticAlgebra.norm z = 1 := hyperbolic_inv_norm h2 hc μ
    ⟨{ val := z
       inv := star z
       val_inv := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
       inv_val := by
         rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one] },
     mem_quadraticNormOne_iff.mpr hnorm⟩
  left_inv u := Subtype.ext <| Units.ext <| by
    ext
    · change (h2.unit⁻¹ : Rˣ) *
        (((u.1 : QuadraticAlgebra R (c ^ 2) 0).re + c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im) +
         ((u.1 : QuadraticAlgebra R (c ^ 2) 0).re - c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im)) =
        (u.1 : QuadraticAlgebra R (c ^ 2) 0).re
      linear_combination (u.1 : QuadraticAlgebra R (c ^ 2) 0).re * h2.mul_val_inv
    · change (h2.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) *
        (((u.1 : QuadraticAlgebra R (c ^ 2) 0).re + c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im) -
         ((u.1 : QuadraticAlgebra R (c ^ 2) 0).re - c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im)) =
        (u.1 : QuadraticAlgebra R (c ^ 2) 0).im
      linear_combination
        c * (hc.unit⁻¹ : Rˣ) * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im * h2.mul_val_inv +
        (u.1 : QuadraticAlgebra R (c ^ 2) 0).im * hc.mul_val_inv
  right_inv μ := Units.ext <| by
    change (h2.unit⁻¹ : Rˣ) * ((μ : R) + (μ⁻¹ : Rˣ)) +
      c * ((h2.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ))) = (μ : R)
    linear_combination
      (h2.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ)) * hc.mul_val_inv + (μ : R) * h2.mul_val_inv
  map_mul' u v := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      zero_mul, add_zero]
    ring

/-- Forward character `x + y ω ↦ x + c y` underlying `hyperbolicSplitMulEquiv h2 hc`. -/
@[grind =]
theorem coe_hyperbolicSplitMulEquiv_apply {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {c : R}
    (hc : IsUnit c) (u : quadraticNormOne (c ^ 2)) :
    (hyperbolicSplitMulEquiv h2 hc u : R) =
      (u.1 : QuadraticAlgebra R (c ^ 2) 0).re +
        c * (u.1 : QuadraticAlgebra R (c ^ 2) 0).im := by rfl

/-- Explicit inverse formula `μ ↦ 2⁻¹ (μ + μ⁻¹) + (2 c)⁻¹ (μ - μ⁻¹) ω` underlying
`(hyperbolicSplitMulEquiv h2 hc).symm`. -/
@[grind =]
theorem coe_hyperbolicSplitMulEquiv_symm_apply {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {c : R} (hc : IsUnit c) (μ : Rˣ) :
    (((hyperbolicSplitMulEquiv h2 hc).symm μ : (QuadraticAlgebra R (c ^ 2) 0)ˣ) :
        QuadraticAlgebra R (c ^ 2) 0) =
      ⟨(h2.unit⁻¹ : Rˣ) * ((μ : R) + (μ⁻¹ : Rˣ)),
        (h2.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) * ((μ : R) - (μ⁻¹ : Rˣ))⟩ := by rfl
end Hilbert90AndSplitting

/-! ### 4. Non-reductive decomposition of the dual-number norm kernel -/

section DualNumberNormKernel
variable (k : Type*) [CommRing k] (R : Type*) [CommRing R] [Algebra k R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Scalar-extension `R`-algebra isomorphism `DualNumber k ⊗[k] R ≃ₐ[R] DualNumber R` obtained by
commuting tensor factors into `TauCeti.dualNumberAlgebraTensorAlgEquiv k R`. -/
noncomputable def dualNumberTensorAlgEquiv : DualNumber k ⊗[k] R ≃ₐ[R] DualNumber R :=
  (Algebra.TensorProduct.commRight k R (DualNumber k)).symm.trans
    (TauCeti.dualNumberAlgebraTensorAlgEquiv k R)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Scalar (first) coordinate of `dualNumberTensorAlgEquiv k R (z ⊗ₜ r)`. -/
@[simp, grind =] theorem fst_dualNumberTensorAlgEquiv_tmul (z : DualNumber k) (r : R) :
    (dualNumberTensorAlgEquiv k R (z ⊗ₜ[k] r)).fst = r * algebraMap k R z.fst := by
  simp [dualNumberTensorAlgEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Dual (second) coordinate of `dualNumberTensorAlgEquiv k R (z ⊗ₜ r)`. -/
@[simp, grind =] theorem snd_dualNumberTensorAlgEquiv_tmul (z : DualNumber k) (r : R) :
    (dualNumberTensorAlgEquiv k R (z ⊗ₜ[k] r)).snd = r * algebraMap k R z.snd := by
  simp [dualNumberTensorAlgEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The inverse of `dualNumberTensorAlgEquiv k R` sends `ε` to `ε ⊗ₜ 1`. -/
@[simp, grind =] theorem dualNumberTensorAlgEquiv_symm_eps :
    (dualNumberTensorAlgEquiv k R).symm ε = (ε : DualNumber k) ⊗ₜ[k] (1 : R) := by
  simp [dualNumberTensorAlgEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under `dualNumberTensorAlgEquiv`, the Weil-restricted norm on `(DualNumber k ⊗[k] R)ˣ` sends
`w` to `(dualNumberTensorAlgEquiv k R w).fst ^ 2`. -/
theorem coe_norm_dualNumber (w : (DualNumber k ⊗[k] R)ˣ) :
    (norm k (DualNumber k) R w : R) = (dualNumberTensorAlgEquiv k R w).fst ^ 2 := by
  rw [coe_norm, ← Algebra.norm_eq_of_algEquiv
    ((TauCeti.dualNumberAlgebraTensorAlgEquiv k R).trans
      (QuadraticAlgebra.algEquivDualNumber (R := R)).symm),
    Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  simp only [AlgEquiv.trans_apply, QuadraticAlgebra.algEquivDualNumber_symm_apply, zero_mul,
    add_zero, sub_zero, sq]; rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under `dualNumberTensorAlgEquiv` and `(DualNumber.unitsEquiv R).symm`, the Weil-restricted norm
`norm k (DualNumber k) R` corresponds to `(u, a) ↦ u ^ 2`. -/
@[grind =] theorem norm_dualNumber_comp_units (p : Rˣ × Multiplicative R) :
    norm k (DualNumber k) R
      ((Units.mapEquiv (dualNumberTensorAlgEquiv k R).toMulEquiv).symm
        ((DualNumber.unitsEquiv R).symm p)) = p.1 ^ 2 := by
  rcases p with ⟨u, a⟩; apply Units.ext
  rw [coe_norm_dualNumber, Units.val_pow_eq_pow_val]
  have h1 : dualNumberTensorAlgEquiv k R
      (((Units.mapEquiv (dualNumberTensorAlgEquiv k R).toMulEquiv).symm
        ((DualNumber.unitsEquiv R).symm (u, a)) : (DualNumber k ⊗[k] R)ˣ) : DualNumber k ⊗[k] R) =
      ((DualNumber.unitsEquiv R).symm (u, a) : DualNumber R) :=
    (dualNumberTensorAlgEquiv k R).apply_symm_apply _
  rw [h1, DualNumber.coe_unitsEquiv_symm_apply]; simp

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Canonical non-reductive decomposition
`normOne k (DualNumber k) R ≃* rootsOfUnity 2 R × Multiplicative R` of the dual-number norm
kernel over any commutative `k`-algebra `R`. -/
noncomputable def normOneDualNumberMulEquiv :
    normOne k (DualNumber k) R ≃* rootsOfUnity 2 R × Multiplicative R :=
  let e : (DualNumber k ⊗[k] R)ˣ ≃* Rˣ × Multiplicative R :=
    (Units.mapEquiv (dualNumberTensorAlgEquiv k R).toMulEquiv).trans (DualNumber.unitsEquiv R)
  ((e.subgroupMap (normOne k (DualNumber k) R)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun p ↦ by
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨w, hw, hp⟩
        subst hp
        have hwn : (norm k (DualNumber k) R w : R) = 1 := by
          simpa [Units.ext_iff] using (mem_normOne.mp hw)
        rw [coe_norm_dualNumber] at hwn
        change e w ∈ (rootsOfUnity 2 R).prod ⊤
        rw [Subgroup.mem_prod]
        exact ⟨(mem_rootsOfUnity 2 _).mpr (Units.ext hwn), Subgroup.mem_top _⟩
      · intro (hp : p ∈ (rootsOfUnity 2 R).prod ⊤)
        rw [Subgroup.mem_prod] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [mem_normOne]
        change norm k (DualNumber k) R
          ((Units.mapEquiv (dualNumberTensorAlgEquiv k R).toMulEquiv).symm
            ((DualNumber.unitsEquiv R).symm p)) = 1
        rw [norm_dualNumber_comp_units]
        exact (mem_rootsOfUnity 2 p.1).mp hp.1).trans <|
    (Subgroup.prodEquiv (rootsOfUnity 2 R) ⊤).trans <|
      MulEquiv.prodCongr (MulEquiv.refl _) Subgroup.topEquiv

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- First component of `normOneDualNumberMulEquiv k R w`, viewed in `R`, is the scalar part of
`dualNumberTensorAlgEquiv k R w`. -/
@[grind =] theorem coe_fst_normOneDualNumberMulEquiv_apply (w : normOne k (DualNumber k) R) :
    (((normOneDualNumberMulEquiv k R w).1 : Rˣ) : R) =
      (dualNumberTensorAlgEquiv k R (w : (DualNumber k ⊗[k] R)ˣ)).fst := by rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Second component of `normOneDualNumberMulEquiv k R w` in `Multiplicative R`. -/
@[grind =] theorem snd_normOneDualNumberMulEquiv_apply (w : normOne k (DualNumber k) R) :
    (normOneDualNumberMulEquiv k R w).2 =
      Multiplicative.ofAdd
        (((Units.map (fstHom R R R).toMonoidHom
          (Units.mapEquiv (dualNumberTensorAlgEquiv k R).toMulEquiv w.1))⁻¹ : Rˣ) *
          (dualNumberTensorAlgEquiv k R (w : (DualNumber k ⊗[k] R)ˣ)).snd) := by rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Underlying tensor-algebra element of `(normOneDualNumberMulEquiv k R).symm (ζ, a)`. -/
@[simp, grind =] theorem coe_normOneDualNumberMulEquiv_symm_apply
    (ζ : rootsOfUnity 2 R) (a : Multiplicative R) :
    (((normOneDualNumberMulEquiv k R).symm (ζ, a) : (DualNumber k ⊗[k] R)ˣ) :
        DualNumber k ⊗[k] R) =
      (dualNumberTensorAlgEquiv k R).symm
        (inl ((ζ : Rˣ) : R) + inr (((ζ : Rˣ) : R) * Multiplicative.toAdd a)) := by
  change (dualNumberTensorAlgEquiv k R).symm (((DualNumber.unitsEquiv R).symm ((ζ : Rˣ), a) :
    (DualNumber R)ˣ) : DualNumber R) = _
  rw [DualNumber.coe_unitsEquiv_symm_apply]

/-- Unipotent additive group embedding `Multiplicative R →* normOne k (DualNumber k) R` sending
`a` to `1 + ε ⊗ a`. -/
noncomputable def unipotentEmbed : Multiplicative R →* normOne k (DualNumber k) R :=
  (normOneDualNumberMulEquiv k R).symm.toMonoidHom.comp (MonoidHom.inr _ _)

/-- Structural definition of `unipotentEmbed`. -/
theorem unipotentEmbed_def :
    unipotentEmbed k R =
      (normOneDualNumberMulEquiv k R).symm.toMonoidHom.comp (MonoidHom.inr _ _) := by rfl

/-- Applying `normOneDualNumberMulEquiv k R` to `unipotentEmbed k R a` yields `(1, a)`. -/
@[simp, grind =] theorem normOneDualNumberMulEquiv_unipotentEmbed (a : Multiplicative R) :
    normOneDualNumberMulEquiv k R (unipotentEmbed k R a) = (1, a) :=
  (normOneDualNumberMulEquiv k R).apply_symm_apply (1, a)

/-- Underlying tensor-algebra element of `unipotentEmbed k R a` is `1 + ε ⊗ₜ a`. -/
@[simp, grind =] theorem coe_unipotentEmbed_apply (a : Multiplicative R) :
    ((unipotentEmbed k R a : (DualNumber k ⊗[k] R)ˣ) : DualNumber k ⊗[k] R) =
      1 + (ε : DualNumber k) ⊗ₜ[k] Multiplicative.toAdd a := by
  let _ : Algebra R (DualNumber k ⊗[k] R) :=
    Algebra.TensorProduct.rightAlgebra (R := k) (A := DualNumber k) (B := R)
  apply (dualNumberTensorAlgEquiv k R).injective
  rw [unipotentEmbed_def, MonoidHom.comp_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom,
    coe_normOneDualNumberMulEquiv_symm_apply, AlgEquiv.apply_symm_apply, map_add, map_one]
  ext <;> simp [dualNumberTensorAlgEquiv]

/-- The unipotent additive group embedding `a ↦ 1 + ε ⊗ a` into `normOne k (DualNumber k) R` is
injective for every commutative `k`-algebra `R`. -/
theorem unipotentEmbed_injective : Function.Injective (unipotentEmbed k R) :=
  (normOneDualNumberMulEquiv k R).symm.injective.comp (Prod.mk_right_injective 1)

/-- Over `ℚ`, an integer power `(1 + ε) ^ n` of the unipotent norm-one element
`unipotentEmbed ℚ ℚ (Multiplicative.ofAdd 1)` equals `1` if and only if `n = 0`. -/
@[simp, grind =] theorem unipotentEmbed_rat_zpow_eq_one_iff (n : ℤ) :
    (unipotentEmbed ℚ ℚ (Multiplicative.ofAdd (1 : ℚ))) ^ n = 1 ↔ n = 0 := by
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one,
    map_eq_one_iff (unipotentEmbed ℚ ℚ) (unipotentEmbed_injective ℚ ℚ),
    ofAdd_eq_one, Int.cast_eq_zero]

/-- For every nonzero integer `n ≠ 0`, `(1 + ε) ^ n ≠ 1` in `normOne ℚ (DualNumber ℚ) ℚ`. -/
theorem unipotentEmbed_rat_zpow_ne_one {n : ℤ} (hn : n ≠ 0) :
    (unipotentEmbed ℚ ℚ (Multiplicative.ofAdd (1 : ℚ))) ^ n ≠ 1 :=
  mt (unipotentEmbed_rat_zpow_eq_one_iff n).mp hn

/-- Classification of `rootsOfUnity 2 ℚ` as `{1, -1}`. -/
theorem mem_rootsOfUnity_two_rat_iff (u : ℚˣ) :
    u ∈ rootsOfUnity 2 ℚ ↔ u = 1 ∨ u = -1 := by
  rw [mem_rootsOfUnity, Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.val_one, Units.val_neg, Units.val_one, sq_eq_one_iff]

/-- Over `ℚ`, the reductive torsion factor `rootsOfUnity 2 ℚ` has finite order `2`, contrasting
with the infinite-order unipotent element `1 + ε` in `normOne ℚ (DualNumber ℚ) ℚ`. -/
theorem card_rootsOfUnity_two_rat : Nat.card (rootsOfUnity 2 ℚ) = 2 := by
  let e : Bool ≃ rootsOfUnity 2 ℚ :=
    { toFun := fun b ↦ if b then ⟨1, (mem_rootsOfUnity_two_rat_iff 1).mpr (.inl rfl)⟩
        else ⟨-1, (mem_rootsOfUnity_two_rat_iff (-1)).mpr (.inr rfl)⟩
      invFun := fun ζ ↦ decide (ζ.1 = 1)
      left_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          exact fun h ↦ by have h1 : (-1 : ℚ) = 1 := congrArg Units.val h; norm_num at h1
        · simp
      right_inv := fun ζ ↦ by
        rcases (mem_rootsOfUnity_two_rat_iff ζ.1).mp ζ.2 with h | h <;> (ext1; simp [h]) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
end DualNumberNormKernel
end PaperLib.NormTorus
