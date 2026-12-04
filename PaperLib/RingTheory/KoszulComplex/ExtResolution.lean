module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import PaperLib.RingTheory.KoszulComplex.SelfDuality
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.KoszulComplex.Regular

import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Data.ZMod.QuotientRing

/-!
# Koszul Complexes as Projective Resolutions and Cohomological Functoriality

For a commutative ring `R : Type u` and a finite tuple `x : Fin n → R`, every term
`⋀[R]^k (Fin n → R)` of the Koszul complex `TauCeti.koszulComplex (Fintype.linearCombination R x)`
is free and hence projective in `ModuleCat.{u} R`. When `x` is weakly regular, augmenting in degree
`0` by `exteriorPower.zeroEquiv` followed by the quotient projection onto
`R ⧸ Ideal.span (Set.range x)` yields an explicit projective resolution `extResolution x hx`,
identifying Koszul cohomology `H^i(Hom_R(K(x), N))` naturally with
`Ext^i_R(R ⧸ Ideal.span (Set.range x), N)` under standard Lean axioms.

Combining this resolution comparison with vanishing above rank `n`, Poincaré self-duality, and
top-degree cohomology identification establishes complete self-duality vanishing
`H^j(Hom_R(K(x), R)) = 0` for `j ≠ n` and `H^n(Hom_R(K(x), R)) ≃ₗ[R] R ⧸ Ideal.span (Set.range x)`
(whence `Ext^j_R(R ⧸ (x), R) = 0` for `j ≠ n` and `Ext^n_R(R ⧸ (x), R) ≅ R ⧸ (x)`). Moreover,
for any `R`-linear additive endofunctor `F : ModuleCat.{u} R ⥤ ModuleCat.{u} R`, evaluation and
coordinate projection yield a degreewise finite-free duality isomorphism
`homLinearFunctorIso` assembling into `koszulCochainFunctorIso`, natural in `F`.

## Main declarations

* `RingTheory.Koszul.koszulComplex_projective`: degreewise projectivity of `K(x)`.
* `RingTheory.Koszul.extResolutionπ`, `RingTheory.Koszul.extResolutionπ_quasiIso`,
  `RingTheory.Koszul.extResolution`, `RingTheory.Koszul.extResolution_complex`,
  `RingTheory.Koszul.extResolution_π_f_zero_apply`: explicit projective resolution of
  `R ⧸ Ideal.span (Set.range x)` for weakly regular `x`.
* `RingTheory.Koszul.cohomologyExtIso`, `RingTheory.Koszul.cohomologyExtIso_hom_naturality`,
  `RingTheory.Koszul.cohomologyExtIso_inv_naturality`: natural identification of Koszul
  cohomology with `Ext`.
* `RingTheory.Koszul.cohomology_isZero_of_lt`, `RingTheory.Koszul.cohomologySelf_isZero_of_ne`,
  `RingTheory.Koszul.cohomologySelfTopEquiv`, `RingTheory.Koszul.cohomologySelfTopIso`,
  `RingTheory.Koszul.extSelf_isZero_of_ne`, `RingTheory.Koszul.extSelfTopIso`: vanishing above
  length `n`, vanishing off top degree for `N = R`, and top-degree quotient identification.
* `RingTheory.Koszul.homLinearEvalMorphism`, `RingTheory.Koszul.homLinearFunctorMap`,
  `RingTheory.Koszul.homLinearFunctorIso`, `RingTheory.Koszul.koszulCochainFunctorIso`,
  `RingTheory.Koszul.koszulCochainFunctorIso_hom_naturality`,
  `RingTheory.Koszul.koszulCochainFunctorIso_inv_naturality`: natural commutation of `R`-linear
  additive endofunctors with Koszul cochains.
* Witnesses over `ℤ`: `RingTheory.Koszul.isRegular_singleton_two_int`,
  `RingTheory.Koszul.cohomologySelf_isZero_of_ne_one_int_two`,
  `RingTheory.Koszul.ext_isZero_of_ne_one_int_two`,
  `RingTheory.Koszul.cohomologySelfOneIntTwoEquiv`,
  `RingTheory.Koszul.nontrivial_cohomologySelf_one_int_two`,
  `RingTheory.Koszul.nontrivial_ext_one_int_two`.
-/

public section

noncomputable section

universe u

namespace RingTheory.Koszul

open CategoryTheory Limits Opposite CliffordAlgebra

section ProjectiveResolution

variable {R : Type u} [CommRing R]

/-- Every term `⋀[R]^k (Fin n → R)` of the Koszul complex of a finite tuple `x : Fin n → R` is a
projective object in `ModuleCat.{u} R`. -/
theorem koszulComplex_projective {n : ℕ} (x : Fin n → R) (k : ℕ) :
    CategoryTheory.Projective
      ((TauCeti.koszulComplex (Fintype.linearCombination R x)).X k) :=
  ModuleCat.projective_of_free ((Pi.basisFun R (Fin n)).exteriorPower k)

/-- The augmentation morphism from `TauCeti.koszulComplex (Fintype.linearCombination R x)` to the
degree-zero single complex of `R ⧸ Ideal.span (Set.range x)`, induced in degree `0` by
`exteriorPower.zeroEquiv` followed by the quotient map. -/
def extResolutionπ {n : ℕ} (x : Fin n → R) :
    TauCeti.koszulComplex (Fintype.linearCombination R x) ⟶
      (ChainComplex.single₀ (ModuleCat.{u} R)).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom
        ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range x))).toLinearMap.comp
          (exteriorPower.zeroEquiv R (Fin n → R)).toLinearMap),
      by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro u
        let u' : ⋀[R]^(0 + 1) (Fin n → R) := u
        have hcomp : ((TauCeti.koszulComplex (Fintype.linearCombination R x)).d 1 0 ≫
            ModuleCat.ofHom
              ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range x))).toLinearMap.comp
                (exteriorPower.zeroEquiv R (Fin n → R)).toLinearMap)).hom u =
            Ideal.Quotient.mk (Ideal.span (Set.range x))
              (exteriorPower.zeroEquiv R (Fin n → R)
                (((TauCeti.koszulComplex (Fintype.linearCombination R x)).d 1 0).hom u')) :=
          rfl
        rw [hcomp, TauCeti.koszulComplex_d_apply, TauCeti.zeroEquiv_koszulDifferential_zero,
          ModuleCat.hom_zero, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
        change _ ∈ Submodule.span R (Set.range x)
        rw [← Fintype.range_linearCombination R x]
        exact LinearMap.mem_range_self _ _⟩

/-- The degree-zero component of `extResolutionπ x` is the quotient projection composed with
`exteriorPower.zeroEquiv`. -/
theorem extResolutionπ_f_zero {n : ℕ} (x : Fin n → R) :
    (extResolutionπ x).f 0 =
      ModuleCat.ofHom
        ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range x))).toLinearMap.comp
          (exteriorPower.zeroEquiv R (Fin n → R)).toLinearMap) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- Evaluating the degree-zero component of `extResolutionπ x` on
`(exteriorPower.zeroEquiv R _).symm r` yields `Ideal.Quotient.mk (Ideal.span (Set.range x)) r`. -/
@[simp]
theorem extResolutionπ_f_zero_apply {n : ℕ} (x : Fin n → R) (r : R) :
    ConcreteCategory.hom
        (Y := ModuleCat.of R (R ⧸ Ideal.span (Set.range x)))
        ((extResolutionπ x).f 0)
        ((exteriorPower.zeroEquiv R (Fin n → R)).symm r) =
      Ideal.Quotient.mk (Ideal.span (Set.range x)) r := by
  rw [extResolutionπ_f_zero]
  change (Ideal.Quotient.mkₐ R (Ideal.span (Set.range x)))
    (exteriorPower.zeroEquiv R (Fin n → R) ((exteriorPower.zeroEquiv R (Fin n → R)).symm r)) = _
  rw [LinearEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- For a weakly regular tuple `x : Fin n → R`, the augmentation `extResolutionπ x` is a
quasi-isomorphism. -/
theorem extResolutionπ_quasiIso {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    QuasiIso (extResolutionπ x) := by
  refine ⟨fun i ↦ ?_⟩
  cases i with
  | zero =>
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let K := TauCeti.koszulComplex (Fintype.linearCombination R x)
    let Z := ModuleCat.of R (R ⧸ Ideal.span (Set.range x))
    let e₀ : K.homology 0 ≅ Z := (TauCeti.koszulComplex.homologyZeroEquivSpan x).toModuleIso
    let s₀ : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj Z).homology 0 ≅ Z :=
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Z
    have hcomm : HomologicalComplex.homologyMap (extResolutionπ x) 0 ≫ s₀.hom = e₀.hom := by
      rw [← cancel_epi (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv)]
      have hLHS : (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
          HomologicalComplex.homologyMap (extResolutionπ x) 0 ≫ s₀.hom =
          (extResolutionπ x).f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z).hom := by
        have hs : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj Z).isoHomologyι₀.inv ≫ s₀.hom =
            (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 Z).inv := by
          rw [← HomologicalComplex.homologyι_singleObjOpcyclesSelfIso_inv (ComplexShape.down ℕ) 0 Z,
            HomologicalComplex.isoHomologyι_inv_hom_id_assoc]
        rw [Category.assoc, ← Category.assoc (K.isoHomologyι₀.inv),
          ChainComplex.isoHomologyι₀_inv_naturality, Category.assoc, hs,
          HomologicalComplex.p_opcyclesMap_assoc,
          HomologicalComplex.pOpcycles_singleObjOpcyclesSelfIso_inv]
      rw [hLHS]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (y : ⋀[R]^0 (Fin n → R))
      have hy : y = (exteriorPower.zeroEquiv R (Fin n → R)).symm
          (exteriorPower.zeroEquiv R (Fin n → R) y) :=
        ((exteriorPower.zeroEquiv R (Fin n → R)).symm_apply_apply y).symm
      have hLHS' : ConcreteCategory.hom (Y := Z) ((extResolutionπ x).f 0) y =
          Ideal.Quotient.mk (Ideal.span (Set.range x))
            (exteriorPower.zeroEquiv R (Fin n → R) y) := by
        conv_lhs => rw [hy]
        exact extResolutionπ_f_zero_apply x _
      have hRHS : (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ e₀.hom) y =
          Ideal.Quotient.mk (Ideal.span (Set.range x))
            (exteriorPower.zeroEquiv R (Fin n → R) y) :=
        TauCeti.koszulComplex.homologyZeroEquivSpan_apply x y
      change ConcreteCategory.hom (Y := Z) ((extResolutionπ x).f 0) y =
        (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ e₀.hom) y
      exact hLHS'.trans hRHS.symm
    have heq : HomologicalComplex.homologyMap (extResolutionπ x) 0 = e₀.hom ≫ s₀.inv := by
      rw [← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  | succ k =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ k)]
    exact TauCeti.koszulComplex.exactAt_of_isWeaklyRegular x hx k

/-- For a weakly regular tuple `x : Fin n → R`, the Koszul complex
`TauCeti.koszulComplex (Fintype.linearCombination R x)` equipped with `extResolutionπ x` is a
projective resolution of `ModuleCat.of R (R ⧸ Ideal.span (Set.range x))`. -/
@[expose]
def extResolution {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    CategoryTheory.ProjectiveResolution
      (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) where
  complex := TauCeti.koszulComplex (Fintype.linearCombination R x)
  projective := koszulComplex_projective x
  π := extResolutionπ x
  quasiIso := extResolutionπ_quasiIso x hx

/-- The underlying chain complex of `extResolution x hx` is the Koszul complex of `x`. -/
@[simp]
theorem extResolution_complex {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (extResolution x hx).complex = TauCeti.koszulComplex (Fintype.linearCombination R x) :=
  rfl

/-- Evaluating the degree-zero augmentation map `(extResolution x hx).π.f 0` at
`(exteriorPower.zeroEquiv R (Fin n → R)).symm r` yields the quotient class
`Ideal.Quotient.mk (Ideal.span (Set.range x)) r`. -/
@[simp]
theorem extResolution_π_f_zero_apply {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (r : R) :
    ConcreteCategory.hom
        (X := (TauCeti.koszulComplex (Fintype.linearCombination R x)).X 0)
        (Y := ModuleCat.of R (R ⧸ Ideal.span (Set.range x)))
        ((extResolution x hx).π.f 0)
        ((exteriorPower.zeroEquiv R (Fin n → R)).symm r) =
      Ideal.Quotient.mk (Ideal.span (Set.range x)) r :=
  extResolutionπ_f_zero_apply x r

end ProjectiveResolution

section CohomologyAndExt

variable {R : Type u} [CommRing R]

/-- For a weakly regular tuple `x : Fin n → R` and any `N : ModuleCat.{u} R`, the `i`-th Koszul
cohomology of `K(x)` with coefficients in `N` is naturally isomorphic to
`Ext^i_R(R ⧸ Ideal.span (Set.range x), N)`. -/
def cohomologyExtIso {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (i : ℕ) (N : ModuleCat.{u} R) :
    ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R N).homology i ≅
      ((_root_.Ext R (ModuleCat.{u} R) i).obj
        (Opposite.op (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))))).obj N :=
  ((extResolution x hx).isoExt i N).symm

/-- Definitional unfolding of `cohomologyExtIso`. -/
theorem cohomologyExtIso_def {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (i : ℕ) (N : ModuleCat.{u} R) :
    cohomologyExtIso x hx i N = ((extResolution x hx).isoExt i N).symm :=
  (rfl)

private theorem linearYonedaObjMap_eq_homComplexFunctor_map
    (K : ChainComplex (ModuleCat.{u} R) ℕ) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    K.linearYonedaObjMap R g = (localCohomology.homComplexFunctor K).map g := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (a : K.X k ⟶ N)
  exact K.linearYonedaObjMap_f_hom_apply R g k a

private theorem isoExt_symm_inv_naturality {X : ModuleCat.{u} R}
    (P : CategoryTheory.ProjectiveResolution X) (i : ℕ) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    ((_root_.Ext R (ModuleCat.{u} R) i).obj (Opposite.op X)).map g ≫
        (P.isoExt i N').symm.inv =
      (P.isoExt i N).symm.inv ≫
        HomologicalComplex.homologyMap (P.complex.linearYonedaObjMap R g) i := by
  rw [linearYonedaObjMap_eq_homComplexFunctor_map]
  exact localCohomology.isoExt_hom_naturality_right P i g

/-- Naturality of `(cohomologyExtIso x hx i -).inv` in the coefficient module `N`. -/
@[reassoc]
theorem cohomologyExtIso_inv_naturality {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (i : ℕ) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((_root_.Ext R (ModuleCat.{u} R) i).obj
        (Opposite.op (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))))).map g ≫
        (cohomologyExtIso x hx i N').inv =
      (cohomologyExtIso x hx i N).inv ≫
        HomologicalComplex.homologyMap
          ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObjMap R g) i := by
  rw [cohomologyExtIso_def, cohomologyExtIso_def]
  exact isoExt_symm_inv_naturality (extResolution x hx) i g

/-- Naturality of `(cohomologyExtIso x hx i -).hom` in the coefficient module `N`. -/
@[reassoc]
theorem cohomologyExtIso_hom_naturality {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (i : ℕ) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    HomologicalComplex.homologyMap
        ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObjMap R g) i ≫
        (cohomologyExtIso x hx i N').hom =
      (cohomologyExtIso x hx i N).hom ≫
        ((_root_.Ext R (ModuleCat.{u} R) i).obj
          (Opposite.op (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))))).map g := by
  rw [← cancel_mono (cohomologyExtIso x hx i N').inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, cohomologyExtIso_inv_naturality, Iso.hom_inv_id_assoc]

/-- For an arbitrary tuple `x : Fin n → R` and any `N : ModuleCat.{u} R`, Koszul cohomology
vanishes in every degree `j` strictly above `n`. -/
theorem cohomology_isZero_of_lt {n : ℕ} (x : Fin n → R) (N : ModuleCat.{u} R)
    {j : ℕ} (hj : n < j) :
    Limits.IsZero (((TauCeti.koszulComplex
      (Fintype.linearCombination R x)).linearYonedaObj R N).homology j) := by
  have hsub : Subsingleton (⋀[R]^j (Fin n → R)) :=
    TauCeti.subsingleton_exteriorPower_of_lt (Pi.basisFun R (Fin n)) hj
  have hX : Subsingleton
      (((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R N).X j) :=
    ⟨fun f g ↦ by
      have hf : (f : ModuleCat.of R (⋀[R]^j (Fin n → R)) ⟶ N) =
          (g : ModuleCat.of R (⋀[R]^j (Fin n → R)) ⟶ N) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        have hv : v = 0 := hsub.elim v 0
        rw [hv]
        simp only [map_zero]
      exact hf⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.mpr hX)

/-- For a weakly regular tuple `x : Fin n → R`, the Koszul cohomology of `K(x)` with coefficients in
`R` vanishes in every degree `j ≠ n`. -/
theorem cohomologySelf_isZero_of_ne {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {j : ℕ} (hj : j ≠ n) :
    Limits.IsZero
      (((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
        (ModuleCat.of R R)).homology j) := by
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · let p' : ℕ := n - j - 1
    have hpq : (p' + 1) + j = n := by omega
    let φ := Fintype.linearCombination R x
    let e₁ := TauCeti.koszulPoincareHomologyEquiv (Pi.basisFun R (Fin n)) φ R hpq
    let e₂ := PaperLib.koszulModuleComplex.homologyUnitEquiv φ (p' + 1)
    have hex : (TauCeti.koszulComplex φ).ExactAt (p' + 1) :=
      TauCeti.koszulComplex.exactAt_of_isWeaklyRegular x hx p'
    have hzero : Limits.IsZero ((TauCeti.koszulComplex φ).homology (p' + 1)) := by
      rwa [← HomologicalComplex.exactAt_iff_isZero_homology]
    have hsub₁ : Subsingleton ((TauCeti.koszulComplex φ).homology (p' + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp hzero
    have hsub₂ : Subsingleton
        (((TauCeti.koszulComplex φ).linearYonedaObj R (ModuleCat.of R R)).homology j) :=
      (e₂.symm.trans e₁).toEquiv.subsingleton_congr.mp hsub₁
    exact ModuleCat.isZero_iff_subsingleton.mpr hsub₂
  · exact (hj rfl).elim
  · exact cohomology_isZero_of_lt x (ModuleCat.of R R) hgt

/-- For a weakly regular tuple `x : Fin n → R`, `Ext^j_R(R ⧸ Ideal.span (Set.range x), R)`
vanishes in every degree `j ≠ n`. -/
theorem extSelf_isZero_of_ne {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {j : ℕ} (hj : j ≠ n) :
    Limits.IsZero (((_root_.Ext R (ModuleCat.{u} R) j).obj
      (Opposite.op (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))))).obj
      (ModuleCat.of R R)) :=
  Limits.IsZero.of_iso (cohomologySelf_isZero_of_ne x hx hj) (cohomologyExtIso x hx j _).symm

/-- For an arbitrary tuple `x : Fin n → R`, the top Koszul cohomology `H^n(Hom_R(K(x), R))` is
`R`-linearly equivalent to `R ⧸ Ideal.span (Set.range x)`. -/
def cohomologySelfTopEquiv {n : ℕ} (x : Fin n → R) :
    ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
      (ModuleCat.of R R)).homology n ≃ₗ[R] (R ⧸ Ideal.span (Set.range x)) :=
  (TauCeti.koszulTopCohomologySpanQuotEquiv x R).trans
    (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top]))

/-- Definitional unfolding of `cohomologySelfTopEquiv`. -/
theorem cohomologySelfTopEquiv_def {n : ℕ} (x : Fin n → R) :
    cohomologySelfTopEquiv x =
      (TauCeti.koszulTopCohomologySpanQuotEquiv x R).trans
        (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])) :=
  (rfl)

/-- Categorical `ModuleCat.{u} R` isomorphism `H^n(Hom_R(K(x), R)) ≅ R ⧸ Ideal.span (Set.range x)`.
-/
def cohomologySelfTopIso {n : ℕ} (x : Fin n → R) :
    ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
      (ModuleCat.of R R)).homology n ≅ ModuleCat.of R (R ⧸ Ideal.span (Set.range x)) :=
  (cohomologySelfTopEquiv x).toModuleIso

/-- Definitional unfolding of `cohomologySelfTopIso`. -/
theorem cohomologySelfTopIso_def {n : ℕ} (x : Fin n → R) :
    cohomologySelfTopIso x = (cohomologySelfTopEquiv x).toModuleIso :=
  (rfl)

/-- Forward application of `cohomologySelfTopIso` agrees with `cohomologySelfTopEquiv`. -/
@[simp]
theorem cohomologySelfTopIso_hom_apply {n : ℕ} (x : Fin n → R)
    (z : ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
      (ModuleCat.of R R)).homology n) :
    (cohomologySelfTopIso x).hom z = cohomologySelfTopEquiv x z :=
  (rfl)

/-- Inverse application of `cohomologySelfTopIso` agrees with `(cohomologySelfTopEquiv x).symm`. -/
@[simp]
theorem cohomologySelfTopIso_inv_apply {n : ℕ} (x : Fin n → R)
    (q : R ⧸ Ideal.span (Set.range x)) :
    (cohomologySelfTopIso x).inv q = (cohomologySelfTopEquiv x).symm q :=
  (rfl)

/-- For a weakly regular tuple `x : Fin n → R`, `Ext^n_R(R ⧸ Ideal.span (Set.range x), R)` is
canonically isomorphic to `ModuleCat.of R (R ⧸ Ideal.span (Set.range x))`. -/
def extSelfTopIso {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    ((_root_.Ext R (ModuleCat.{u} R) n).obj
      (Opposite.op (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))))).obj
      (ModuleCat.of R R) ≅ ModuleCat.of R (R ⧸ Ideal.span (Set.range x)) :=
  (cohomologyExtIso x hx n (ModuleCat.of R R)).symm ≪≫ cohomologySelfTopIso x

end CohomologyAndExt

section LinearFunctorNaturality

variable {R : Type u} [CommRing R]

variable (R) in
/-- Evaluation at `p : P` as a morphism `ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R) ⟶
ModuleCat.of R R`. -/
def homLinearEvalMorphism (P : Type u) [AddCommGroup P] [Module R P] (p : P) :
    ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R) ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom
    { toFun := fun f ↦ f p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable (R) in
/-- Evaluation of `homLinearEvalMorphism R P p` on a morphism `f`. -/
@[simp]
theorem homLinearEvalMorphism_apply (P : Type u) [AddCommGroup P] [Module R P] (p : P)
    (f : ModuleCat.of R P ⟶ ModuleCat.of R R) :
    homLinearEvalMorphism R P p f = f p :=
  (rfl)

variable (R) in
/-- `homLinearEvalMorphism` is additive in the evaluation vector `p : P`. -/
theorem homLinearEvalMorphism_add (P : Type u) [AddCommGroup P] [Module R P] (p₁ p₂ : P) :
    homLinearEvalMorphism R P (p₁ + p₂) =
      homLinearEvalMorphism R P p₁ + homLinearEvalMorphism R P p₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : ModuleCat.of R P ⟶ ModuleCat.of R R)
  exact f.hom.map_add p₁ p₂

variable (R) in
/-- `homLinearEvalMorphism` is `R`-homogeneous in the evaluation vector `p : P`. -/
theorem homLinearEvalMorphism_smul (P : Type u) [AddCommGroup P] [Module R P] (c : R) (p : P) :
    homLinearEvalMorphism R P (c • p) = c • homLinearEvalMorphism R P p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : ModuleCat.of R P ⟶ ModuleCat.of R R)
  exact f.hom.map_smul c p

private def homLinearCoordMorphism {P : Type u} [AddCommGroup P] [Module R P] {κ : Type*}
    (b : Module.Basis κ R P) (k : κ) :
    ModuleCat.of R R ⟶ ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R) :=
  ModuleCat.ofHom
    { toFun := fun r ↦ r • ModuleCat.ofHom (b.coord k)
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
      map_smul' := fun c r ↦ smul_assoc c r _ }

private theorem homLinearEval_comp_coord_sum {P : Type u} [AddCommGroup P] [Module R P] {κ : Type*}
    [Fintype κ] (b : Module.Basis κ R P) :
    ∑ k : κ, homLinearEvalMorphism R P (b k) ≫ homLinearCoordMorphism b k =
      𝟙 (ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R)) := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : ModuleCat.of R P ⟶ ModuleCat.of R R)
  apply ModuleCat.hom_ext
  apply b.ext
  intro j
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply]
  change ∑ k : κ, (f.hom (b k) • b.coord k) (b j) = f.hom (b j)
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private theorem homLinearCoord_comp_eval {P : Type u} [AddCommGroup P] [Module R P] {κ : Type*}
    [DecidableEq κ] (b : Module.Basis κ R P) (k j : κ) :
    homLinearCoordMorphism b k ≫ homLinearEvalMorphism R P (b j) =
      if k = j then 𝟙 (ModuleCat.of R R) else 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (r : R)
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply]
    change (r • b.coord k) (b k) = r
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · simp only [hkj, ↓reduceIte, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    change (r • b.coord k) (b j) = 0
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Ne.symm hkj, ↓reduceIte, smul_eq_mul, mul_zero]

/-- Canonical evaluation morphism `F.obj (Hom_R(P, R)) ⟶ Hom_R(P, F.obj R)` sending `z` to
`p ↦ F.map (homLinearEvalMorphism R P p) z`. -/
def homLinearFunctorMap (P : Type u) [AddCommGroup P] [Module R P]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    F.obj (ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R)) ⟶
      ModuleCat.of R (ModuleCat.of R P ⟶ F.obj (ModuleCat.of R R)) :=
  ModuleCat.ofHom
    { toFun := fun z ↦ ModuleCat.ofHom
        { toFun := fun p ↦ F.map (homLinearEvalMorphism R P p) z
          map_add' := fun p₁ p₂ ↦ by
            rw [homLinearEvalMorphism_add, F.map_add]
            rfl
          map_smul' := fun c p ↦ by
            rw [homLinearEvalMorphism_smul, Functor.map_smul]
            rfl }
      map_add' := fun z₁ z₂ ↦ ModuleCat.hom_ext <| LinearMap.ext fun p ↦ by
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, map_add,
          ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' := fun c z ↦ ModuleCat.hom_ext <| LinearMap.ext fun p ↦ by
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- Evaluation of `homLinearFunctorMap P F` at `z` and `p : P`. -/
@[simp]
theorem homLinearFunctorMap_apply (P : Type u) [AddCommGroup P] [Module R P]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R]
    (z : F.obj (ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R))) (p : P) :
    (homLinearFunctorMap P F z) p = F.map (homLinearEvalMorphism R P p) z :=
  (rfl)

/-- Naturality of `homLinearFunctorMap` with respect to any
`d : ModuleCat.of R P' ⟶ ModuleCat.of R P`. -/
theorem homLinearFunctorMap_naturality {P P' : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup P'] [Module R P'] (d : ModuleCat.of R P' ⟶ ModuleCat.of R P)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    F.map (ModuleCat.ofHom (Linear.leftComp R (ModuleCat.of R R) d)) ≫
        homLinearFunctorMap P' F =
      homLinearFunctorMap P F ≫
        ModuleCat.ofHom (Linear.leftComp R (F.obj (ModuleCat.of R R)) d) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p'
  have hev : ModuleCat.ofHom (Linear.leftComp R (ModuleCat.of R R) d) ≫
      homLinearEvalMorphism R P' p' = homLinearEvalMorphism R P (d p') := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  change F.map (homLinearEvalMorphism R P' p')
      (F.map (ModuleCat.ofHom (Linear.leftComp R (ModuleCat.of R R) d)) z) =
    F.map (homLinearEvalMorphism R P (d p')) z
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, hev]

private theorem sum_moduleCat_hom_apply {X Y : ModuleCat.{u} R} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- For a finite basis `b : Module.Basis κ R P` and an `R`-linear additive endofunctor `F`,
`homLinearFunctorMap P F` is an isomorphism `F.obj (Hom_R(P, R)) ≅ Hom_R(P, F.obj R)`. -/
def homLinearFunctorIso {P : Type u} [AddCommGroup P] [Module R P] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R P) (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    F.obj (ModuleCat.of R (ModuleCat.of R P ⟶ ModuleCat.of R R)) ≅
      ModuleCat.of R (ModuleCat.of R P ⟶ F.obj (ModuleCat.of R R)) where
  hom := homLinearFunctorMap P F
  inv := ModuleCat.ofHom
    { toFun := fun g ↦ ∑ k : κ, F.map (homLinearCoordMorphism b k) (g (b k))
      map_add' := fun g₁ g₂ ↦ by
        simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply, map_smul,
          Finset.smul_sum] }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply]
    have hcomp : ∀ k : κ, F.map (homLinearCoordMorphism b k)
        (homLinearFunctorMap P F z (b k)) =
        F.map (homLinearEvalMorphism R P (b k) ≫ homLinearCoordMorphism b k) z := fun k ↦ by
      rw [homLinearFunctorMap_apply, ← ConcreteCategory.comp_apply, ← F.map_comp]
    simp_rw [hcomp]
    rw [← sum_moduleCat_hom_apply, ← F.map_sum, homLinearEval_comp_coord_sum, F.map_id]
    rfl
  inv_hom_id := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (g : ModuleCat.of R P ⟶ F.obj (ModuleCat.of R R))
    apply ModuleCat.hom_ext
    apply b.ext
    intro j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id,
      LinearMap.id_apply]
    change ∑ k : κ, F.map (homLinearEvalMorphism R P (b j))
        (F.map (homLinearCoordMorphism b k) (g (b k))) = g (b j)
    have hterm : ∀ k : κ, F.map (homLinearEvalMorphism R P (b j))
        (F.map (homLinearCoordMorphism b k) (g (b k))) =
        if k = j then g (b j) else 0 := fun k ↦ by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, homLinearCoord_comp_eval]
      split_ifs with hkj
      · subst hkj
        rw [F.map_id]
        rfl
      · rw [F.map_zero]
        rfl
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The forward morphism of `homLinearFunctorIso b F` is `homLinearFunctorMap P F`. -/
@[simp]
theorem homLinearFunctorIso_hom {P : Type u} [AddCommGroup P] [Module R P] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R P) (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    (homLinearFunctorIso b F).hom = homLinearFunctorMap P F :=
  (rfl)

/-- Naturality of `(homLinearFunctorIso _ F).hom` with respect to any morphism
`d : ModuleCat.of R P' ⟶ ModuleCat.of R P`. -/
theorem homLinearFunctorIso_hom_naturality {P P' : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup P'] [Module R P'] {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : Module.Basis κ R P) (b' : Module.Basis κ' R P')
    (d : ModuleCat.of R P' ⟶ ModuleCat.of R P)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    F.map (ModuleCat.ofHom (Linear.leftComp R (ModuleCat.of R R) d)) ≫
        (homLinearFunctorIso b' F).hom =
      (homLinearFunctorIso b F).hom ≫
        ModuleCat.ofHom (Linear.leftComp R (F.obj (ModuleCat.of R R)) d) :=
  homLinearFunctorMap_naturality d F

private theorem koszulCochainFunctorIso_comm {n : ℕ} (x : Fin n → R)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] (i : ℕ) :
    (homLinearFunctorIso ((Pi.basisFun R (Fin n)).exteriorPower i) F).hom ≫
        ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
          (F.obj (ModuleCat.of R R))).d i (i + 1) =
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
            (ModuleCat.of R R))).d i (i + 1) ≫
        (homLinearFunctorIso ((Pi.basisFun R (Fin n)).exteriorPower (i + 1)) F).hom := by
  let K := TauCeti.koszulComplex (Fintype.linearCombination R x)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (p : ⋀[R]^(i + 1) (Fin n → R))
  let dp : ⋀[R]^i (Fin n → R) := (K.d (i + 1) i).hom p
  have hev : (K.linearYonedaObj R (ModuleCat.of R R)).d i (i + 1) ≫
      homLinearEvalMorphism R (⋀[R]^(i + 1) (Fin n → R)) p =
      homLinearEvalMorphism R (⋀[R]^i (Fin n → R)) dp := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  have hF : F.map (homLinearEvalMorphism R (⋀[R]^i (Fin n → R)) dp) =
      F.map ((K.linearYonedaObj R (ModuleCat.of R R)).d i (i + 1)) ≫
        F.map (homLinearEvalMorphism R (⋀[R]^(i + 1) (Fin n → R)) p) :=
    (congrArg F.map hev.symm).trans (F.map_comp _ _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hF) z

/-- For any tuple `x : Fin n → R` and any `R`-linear additive endofunctor
`F : ModuleCat.{u} R ⥤ ModuleCat.{u} R`, applying `F` degreewise to `Hom_R(K(x), R)` is
canonically isomorphic as a cochain complex to `Hom_R(K(x), F(R))`. -/
def koszulCochainFunctorIso {n : ℕ} (x : Fin n → R)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
          (ModuleCat.of R R)) ≅
      (TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
        (F.obj (ModuleCat.of R R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ homLinearFunctorIso ((Pi.basisFun R (Fin n)).exteriorPower k) F)
    (fun i j hij ↦ by
      have heq : i + 1 = j := hij
      subst heq
      exact koszulCochainFunctorIso_comm x F i)

/-- Degreewise forward component of `koszulCochainFunctorIso`. -/
theorem koszulCochainFunctorIso_hom_f {n : ℕ} (x : Fin n → R)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] (k : ℕ) :
    (koszulCochainFunctorIso x F).hom.f k =
      (homLinearFunctorIso ((Pi.basisFun R (Fin n)).exteriorPower k) F).hom :=
  (rfl)

/-- Degreewise inverse component of `koszulCochainFunctorIso`. -/
theorem koszulCochainFunctorIso_inv_f {n : ℕ} (x : Fin n → R)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] (k : ℕ) :
    (koszulCochainFunctorIso x F).inv.f k =
      (homLinearFunctorIso ((Pi.basisFun R (Fin n)).exteriorPower k) F).inv :=
  (rfl)

/-- Degreewise component evaluation of `(koszulCochainFunctorIso x F).hom`. -/
@[simp]
theorem koszulCochainFunctorIso_hom_f_apply {n : ℕ} (x : Fin n → R)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R] (k : ℕ)
    (z : F.obj (((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
      (ModuleCat.of R R)).X k))
    (p : ⋀[R]^k (Fin n → R)) :
    ConcreteCategory.hom
        (X := ModuleCat.of R (⋀[R]^k (Fin n → R)))
        (Y := F.obj (ModuleCat.of R R))
        (ConcreteCategory.hom
          (X := F.obj (((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
            (ModuleCat.of R R)).X k))
          ((koszulCochainFunctorIso x F).hom.f k) z) p =
      F.map (homLinearEvalMorphism R (⋀[R]^k (Fin n → R)) p) z :=
  (rfl)

/-- Naturality of `(koszulCochainFunctorIso x -).hom` with respect to any natural transformation
`α : F ⟶ G` between `R`-linear additive endofunctors on `ModuleCat.{u} R`. -/
@[reassoc]
theorem koszulCochainFunctorIso_hom_naturality {n : ℕ} (x : Fin n → R)
    {F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [Functor.Additive F] [Functor.Linear R F]
    [Functor.Additive G] [Functor.Linear R G] (α : F ⟶ G) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
          ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
            (ModuleCat.of R R)) ≫
        (koszulCochainFunctorIso x G).hom =
      (koszulCochainFunctorIso x F).hom ≫
        (TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObjMap R
          (α.app (ModuleCat.of R R)) := by
  let K := TauCeti.koszulComplex (Fintype.linearCombination R x)
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (p : ⋀[R]^k (Fin n → R))
  have hLHS : (((((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
      (K.linearYonedaObj R (ModuleCat.of R R)) ≫
      (koszulCochainFunctorIso x G).hom).f k).hom z).hom p) =
      G.map (homLinearEvalMorphism R (⋀[R]^k (Fin n → R)) p) (α.app _ z) := rfl
  have hf := K.linearYonedaObjMap_f_hom_apply R (α.app (ModuleCat.of R R)) k
    (((koszulCochainFunctorIso x F).hom.f k).hom z)
  have hRHS : (((((koszulCochainFunctorIso x F).hom ≫
      K.linearYonedaObjMap R (α.app (ModuleCat.of R R))).f k).hom z).hom p) =
      α.app (ModuleCat.of R R)
        (F.map (homLinearEvalMorphism R (⋀[R]^k (Fin n → R)) p) z) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) p
  have hnat := ConcreteCategory.congr_hom
    (α.naturality (homLinearEvalMorphism R (⋀[R]^k (Fin n → R)) p)) z
  exact hLHS.trans (hnat.symm.trans hRHS.symm)

/-- Naturality of `(koszulCochainFunctorIso x -).inv` with respect to any natural transformation
`α : F ⟶ G` between `R`-linear additive endofunctors on `ModuleCat.{u} R`. -/
@[reassoc]
theorem koszulCochainFunctorIso_inv_naturality {n : ℕ} (x : Fin n → R)
    {F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [Functor.Additive F] [Functor.Linear R F]
    [Functor.Additive G] [Functor.Linear R G] (α : F ⟶ G) :
    (TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObjMap R
          (α.app (ModuleCat.of R R)) ≫
        (koszulCochainFunctorIso x G).inv =
      (koszulCochainFunctorIso x F).inv ≫
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
          ((TauCeti.koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
            (ModuleCat.of R R)) := by
  rw [← cancel_mono (koszulCochainFunctorIso x G).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, koszulCochainFunctorIso_hom_naturality,
    Iso.inv_hom_id_assoc]

end LinearFunctorNaturality

section Witnesses

open scoped Pointwise

/-- Over `ℤ`, the length-`1` tuple `![2]` is a regular sequence (`RingTheory.Sequence.IsRegular`).
-/
theorem isRegular_singleton_two_int :
    RingTheory.Sequence.IsRegular ℤ (List.ofFn (![2] : Fin 1 → ℤ)) := by
  rw [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    RingTheory.Sequence.isRegular_cons_iff]
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · change (2 : ℤ) * a = (2 : ℤ) * b at hab
    omega
  · have hnt : Nontrivial (QuotSMulTop (2 : ℤ) ℤ) := by
      refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
      have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
        rw [← Ideal.mul_top (Ideal.span {(2 : ℤ)}), ← Ideal.smul_eq_mul,
          Submodule.ideal_span_singleton_smul]
        exact htop.symm ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1
      omega
    exact @RingTheory.Sequence.IsRegular.nil ℤ (QuotSMulTop (2 : ℤ) ℤ) _ _ _ hnt

/-- Over `ℤ`, Koszul cohomology of `![2]` with coefficients in `ℤ` vanishes in every degree
`j ≠ 1`. -/
theorem cohomologySelf_isZero_of_ne_one_int_two {j : ℕ} (hj : j ≠ 1) :
    Limits.IsZero (((TauCeti.koszulComplex
      (Fintype.linearCombination ℤ (![2] : Fin 1 → ℤ))).linearYonedaObj ℤ
      (ModuleCat.of ℤ ℤ)).homology j) :=
  cohomologySelf_isZero_of_ne (![2] : Fin 1 → ℤ)
    isRegular_singleton_two_int.toIsWeaklyRegular hj

/-- Over `ℤ`, `Ext^j_ℤ(ℤ ⧸ (2), ℤ)` vanishes in every degree `j ≠ 1`. -/
theorem ext_isZero_of_ne_one_int_two {j : ℕ} (hj : j ≠ 1) :
    Limits.IsZero (((_root_.Ext ℤ (ModuleCat.{0} ℤ) j).obj
      (Opposite.op (ModuleCat.of ℤ
        (ℤ ⧸ Ideal.span (Set.range (![2] : Fin 1 → ℤ)))))).obj (ModuleCat.of ℤ ℤ)) :=
  extSelf_isZero_of_ne (![2] : Fin 1 → ℤ)
    isRegular_singleton_two_int.toIsWeaklyRegular hj

/-- Over `ℤ`, the degree-`1` Koszul cohomology of `![2]` with coefficients in `ℤ` is `ℤ`-linearly
equivalent to `ZMod 2`. -/
def cohomologySelfOneIntTwoEquiv :
    ((TauCeti.koszulComplex (Fintype.linearCombination ℤ (![2] : Fin 1 → ℤ))).linearYonedaObj ℤ
      (ModuleCat.of ℤ ℤ)).homology 1 ≃ₗ[ℤ] ZMod 2 :=
  (cohomologySelfTopEquiv (![2] : Fin 1 → ℤ)).trans <|
    (Submodule.quotEquivOfEq _ _ (by
      have hrange : Set.range (![2] : Fin 1 → ℤ) = {((2 : ℕ) : ℤ)} := by
        ext r
        simp
      rw [hrange])).trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv

/-- Over `ℤ`, the degree-`1` Koszul cohomology of `![2]` with coefficients in `ℤ` is nontrivial. -/
theorem nontrivial_cohomologySelf_one_int_two :
    Nontrivial (((TauCeti.koszulComplex
      (Fintype.linearCombination ℤ (![2] : Fin 1 → ℤ))).linearYonedaObj ℤ
      (ModuleCat.of ℤ ℤ)).homology 1) :=
  cohomologySelfOneIntTwoEquiv.toEquiv.nontrivial_congr.mpr inferInstance

/-- Over `ℤ`, `Ext^1_ℤ(ℤ ⧸ (2), ℤ)` is nontrivial. -/
theorem nontrivial_ext_one_int_two :
    Nontrivial (((_root_.Ext ℤ (ModuleCat.{0} ℤ) 1).obj
      (Opposite.op (ModuleCat.of ℤ
        (ℤ ⧸ Ideal.span (Set.range (![2] : Fin 1 → ℤ)))))).obj (ModuleCat.of ℤ ℤ)) :=
  (cohomologyExtIso (![2] : Fin 1 → ℤ) isRegular_singleton_two_int.toIsWeaklyRegular 1
    (ModuleCat.of ℤ ℤ)).toLinearEquiv.toEquiv.nontrivial_congr.mp
    nontrivial_cohomologySelf_one_int_two

end Witnesses

end RingTheory.Koszul
