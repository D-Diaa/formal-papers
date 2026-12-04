/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints

/-!
# Normalized Vélu Quotients, Galois Descent, and Dual-Isogeny Kernels

This file develops the pure elliptic-curve isogeny layer needed to build the algebraic Hecke
correspondence `Y₁(M; q)` and its dual-isogeny automorphism `w_q` over an arbitrary field `k`:

1. Base-change functoriality, point-map formula, and dual of `variableChangeIsogeny`.
2. Base-change functoriality of Vélu's quotient coordinates, curve, and isogeny (`veluX_map`,
   `veluY_map`, `veluCurve_map`, `veluIsogeny_map`) along any field homomorphism `f : F →+* K`.
3. Coprime-degree order preservation (`addOrderOf_pointMap_of_coprime`), the canonical Tate-normal
   Vélu quotient (`VeluTateQuotient`, `mkVeluTateQuotient`) with uniqueness (`veluTate_unique`),
   base-change functoriality (`VeluTateQuotient.map`), and Galois descent
   (`veluTate_galoisDescent`).
4. Over a separably closed field `L` in which a prime `q` is invertible, cyclic generation of the
   dual kernel (`exists_gen_dual_ker`) and identification of the double Vélu–Tate quotient with
   the diamond change of variables (`dual_veluTate_eq_diamond`).

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer GTM 106, 2009, Ch. III.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
open PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints

open scoped WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.VeluQuotientSpan

/-! ### 1. Variable-Change Isogenies: Base Change, Point Map, and Dual -/

/-- Base-change functoriality of `variableChangeIsogeny` along any field homomorphism
`f : F →+* K`. -/
theorem variableChangeIsogeny_map {F K : Type*} [Field F] [Field K]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (h : C • W₁ = W₂) (f : F →+* K) :
    let h' : C.map f • W₁.map f = W₂.map f := by rw [WeierstrassCurve.map_variableChange, h]
    (variableChangeIsogeny C h).map f = variableChangeIsogeny (C.map f) h' := by
  intro h'
  have hinv : (C.map f)⁻¹ = C⁻¹.map f := (map_inv (VariableChange.mapHom f) C).symm
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_of_X, variableChangeIsogeny_pullback,
      variableChangePullback_apply, FunctionField.map_algebraMap_coordinateRing,
      CoordinateRing.variableChangeEquiv_symm_of_X, _root_.map_add, _root_.map_mul, _root_.map_pow,
      CoordinateRing.map_of_X, CoordinateRing.map_algebraMap, hinv]
    simp [VariableChange.map]
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_root, variableChangeIsogeny_pullback,
      variableChangePullback_apply, FunctionField.map_algebraMap_coordinateRing,
      CoordinateRing.variableChangeEquiv_symm_root, _root_.map_add, _root_.map_mul, _root_.map_pow,
      CoordinateRing.map_of_X, CoordinateRing.map_root, CoordinateRing.map_algebraMap, hinv]
    simp [VariableChange.map]

/-- On rational points, `variableChangeIsogeny C h` acts as `(addEquivVariableChange W₁ C).symm`
followed by transport along `h : C • W₁ = W₂`. -/
theorem pointMap_variableChangeIsogeny {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange F) (h : C • W₁ = W₂) (P : W₁.toAffine.Point) :
    (Hom.ofIsogeny (variableChangeIsogeny C h)).pointMap P =
      pointCast h ((Point.addEquivVariableChange W₁ C).symm P) := by
  subst h
  rw [pointCast_refl]
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← Point.zero_def, Hom.pointMap_zero, map_zero]
  · set Q : (C • W₁).toAffine.Point := (Point.addEquivVariableChange W₁ C).symm (.some x y hP)
    have hQeq : Q = .some (((C⁻¹).u : F) ^ 2 * x + (C⁻¹).r)
        (((C⁻¹).u : F) ^ 3 * y + ((C⁻¹).u : F) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
        ((variableChange_nonsingular (C • W₁) C⁻¹ x y).mpr ((inv_smul_smul C W₁).symm ▸ hP)) := by
      simp [Q]
    rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny, variableChangeIsogeny_pullback,
      tautologicalPoint_variableChangePullback, genericPoint_eq_some,
      pointEquivVariableChange_symm_some, hQeq, Point.equivBaseChangeSelf_some,
      some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some]
    set v := (Place.ofPrime F W₁.toAffine.FunctionField (CoordinateRing.pointPlace hP.1)).valuation
    have hinv : (C.baseChange W₁.toAffine.FunctionField)⁻¹ =
        C⁻¹.baseChange W₁.toAffine.FunctionField :=
      (map_inv (VariableChange.mapHom (algebraMap F W₁.toAffine.FunctionField)) C).symm
    have hxlt : v (W₁.toAffine.genericX - algebraMap F W₁.toAffine.FunctionField x) < 1 :=
      valuation_pointPlace_genericX_sub_lt_one W₁.toAffine hP.1
    have hylt : v (W₁.toAffine.genericY - algebraMap F W₁.toAffine.FunctionField y) < 1 :=
      valuation_pointPlace_genericY_sub_lt_one W₁.toAffine hP.1
    have hconst : ∀ c : F, v (algebraMap F W₁.toAffine.FunctionField c) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one _
    have hmul_lt : ∀ (c : F) (z : W₁.toAffine.FunctionField), v z < 1 →
        v (algebraMap F W₁.toAffine.FunctionField c * z) < 1 := fun c z hz ↦ by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right (hconst c) zero_le).trans_lt (by simpa using hz)
    rw [hinv]
    simp only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
      VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass,
      map_add, map_mul, map_pow]
    constructor
    · have heq : algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 2 * W₁.toAffine.genericX +
          algebraMap F W₁.toAffine.FunctionField (C⁻¹).r -
          (algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 2 *
              algebraMap F W₁.toAffine.FunctionField x +
            algebraMap F W₁.toAffine.FunctionField (C⁻¹).r) =
          algebraMap F W₁.toAffine.FunctionField ((C⁻¹).u ^ 2) *
            (W₁.toAffine.genericX - algebraMap F W₁.toAffine.FunctionField x) := by
        rw [map_pow]; ring
      rw [heq]
      exact hmul_lt _ _ hxlt
    · have heq : algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 3 * W₁.toAffine.genericY +
          algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 2 *
            algebraMap F W₁.toAffine.FunctionField (C⁻¹).s * W₁.toAffine.genericX +
          algebraMap F W₁.toAffine.FunctionField (C⁻¹).t -
          (algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 3 *
              algebraMap F W₁.toAffine.FunctionField y +
            algebraMap F W₁.toAffine.FunctionField (C⁻¹).u ^ 2 *
              algebraMap F W₁.toAffine.FunctionField (C⁻¹).s *
              algebraMap F W₁.toAffine.FunctionField x +
            algebraMap F W₁.toAffine.FunctionField (C⁻¹).t) =
          algebraMap F W₁.toAffine.FunctionField ((C⁻¹).u ^ 3) *
              (W₁.toAffine.genericY - algebraMap F W₁.toAffine.FunctionField y) +
            algebraMap F W₁.toAffine.FunctionField ((C⁻¹).u ^ 2 * (C⁻¹).s) *
              (W₁.toAffine.genericX - algebraMap F W₁.toAffine.FunctionField x) := by
        rw [map_mul, map_pow, map_pow]; ring
      rw [heq]
      exact (v.map_add _ _).trans_lt (max_lt (hmul_lt _ _ hylt) (hmul_lt _ _ hxlt))

/-- The dual of `variableChangeIsogeny C h` is `variableChangeIsogeny C⁻¹ h'`. -/
@[simp]
theorem dual_variableChangeIsogeny {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange F) (h : C • W₁ = W₂) (h' : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C h).dual = variableChangeIsogeny C⁻¹ h' := by
  symm
  rw [eq_dual_iff_comp_eq, variableChangeIsogeny_inv_comp C h h']
  have h1 : mulByIntIsogenyOfNeZero W₁.toAffine
      (n := (variableChangeIsogeny C h).degree)
      (mod_cast (variableChangeIsogeny C h).degree_ne_zero) =
      mulByIntIsogenyOfNeZero W₁.toAffine (n := 1) one_ne_zero := by
    rw [mulByIntIsogeny_inj, degree_variableChangeIsogeny, Nat.cast_one]
  rw [h1, mulByIntIsogenyOfNeZero, mulByIntIsogeny_one]

/-- The pulled-back function field of a change-of-variables isogeny is the full function field. -/
private theorem fieldRange_variableChangeIsogeny {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).fieldPullback.fieldRange = ⊤ := by
  have hcomp : (variableChangeIsogeny C h).fieldPullback.comp
      (variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul])).fieldPullback =
      AlgHom.id F W₁.toAffine.FunctionField := by
    rw [← comp_fieldPullback, variableChangeIsogeny_inv_comp, id_fieldPullback]
  rw [eq_top_iff]
  intro z _
  exact AlgHom.mem_fieldRange.mpr
    ⟨(variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul])).fieldPullback z,
      AlgHom.congr_fun hcomp z⟩

/-- Every change-of-variables isogeny is separable. -/
private theorem isSeparable_variableChangeIsogeny {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (h : C • W₁ = W₂) :
    Algebra.IsSeparable (variableChangeIsogeny C h).fieldPullback.fieldRange
      W₁.toAffine.FunctionField := by
  rw [fieldRange_variableChangeIsogeny]
  refine ⟨fun x ↦ ?_⟩
  change (minpoly (⊤ : IntermediateField F W₁.toAffine.FunctionField) x).Separable
  have hx : x = algebraMap (⊤ : IntermediateField F W₁.toAffine.FunctionField)
      W₁.toAffine.FunctionField ⟨x, trivial⟩ := rfl
  rw [hx, minpoly.eq_X_sub_C]
  exact Polynomial.separable_X_sub_C

/-! ### 2. Base-Change Functoriality of Vélu's Quotient -/

/-- `Point.mapAlong` bundled as an additive group homomorphism between fields. -/
def pointMapAlongAddHom {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun P := P.mapAlong f f.injective
  map_zero' := Point.mapAlong_zero f f.injective
  map_add' P Q := Point.mapAlong_add f f.injective P Q

@[simp]
theorem pointMapAlongAddHom_apply {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (P : W.toAffine.Point) :
    pointMapAlongAddHom W f P = P.mapAlong f f.injective := by
  rfl

theorem pointMapAlongAddHom_injective {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K) :
    Function.Injective (pointMapAlongAddHom W f) :=
  Point.mapAlong_injective f f.injective

/-- The `y`-coordinate commutes with `Point.mapAlong`. -/
@[simp]
theorem yCoord_mapAlong {R S : Type*} [CommRing R] [CommRing S] {W : WeierstrassCurve R}
    (f : R →+* S) (hf : Function.Injective f) (P : W.toAffine.Point) :
    (P.mapAlong f hf).yCoord = f P.yCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Point.zero_def]
  · simp

/-- The image of a subgroup `Φ ≤ (W⁄F).Point` in `((W.map f)⁄K).Point` along `f : F →+* K`. -/
noncomputable def mapSubgroup {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) :
    AddSubgroup ((W.map f)⁄K).toAffine.Point :=
  Φ.map ((Point.equivBaseChangeSelf (W.map f).toAffine).toAddMonoidHom.comp
    ((pointMapAlongAddHom W f).comp (Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom))

/-- The additive isomorphism `Φ ≃+ mapSubgroup W f Φ`. -/
noncomputable def mapSubgroupEquiv {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) :
    Φ ≃+ mapSubgroup W f Φ :=
  AddSubgroup.equivMapOfInjective _ _
    ((Point.equivBaseChangeSelf _).injective.comp
      ((pointMapAlongAddHom_injective W f).comp (Point.equivBaseChangeSelf _).symm.injective))

instance finite_mapSubgroup {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    Finite (mapSubgroup W f Φ) :=
  Finite.of_equiv Φ (mapSubgroupEquiv W f Φ).toEquiv

@[simp]
theorem card_mapSubgroup {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) :
    Nat.card (mapSubgroup W f Φ) = Nat.card Φ :=
  (Nat.card_congr (mapSubgroupEquiv W f Φ).toEquiv).symm

/-- Transporting `zmultiples` along `f : F →+* K`. -/
theorem mapSubgroup_zmultiples {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Q : W.toAffine.Point) :
    mapSubgroup W f (AddSubgroup.zmultiples (Point.equivBaseChangeSelf W.toAffine Q)) =
      AddSubgroup.zmultiples
        (Point.equivBaseChangeSelf (W.map f).toAffine (Q.mapAlong f f.injective)) := by
  simp [mapSubgroup, AddMonoidHom.map_zmultiples]

/-- Vélu's `x`-coordinate commutes with arbitrary base change `f : F →+* K`. -/
theorem veluX_map {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    FunctionField.map W.toAffine f (veluX W.toAffine Φ) =
      veluX (W.map f).toAffine (mapSubgroup W f Φ) := by
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite (mapSubgroup W f Φ)
  rw [veluX_def, veluX_def, map_sub, map_sum, FunctionField.map_algebraMap, map_sum]
  congr 1
  · refine (Fintype.sum_equiv (mapSubgroupEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_)
    have hQ : ((mapSubgroupEquiv W f Φ).toEquiv Q : ((W.map f)⁄K).toAffine.Point) =
        Point.equivBaseChangeSelf (W.map f).toAffine
          (((Point.equivBaseChangeSelf W.toAffine).symm Q.1).mapAlong f f.injective) := rfl
    rw [hQ, ← FunctionField.map_genericX W.toAffine f, ← FunctionField.map_translation,
      AddEquiv.apply_symm_apply]
  · congr 1
    refine (Fintype.sum_equiv (mapSubgroupEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_)
    have hQ : ((mapSubgroupEquiv W f Φ).toEquiv Q : ((W.map f)⁄K).toAffine.Point) =
        Point.equivBaseChangeSelf (W.map f).toAffine
          (((Point.equivBaseChangeSelf W.toAffine).symm Q.1).mapAlong f f.injective) := rfl
    rw [hQ, Point.xCoord_equivBaseChangeSelf, Point.xCoord_mapAlong]
    congr 1
    conv_lhs => rw [← AddEquiv.apply_symm_apply (Point.equivBaseChangeSelf W.toAffine) Q.1]
    exact Point.xCoord_equivBaseChangeSelf _ _

/-- Vélu's `y`-coordinate commutes with arbitrary base change `f : F →+* K`. -/
theorem veluY_map {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    FunctionField.map W.toAffine f (veluY W.toAffine Φ) =
      veluY (W.map f).toAffine (mapSubgroup W f Φ) := by
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite (mapSubgroup W f Φ)
  rw [veluY_def, veluY_def, map_sub, map_sum, FunctionField.map_algebraMap, map_sum]
  congr 1
  · refine (Fintype.sum_equiv (mapSubgroupEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_)
    have hQ : ((mapSubgroupEquiv W f Φ).toEquiv Q : ((W.map f)⁄K).toAffine.Point) =
        Point.equivBaseChangeSelf (W.map f).toAffine
          (((Point.equivBaseChangeSelf W.toAffine).symm Q.1).mapAlong f f.injective) := rfl
    rw [hQ, ← FunctionField.map_genericY W.toAffine f, ← FunctionField.map_translation,
      AddEquiv.apply_symm_apply]
  · congr 1
    refine (Fintype.sum_equiv (mapSubgroupEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_)
    have hQ : ((mapSubgroupEquiv W f Φ).toEquiv Q : ((W.map f)⁄K).toAffine.Point) =
        Point.equivBaseChangeSelf (W.map f).toAffine
          (((Point.equivBaseChangeSelf W.toAffine).symm Q.1).mapAlong f f.injective) := rfl
    rw [hQ, Point.yCoord_equivBaseChangeSelf, yCoord_mapAlong]
    congr 1
    conv_lhs => rw [← AddEquiv.apply_symm_apply (Point.equivBaseChangeSelf W.toAffine) Q.1]
    exact Point.yCoord_equivBaseChangeSelf _ _

/-- Vélu's quotient curve commutes with arbitrary base change `f : F →+* K`. -/
theorem veluCurve_map {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    (veluCurve W.toAffine Φ).map f = veluCurve (W.map f).toAffine (mapSubgroup W f Φ) := by
  apply eq_veluCurve_of_equation
  have h := (equation_veluX_veluY W.toAffine Φ).map (FunctionField.map W.toAffine f)
  rw [veluX_map, veluY_map] at h
  have hmap : ((veluCurve W.toAffine Φ).map f).baseChange (W.map f).toAffine.FunctionField =
      ((veluCurve W.toAffine Φ).baseChange W.toAffine.FunctionField).map
        (FunctionField.map W.toAffine f) :=
    (FunctionField.map_map_algebraMap W.toAffine f (veluCurve W.toAffine Φ).toAffine).symm
  rwa [hmap]

/-- Vélu's quotient isogeny commutes with arbitrary base change `f : F →+* K`. -/
theorem veluIsogeny_map {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    let hV : (1 : VariableChange K) • (veluCurve W.toAffine Φ).map f =
        veluCurve (W.map f).toAffine (mapSubgroup W f Φ) := by
      rw [one_smul]; exact veluCurve_map W f Φ
    (variableChangeIsogeny 1 hV).comp ((veluIsogeny W.toAffine Φ).map f) =
      veluIsogeny (W.map f).toAffine (mapSubgroup W f Φ) := by
  intro hV
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · have h1 : ((variableChangeIsogeny 1 hV).comp ((veluIsogeny W.toAffine Φ).map f)).pullback
        (AdjoinRoot.of (veluCurve (W.map f).toAffine (mapSubgroup W f Φ)).toAffine.polynomial
          Polynomial.X) =
        ((veluIsogeny W.toAffine Φ).map f).pullback
          (AdjoinRoot.of ((veluCurve W.toAffine Φ).map f).toAffine.polynomial Polynomial.X) := by
      rw [comp_pullback, AlgHom.comp_apply, variableChangeIsogeny_pullback,
        variableChangePullback_apply, fieldPullback_algebraMap]
      congr 1
      rw [CoordinateRing.variableChangeEquiv_symm_of_X, inv_one]
      simp [VariableChange.one_def]
    rw [h1, Isogeny.map_pullback, CoordinatePullback.map_of_X,
      ← fieldPullback_algebraMap, ← AdjoinRoot.mk_C, ← genericX_def,
      fieldPullback_veluIsogeny_genericX, veluX_map, ← fieldPullback_veluIsogeny_genericX,
      genericX_def, AdjoinRoot.mk_C, fieldPullback_algebraMap]
  · have h1 : ((variableChangeIsogeny 1 hV).comp ((veluIsogeny W.toAffine Φ).map f)).pullback
        (AdjoinRoot.root (veluCurve (W.map f).toAffine (mapSubgroup W f Φ)).toAffine.polynomial) =
        ((veluIsogeny W.toAffine Φ).map f).pullback
          (AdjoinRoot.root ((veluCurve W.toAffine Φ).map f).toAffine.polynomial) := by
      rw [comp_pullback, AlgHom.comp_apply, variableChangeIsogeny_pullback,
        variableChangePullback_apply, fieldPullback_algebraMap]
      congr 1
      rw [CoordinateRing.variableChangeEquiv_symm_root, inv_one]
      simp [VariableChange.one_def]
    rw [h1, Isogeny.map_pullback, CoordinatePullback.map_root,
      ← fieldPullback_algebraMap, ← AdjoinRoot.mk_X, ← genericY_def,
      fieldPullback_veluIsogeny_genericY, veluY_map, ← fieldPullback_veluIsogeny_genericY,
      genericY_def, AdjoinRoot.mk_X, fieldPullback_algebraMap]

/-! ### 3. Coprime Order Preservation and Normalized Vélu–Tate Quotients -/

/-- An isogeny whose degree is coprime to `addOrderOf P` preserves the exact additive order of `P`.
-/
theorem addOrderOf_pointMap_of_coprime {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) {P : W₁.toAffine.Point}
    (hcop : Nat.Coprime φ.degree (addOrderOf P)) :
    addOrderOf ((Hom.ofIsogeny φ).pointMap P) = addOrderOf P := by
  set Q := (Hom.ofIsogeny φ).pointMap P
  have h1 : addOrderOf Q ∣ addOrderOf P := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have h := map_nsmul (Hom.ofIsogeny φ).pointMapHom (addOrderOf P) P
    rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply, addOrderOf_nsmul_eq_zero,
      Hom.pointMap_zero] at h
    exact h.symm
  have h2 : addOrderOf P ∣ addOrderOf Q := by
    have hdvd : addOrderOf P ∣ φ.degree * addOrderOf Q := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, ← pointMap_dual_pointMap φ]
      have h := map_nsmul (Hom.ofIsogeny φ).pointMapHom (addOrderOf Q) P
      rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply] at h
      rw [h, addOrderOf_nsmul_eq_zero, Hom.pointMap_zero]
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact Nat.dvd_antisymm h1 h2

/-- Data of the canonical Tate-normal Vélu quotient of `(W, P)` by a finite subgroup `Φ` of order
coprime to `M = addOrderOf P ≥ 4`. -/
structure VeluTateQuotient {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] where
  /-- First Tate parameter `a'` of the normalized quotient curve. -/
  a' : F
  /-- Second Tate parameter `b'` of the normalized quotient curve. -/
  b' : F
  isElliptic : (tateNormalForm a' b').IsElliptic
  /-- Unique variable change transforming `veluCurve W Φ` into `tateNormalForm a' b'`. -/
  change : VariableChange F
  change_smul : change • veluCurve W.toAffine Φ = tateNormalForm a' b'
  /-- Normalized Vélu–Tate quotient isogeny `W → tateNormalForm a' b'`. -/
  isogeny : Isogeny W.toAffine (tateNormalForm a' b').toAffine
  isogeny_eq : isogeny = (variableChangeIsogeny change change_smul).comp (veluIsogeny W.toAffine Φ)
  degree_eq : isogeny.degree = Nat.card Φ
  ker_eq : isogeny.ker = Φ
  isSeparable : Algebra.IsSeparable isogeny.fieldPullback.fieldRange W.toAffine.FunctionField
  pointMap_eq :
    (Hom.ofIsogeny isogeny).pointMap P = @tateZeroPoint _ _ a' b' isElliptic

/-- Construction of the canonical Tate-normal Vélu quotient of `(W, P)` by `Φ`. -/
noncomputable def mkVeluTateQuotient {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : W.toAffine.Point} {M : ℕ}
    (h4 : 4 ≤ M) (hordP : addOrderOf P = M)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (hcop : Nat.Coprime (Nat.card Φ) M) :
    VeluTateQuotient W P Φ := by
  let V := veluCurve W.toAffine Φ
  let φ := veluIsogeny W.toAffine Φ
  let Q := (Hom.ofIsogeny φ).pointMap P
  have hordQ : addOrderOf Q = M := by
    have hc : Nat.Coprime φ.degree (addOrderOf P) := by
      rw [degree_veluIsogeny, hordP]; exact hcop
    rw [addOrderOf_pointMap_of_coprime φ hc, hordP]
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hordQ; omega
  have h2Q : (2 : ℕ) • Q ≠ 0 := by
    intro h0; have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hordQ] at hd; exact absurd (Nat.le_of_dvd two_pos hd) (by omega)
  have h3Q : (3 : ℕ) • Q ≠ 0 := by
    intro h0; have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hordQ] at hd; exact absurd (Nat.le_of_dvd three_pos hd) (by omega)
  have hex : ∃ x y hxy, Q = .some x y hxy := by
    cases h : Q with
    | zero => exact (hQne h).elim
    | some x y hxy => exact ⟨x, y, hxy, rfl⟩
  let xQ := hex.choose
  let yQ := hex.choose_spec.choose
  let hxyQ := hex.choose_spec.choose_spec.choose
  have hQsome : Q = .some xQ yQ hxyQ := hex.choose_spec.choose_spec.choose_spec
  have h2s : (2 : ℕ) • (Point.some xQ yQ hxyQ) ≠ 0 := hQsome ▸ h2Q
  have h3s : (3 : ℕ) • (Point.some xQ yQ hxyQ) ≠ 0 := hQsome ▸ h3Q
  have hU := isUnit_ψ₂_and_Ψ₃_of_two_three_smul_ne_zero V hxyQ h2s h3s
  let C := toTateNormalForm hU.1 hU.2
  have hCsmul := toTateNormalForm_smul hU.1 hU.2 hxyQ.1
  set a' := V.Ψ₃.eval xQ * ↑hU.1.unit⁻¹ ^ 3 * (V.a₁ + 2 * C.s)
  set b' := V.Ψ₃.eval xQ ^ 3 * ↑hU.1.unit⁻¹ ^ 8
  have hEll : (tateNormalForm a' b').IsElliptic := by rw [← hCsmul]; infer_instance
  let ψ := (variableChangeIsogeny C hCsmul).comp φ
  have hdeg : ψ.degree = Nat.card Φ := by
    rw [degree_comp, degree_variableChangeIsogeny, one_mul, degree_veluIsogeny]
  have hsep : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (isSeparable_comp_iff (variableChangeIsogeny C hCsmul) φ).mpr
      ⟨isSeparable_variableChangeIsogeny C hCsmul, inferInstance⟩
  have hker : ψ.ker = Φ := by
    have hfr : ψ.fieldPullback.fieldRange = φ.fieldPullback.fieldRange := by
      have h1 := fieldRange_variableChangeIsogeny C hCsmul
      ext z
      rw [comp_fieldPullback, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨u, rfl⟩ := AlgHom.mem_fieldRange.mp (h1.symm ▸ (trivial : w ∈ ⊤))
        exact ⟨u, rfl⟩
    rw [Isogeny.ker_def, hfr, ← Isogeny.ker_def, ker_veluIsogeny]
  have hpt : (Hom.ofIsogeny ψ).pointMap P = tateZeroPoint (a := a') (b := b') := by
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, pointMap_variableChangeIsogeny C hCsmul]
    apply (pointCast hCsmul.symm).injective
    rw [pointCast_trans, pointCast_refl]
    apply (Point.addEquivVariableChange V C).injective
    rw [AddEquiv.apply_symm_apply]
    refine hQsome.trans ?_
    rw [Point.coe_addEquivVariableChange, tateZeroPoint_eq, pointCast_some,
      Point.equivVariableChange_some]
    simp [C, xQ, yQ]
  exact
    { a' := a'
      b' := b'
      isElliptic := hEll
      change := C
      change_smul := hCsmul
      isogeny := ψ
      isogeny_eq := rfl
      degree_eq := hdeg
      ker_eq := hker
      isSeparable := hsep
      pointMap_eq := hpt }

/-- **Uniqueness of the normalized Vélu–Tate quotient**: any change of variables sending
`veluCurve W Φ` to a Tate normal form and carrying `(veluIsogeny W Φ)(P)` to `(0, 0)` agrees
with `q.change`, `q.a'`, `q.b'`. -/
theorem veluTate_unique {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} [W.IsElliptic] {P : W.toAffine.Point}
    {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q₁ q₂ : VeluTateQuotient W P Φ) :
    q₁.change = q₂.change ∧ q₁.a' = q₂.a' ∧ q₁.b' = q₂.b' := by
  let _ := q₁.isElliptic
  let _ := q₂.isElliptic
  set V := veluCurve W.toAffine Φ
  set Q := (Hom.ofIsogeny (veluIsogeny W.toAffine Φ)).pointMap P
  have hQ_of (q : VeluTateQuotient W P Φ) :
      let _ := q.isElliptic
      Point.equivVariableChange V q.change
        (pointCast q.change_smul.symm (tateZeroPoint (a := q.a') (b := q.b'))) = Q := by
    let _ := q.isElliptic
    have h := q.pointMap_eq
    rw [q.isogeny_eq, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      pointMap_variableChangeIsogeny] at h
    have h1 := congrArg (pointCast q.change_smul.symm) h
    rw [pointCast_trans, pointCast_refl] at h1
    have h2 := congrArg (Point.addEquivVariableChange V q.change) h1
    rw [AddEquiv.apply_symm_apply, Point.coe_addEquivVariableChange] at h2
    exact h2.symm
  have hsome_of (q : VeluTateQuotient W P Φ) :
      let _ := q.isElliptic
      ∃ hns : V.toAffine.Nonsingular q.change.r q.change.t,
        Point.equivVariableChange V q.change
          (pointCast q.change_smul.symm (tateZeroPoint (a := q.a') (b := q.b'))) =
          Point.some q.change.r q.change.t hns := by
    let _ := q.isElliptic
    have h0 : (tateNormalForm q.a' q.b').toAffine.Nonsingular 0 0 :=
      nonsingular_tateNormalForm_zero q.a'
        (isUnit_of_isUnit_tateNormalForm_Δ (tateNormalForm q.a' q.b').isUnit_Δ).ne_zero
    have h0' : (q.change • V).toAffine.Nonsingular 0 0 := q.change_smul.symm ▸ h0
    have hns : V.toAffine.Nonsingular q.change.r q.change.t := by
      simpa using (variableChange_nonsingular V q.change 0 0).mpr h0'
    refine ⟨hns, ?_⟩
    rw [tateZeroPoint_eq, pointCast_some, Point.equivVariableChange_some]
    simp
  obtain ⟨hns1, h1s⟩ := hsome_of q₁
  obtain ⟨hns2, h2s⟩ := hsome_of q₂
  have heq : (Point.some q₁.change.r q₁.change.t hns1 : V.toAffine.Point) =
      Point.some q₂.change.r q₂.change.t hns2 :=
    h1s.symm.trans ((hQ_of q₁).trans ((hQ_of q₂).symm.trans h2s))
  injection heq with hr ht
  have hex := (exists_variableChange_tateNormalForm_iff (W := V) (x := q₁.change.r)
    (y := q₁.change.t)).mp ⟨q₁.change, rfl, rfl, q₁.a', q₁.b', q₁.change_smul⟩
  have hC1 := eq_toTateNormalForm hex.2.1 hex.2.2 rfl rfl q₁.change_smul
  have hC2 := eq_toTateNormalForm hex.2.1 hex.2.2 hr.symm ht.symm q₂.change_smul
  have hC : q₁.change = q₂.change := hC1.trans hC2.symm
  have hW : tateNormalForm q₁.a' q₁.b' = tateNormalForm q₂.a' q₂.b' := by
    rw [← q₁.change_smul, hC, q₂.change_smul]
  refine ⟨hC, ?_, ?_⟩
  · simpa using congrArg WeierstrassCurve.a₁ hW
  · simpa using congrArg WeierstrassCurve.a₃ hW

/-- Base-change functoriality of `VeluTateQuotient` along any field homomorphism `f : F →+* K`. -/
noncomputable def VeluTateQuotient.map {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] {W : WeierstrassCurve F} [W.IsElliptic]
    {P : W.toAffine.Point} {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q : VeluTateQuotient W P Φ) (f : F →+* K) :
    VeluTateQuotient (W.map f) (P.mapAlong f f.injective) (mapSubgroup W f Φ) := by
  let := q.isElliptic
  have hEll : (tateNormalForm (f q.a') (f q.b')).IsElliptic := by
    rw [← map_tateNormalForm]; infer_instance
  have hV : (veluCurve W.toAffine Φ).map f = veluCurve (W.map f).toAffine (mapSubgroup W f Φ) :=
    veluCurve_map W f Φ
  have hCsmul : q.change.map f • veluCurve (W.map f).toAffine (mapSubgroup W f Φ) =
      tateNormalForm (f q.a') (f q.b') := by
    rw [← hV, WeierstrassCurve.map_variableChange, q.change_smul, map_tateNormalForm]
  have hWmap : (tateNormalForm q.a' q.b').map f = tateNormalForm (f q.a') (f q.b') :=
    map_tateNormalForm q.a' q.b' f
  let ψK : Isogeny (W.map f).toAffine (tateNormalForm (f q.a') (f q.b')).toAffine :=
    (variableChangeIsogeny (q.change.map f) hCsmul).comp
      (veluIsogeny (W.map f).toAffine (mapSubgroup W f Φ))
  have hψ_eq : (variableChangeIsogeny 1 (by rw [one_smul]; exact hWmap)).comp (q.isogeny.map f) =
      ψK := by
    have hV1 : (1 : VariableChange K) • (veluCurve W.toAffine Φ).map f =
        veluCurve (W.map f).toAffine (mapSubgroup W f Φ) := by rw [one_smul]; exact hV
    have h1 := variableChangeIsogeny_map q.change q.change_smul f
    have h2 := veluIsogeny_map W f Φ
    rw [q.isogeny_eq, Isogeny.comp_map, h1, ← comp_assoc, variableChangeIsogeny_comp]
    have h3 : (variableChangeIsogeny (q.change.map f) hCsmul).comp (variableChangeIsogeny 1 hV1) =
        variableChangeIsogeny (1 * q.change.map f)
          (by rw [one_mul, WeierstrassCurve.map_variableChange, q.change_smul, hWmap]) := by
      rw [variableChangeIsogeny_comp]
      exact (variableChangeIsogeny_inj _ _ _ _).mpr (by rw [mul_one, one_mul])
    rw [← h3, comp_assoc, h2]
  have hpt : (Hom.ofIsogeny ψK).pointMap (P.mapAlong f f.injective) =
      tateZeroPoint (a := f q.a') (b := f q.b') := by
    rw [← hψ_eq, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, ← Hom.ofIsogeny_map,
      Hom.pointMap_map, q.pointMap_eq, pointMap_variableChangeIsogeny,
      Point.coe_addEquivVariableChange_symm, tateZeroPoint_eq, Point.mapAlong_some,
      Point.equivVariableChange_symm_some, pointCast_some]
    simp only [tateZeroPoint_eq, Point.some.injEq]
    rw [inv_one]
    simp [VariableChange.one_def]
  have hdeg : ψK.degree = Nat.card (mapSubgroup W f Φ) := by
    rw [degree_comp, degree_variableChangeIsogeny, one_mul, degree_veluIsogeny]
  have hsep : Algebra.IsSeparable ψK.fieldPullback.fieldRange (W.map f).toAffine.FunctionField :=
    (isSeparable_comp_iff _ _).mpr ⟨isSeparable_variableChangeIsogeny _ _, inferInstance⟩
  have hker : ψK.ker = mapSubgroup W f Φ := by
    have hfr : ψK.fieldPullback.fieldRange =
        (veluIsogeny (W.map f).toAffine (mapSubgroup W f Φ)).fieldPullback.fieldRange := by
      have h1 := fieldRange_variableChangeIsogeny (q.change.map f) hCsmul
      ext z
      rw [comp_fieldPullback, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨u, rfl⟩ := AlgHom.mem_fieldRange.mp (h1.symm ▸ (trivial : w ∈ ⊤))
        exact ⟨u, rfl⟩
    rw [Isogeny.ker_def, hfr, ← Isogeny.ker_def, ker_veluIsogeny]
  exact
    { a' := f q.a'
      b' := f q.b'
      isElliptic := hEll
      change := q.change.map f
      change_smul := hCsmul
      isogeny := ψK
      isogeny_eq := rfl
      degree_eq := hdeg
      ker_eq := hker
      isSeparable := hsep
      pointMap_eq := hpt }

@[simp]
theorem VeluTateQuotient.map_a' {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] {W : WeierstrassCurve F} [W.IsElliptic]
    {P : W.toAffine.Point} {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q : VeluTateQuotient W P Φ) (f : F →+* K) : (q.map f).a' = f q.a' := by
  rfl

@[simp]
theorem VeluTateQuotient.map_b' {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] {W : WeierstrassCurve F} [W.IsElliptic]
    {P : W.toAffine.Point} {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q : VeluTateQuotient W P Φ) (f : F →+* K) : (q.map f).b' = f q.b' := by
  rfl

@[simp]
theorem VeluTateQuotient.map_change {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] {W : WeierstrassCurve F} [W.IsElliptic]
    {P : W.toAffine.Point} {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q : VeluTateQuotient W P Φ) (f : F →+* K) : (q.map f).change = q.change.map f := by
  rfl

/-- **Galois descent of the normalized Vélu–Tate quotient**: if `K / E` is Galois, `(W, P)` is
defined over `E` with `addOrderOf P = M ≥ 4`, and `Φ ≤ W(K)` is a finite `Gal(K / E)`-stable
subgroup of order coprime to `M`, then the normalized Vélu–Tate quotient `(tateNormalForm a' b', ψ)`
descends to `E`. -/
theorem veluTate_galoisDescent {E K : Type*} [Field E] [Field K] [Algebra E K] [IsGalois E K]
    [DecidableEq E] [DecidableEq K] (W : WeierstrassCurve E) [W.IsElliptic]
    {P : W.toAffine.Point} {M : ℕ} (h4 : 4 ≤ M) (hordP : addOrderOf P = M)
    (Φ : AddSubgroup ((W⁄K)⁄K).toAffine.Point) [Finite Φ]
    (hcop : Nat.Coprime (Nat.card Φ) M)
    (hΦ : ∀ σ : K ≃ₐ[E] K, ∀ R : (W⁄K).toAffine.Point,
      Point.equivBaseChangeSelf (W⁄K).toAffine R ∈ Φ →
      Point.equivBaseChangeSelf (W⁄K).toAffine
        (Multiplicative.toAdd (W.pointGaloisAction σ) R) ∈ Φ) :
    ∃ (a' b' : E) (_ : (tateNormalForm a' b').IsElliptic)
      (ψ : Isogeny W.toAffine (tateNormalForm a' b').toAffine),
      ψ.degree = Nat.card Φ ∧
      (Hom.ofIsogeny ψ).pointMap P = tateZeroPoint (a := a') (b := b') ∧
      addOrderOf (tateZeroPoint (a := a') (b := b')) = M ∧
      ∃ (C : VariableChange K)
        (hC : C • veluCurve (W⁄K).toAffine Φ = (tateNormalForm a' b')⁄K),
        ψ.map (algebraMap E K) =
          (variableChangeIsogeny C hC).comp (veluIsogeny (W⁄K).toAffine Φ) := by
  let PK : (W⁄K).toAffine.Point := P.mapAlong (algebraMap E K) (algebraMap E K).injective
  have hordPK : addOrderOf PK = M := by
    have h1 := addOrderOf_injective (pointMapAlongAddHom W (algebraMap E K))
      (pointMapAlongAddHom_injective W (algebraMap E K)) P
    exact h1.trans hordP
  let qK : VeluTateQuotient (W⁄K) PK Φ := mkVeluTateQuotient (W⁄K) h4 hordPK Φ hcop
  have hfix : ∀ σ : K ≃ₐ[E] K,
      qK.change.map (σ : K →+* K) = qK.change ∧ σ qK.a' = qK.a' ∧ σ qK.b' = qK.b' := by
    intro σ
    have hWσ : (W⁄K).map (σ : K →+* K) = W⁄K := W.map_baseChange σ.toAlgHom
    have hPKσ : PK.mapAlong (σ : K →+* K) (σ : K →+* K).injective =
        pointCast hWσ.symm PK := by
      rcases P with _ | ⟨x, y, hxy⟩
      · have h0 : PK = 0 := by
          change Point.mapAlong (algebraMap E K) (algebraMap E K).injective 0 = 0
          exact Point.mapAlong_zero _ _
        rw [h0, Point.mapAlong_zero, map_zero]
      · obtain ⟨hxy', hs⟩ :
            ∃ hxy' : (W⁄K).toAffine.Nonsingular (algebraMap E K x) (algebraMap E K y),
              PK = Point.some (algebraMap E K x) (algebraMap E K y) hxy' :=
          ⟨_, Point.mapAlong_some (algebraMap E K) (algebraMap E K).injective hxy⟩
        rw [hs, Point.mapAlong_some, pointCast_some]
        simp only [RingHom.coe_coe, AlgEquiv.commutes]
    have hΦσ : mapSubgroup (W⁄K) (σ : K →+* K) Φ =
        Φ.map (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ (V⁄K).toAffine.Point)
          hWσ.symm).toAddMonoidHom := by
      have hcast_eq : ∀ (V : WeierstrassCurve K) (e : V = W⁄K) (T : V.toAffine.Point),
          AddEquiv.cast (M := fun U : WeierstrassCurve K ↦ (U⁄K).toAffine.Point) e.symm
              (Point.equivBaseChangeSelf (W⁄K).toAffine (pointCast e T)) =
            Point.equivBaseChangeSelf V.toAffine T := by
        rintro _ rfl T; rfl
      ext R
      simp only [mapSubgroup, AddSubgroup.mem_map, AddMonoidHom.coe_comp, Function.comp_apply,
        AddEquiv.coe_toAddMonoidHom, pointMapAlongAddHom_apply]
      constructor
      · rintro ⟨S, hS, rfl⟩
        have hS' : Point.equivBaseChangeSelf (W⁄K).toAffine
            (Multiplicative.toAdd (W.pointGaloisAction σ)
              ((Point.equivBaseChangeSelf (W⁄K).toAffine).symm S)) ∈ Φ :=
          hΦ σ _ (by simpa using hS)
        refine ⟨_, hS', ?_⟩
        rw [pointGaloisAction_apply, Point.map_eq_cast_mapAlong]
        exact hcast_eq ((W⁄K).map (σ : K →+* K)) hWσ _
      · rintro ⟨S, hS, rfl⟩
        have hS' : Point.equivBaseChangeSelf (W⁄K).toAffine
            (Multiplicative.toAdd (W.pointGaloisAction σ.symm)
              ((Point.equivBaseChangeSelf (W⁄K).toAffine).symm S)) ∈ Φ :=
          hΦ σ.symm _ (by simpa using hS)
        refine ⟨_, hS', ?_⟩
        rw [AddEquiv.symm_apply_apply, pointGaloisAction_apply, Point.map_eq_cast_mapAlong]
        have hback : Point.mapAlong (σ : K →+* K) (σ : K →+* K).injective
            (cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point)
                (W.map_baseChange σ.symm.toAlgHom))
              (Point.mapAlong (σ.symm.toAlgHom : K →+* K) (σ.symm.toAlgHom : K →+* K).injective
                ((Point.equivBaseChangeSelf (W⁄K).toAffine).symm S))) =
            pointCast hWσ.symm ((Point.equivBaseChangeSelf (W⁄K).toAffine).symm S) := by
          generalize (Point.equivBaseChangeSelf (W⁄K).toAffine).symm S = T
          rcases T with _ | ⟨x, y, hxy⟩
          · rw [← Point.zero_def, Point.mapAlong_zero,
              Point.cast_zero (W.map_baseChange σ.symm.toAlgHom),
              Point.mapAlong_zero, map_zero]
          · rw [Point.mapAlong_some, Point.cast_some (W.map_baseChange σ.symm.toAlgHom),
              Point.mapAlong_some, pointCast_some]
            simp only [RingHom.coe_coe, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        rw [hback, ← hcast_eq ((W⁄K).map (σ : K →+* K)) hWσ, pointCast_trans, pointCast_refl,
          AddEquiv.apply_symm_apply]
    have haux : ∀ (V : WeierstrassCurve K) [V.IsElliptic] (e : (W⁄K).map (σ : K →+* K) = V)
        (PV : V.toAffine.Point),
        PK.mapAlong (σ : K →+* K) (σ : K →+* K).injective = pointCast e.symm PV →
        ∀ (ΦV : AddSubgroup (V⁄K).toAffine.Point) [Finite ΦV],
        mapSubgroup (W⁄K) (σ : K →+* K) Φ =
          ΦV.map (AddEquiv.cast (M := fun U : WeierstrassCurve K ↦ (U⁄K).toAffine.Point)
            e.symm).toAddMonoidHom →
        ∀ (qV : VeluTateQuotient V PV ΦV),
        qK.change.map (σ : K →+* K) = qV.change ∧ σ qK.a' = qV.a' ∧ σ qK.b' = qV.b' := by
      rintro V _ rfl PV hPV ΦV _ hΦV qV
      have hPV' : PK.mapAlong (σ : K →+* K) (σ : K →+* K).injective = PV := by
        simpa [pointCast_refl] using hPV
      have hΦV' : mapSubgroup (W⁄K) (σ : K →+* K) Φ = ΦV := by
        ext x; simpa using SetLike.ext_iff.mp hΦV x
      subst hPV' hΦV'
      simpa using veluTate_unique (qK.map (σ : K →+* K)) qV
    exact haux (W⁄K) hWσ PK hPKσ Φ hΦσ qK
  obtain ⟨a', ha'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed qK.a').mpr
    fun σ ↦ (hfix σ).2.1
  obtain ⟨b', hb'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed qK.b').mpr
    fun σ ↦ (hfix σ).2.2
  have hW'K : (tateNormalForm a' b')⁄K = tateNormalForm qK.a' qK.b' := by
    change (tateNormalForm a' b').map (algebraMap E K) = tateNormalForm qK.a' qK.b'
    rw [map_tateNormalForm, ha', hb']
  have hEll' : (tateNormalForm a' b').IsElliptic := by
    have hΔ : IsUnit (algebraMap E K (tateNormalForm a' b').Δ) := by
      rw [← map_Δ]
      change IsUnit ((tateNormalForm a' b')⁄K).Δ
      rw [hW'K]
      exact qK.isElliptic.isUnit
    exact ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hΔ.ne_zero (by rw [h0, map_zero])⟩
  have hC : qK.change • veluCurve (W⁄K).toAffine Φ = (tateNormalForm a' b')⁄K :=
    qK.change_smul.trans hW'K.symm
  let ψK : Isogeny (W⁄K).toAffine ((tateNormalForm a' b')⁄K).toAffine :=
    (variableChangeIsogeny qK.change hC).comp (veluIsogeny (W⁄K).toAffine Φ)
  have hequiv : ∀ (σ : K ≃ₐ[E] K) (z : ((tateNormalForm a' b')⁄K).toAffine.FunctionField),
      W.functionFieldGaloisAction σ (ψK.fieldPullback z) =
        ψK.fieldPullback ((tateNormalForm a' b').functionFieldGaloisAction σ z) := by
    intro σ
    have hCσ : qK.change.map (σ : K →+* K) = qK.change := (hfix σ).1
    have hCinv : qK.change⁻¹.map (σ : K →+* K) = qK.change⁻¹ := by
      have h1 := map_inv (VariableChange.mapHom (σ : K →+* K)) qK.change
      change qK.change⁻¹.map (σ : K →+* K) = (qK.change.map (σ : K →+* K))⁻¹ at h1
      rw [h1, hCσ]
    have hu : σ ((qK.change⁻¹).u : K) = ((qK.change⁻¹).u : K) :=
      congrArg (fun D : VariableChange K ↦ (D.u : K)) hCinv
    have hr : σ (qK.change⁻¹).r = (qK.change⁻¹).r := congrArg VariableChange.r hCinv
    have hs : σ (qK.change⁻¹).s = (qK.change⁻¹).s := congrArg VariableChange.s hCinv
    have ht : σ (qK.change⁻¹).t = (qK.change⁻¹).t := congrArg VariableChange.t hCinv
    have hX : ψK.fieldPullback ((tateNormalForm a' b')⁄K).toAffine.genericX =
        algebraMap K (W⁄K).toAffine.FunctionField ((qK.change⁻¹).u : K) ^ 2 *
          veluX (W⁄K).toAffine Φ +
        algebraMap K (W⁄K).toAffine.FunctionField (qK.change⁻¹).r := by
      rw [comp_fieldPullback, AlgHom.comp_apply, genericX_def, fieldPullback_algebraMap,
        variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
        AdjoinRoot.mk_C, CoordinateRing.variableChangeEquiv_symm_of_X]
      simp only [map_add, map_mul, map_pow, AlgHom.commutes,
        ← AdjoinRoot.mk_C, ← genericX_def, fieldPullback_veluIsogeny_genericX,
        ← IsScalarTower.algebraMap_apply]
    have hY : ψK.fieldPullback ((tateNormalForm a' b')⁄K).toAffine.genericY =
        algebraMap K (W⁄K).toAffine.FunctionField ((qK.change⁻¹).u : K) ^ 3 *
          veluY (W⁄K).toAffine Φ +
        algebraMap K (W⁄K).toAffine.FunctionField ((qK.change⁻¹).u : K) ^ 2 *
          algebraMap K (W⁄K).toAffine.FunctionField (qK.change⁻¹).s *
          veluX (W⁄K).toAffine Φ +
        algebraMap K (W⁄K).toAffine.FunctionField (qK.change⁻¹).t := by
      rw [comp_fieldPullback, AlgHom.comp_apply, genericY_def, fieldPullback_algebraMap,
        variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
        AdjoinRoot.mk_X, CoordinateRing.variableChangeEquiv_symm_root]
      simp only [map_add, map_mul, map_pow, AlgHom.commutes,
        ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← genericX_def, ← genericY_def,
        fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY,
        ← IsScalarTower.algebraMap_apply]
    have hring : (W.functionFieldGaloisAction σ).toRingHom.comp ψK.fieldPullback.toRingHom =
        ψK.fieldPullback.toRingHom.comp
          ((tateNormalForm a' b').functionFieldGaloisAction σ).toRingHom := by
      apply FunctionField.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.commutes, functionFieldGaloisAction_algebraMap]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, functionFieldGaloisAction_genericX, hX, map_add, map_mul, map_pow,
          functionFieldGaloisAction_algebraMap, functionFieldGaloisAction_veluX W Φ (hΦ σ), hu, hr]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, functionFieldGaloisAction_genericY, hY, map_add, map_mul, map_pow,
          functionFieldGaloisAction_algebraMap, functionFieldGaloisAction_veluX W Φ (hΦ σ),
          functionFieldGaloisAction_veluY W Φ (hΦ σ), hu, hs, ht]
    exact fun z ↦ RingHom.congr_fun hring z
  obtain ⟨ψ, hψ_map, -⟩ :=
    (existsUnique_map_eq_iff_galoisEquivariant W (tateNormalForm a' b') ψK).mpr hequiv
  have hdeg : ψ.degree = Nat.card Φ := by
    calc ψ.degree = (Hom.ofIsogeny ψ).degree := (Hom.degree_ofIsogeny ψ).symm
      _ = ((Hom.ofIsogeny ψ).map (algebraMap E K)).degree := (Hom.degree_map _ _).symm
      _ = (Hom.ofIsogeny ψK).degree := by rw [Hom.ofIsogeny_map, hψ_map]; rfl
      _ = ψK.degree := Hom.degree_ofIsogeny ψK
      _ = Nat.card Φ := by
        rw [degree_comp, degree_variableChangeIsogeny, one_mul, degree_veluIsogeny]
  have hpt : (Hom.ofIsogeny ψ).pointMap P = tateZeroPoint (a := a') (b := b') := by
    apply Point.mapAlong_injective (algebraMap E K) (algebraMap E K).injective
    rw [← Hom.pointMap_map, Hom.ofIsogeny_map, hψ_map]
    let _ := qK.isElliptic
    have hqK_pt : (Hom.ofIsogeny ψK).pointMap PK =
        pointCast hW'K.symm (tateZeroPoint (a := qK.a') (b := qK.b')) := by
      have h1 : ψK = (variableChangeIsogeny 1 (by rw [one_smul]; exact hW'K.symm)).comp
          qK.isogeny := by
        rw [qK.isogeny_eq, ← comp_assoc, variableChangeIsogeny_comp]
        change (variableChangeIsogeny qK.change hC).comp _ = _
        congr 1
        exact (variableChangeIsogeny_inj _ _ _ _).mpr (one_mul _).symm
      rw [h1, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, qK.pointMap_eq,
        pointMap_variableChangeIsogeny, Point.coe_addEquivVariableChange_symm, tateZeroPoint_eq,
        Point.equivVariableChange_symm_some, pointCast_some, pointCast_some]
      simp only [Point.some.injEq]
      rw [inv_one]
      simp [VariableChange.one_def]
    change (Hom.ofIsogeny ψK).pointMap PK = _
    rw [hqK_pt, tateZeroPoint_eq, tateZeroPoint_eq, pointCast_some, Point.mapAlong_some]
    simp only [map_zero]
    rfl
  have hord' : addOrderOf (tateZeroPoint (a := a') (b := b')) = M := by
    rw [← hpt, addOrderOf_pointMap_of_coprime ψ (by rw [hdeg, hordP]; exact hcop), hordP]
  exact ⟨a', b', hEll', ψ, hdeg, hpt, hord', qK.change, hC, hψ_map⟩

/-! ### 4. Dual-Isogeny Kernel and Double-Quotient Identity Over a Separably Closed Field -/

/-- Over a separably closed field `L` with `(q : L) ≠ 0` and `q.Prime`, the kernel of the dual of
a degree-`q` isogeny `ψ : W → W'` is generated by a single point `Q' ∈ W'(L)` of exact order `q`. -/
theorem exists_gen_dual_ker {L : Type*} [Field L] [DecidableEq L] [IsSepClosed L]
    {W W' : WeierstrassCurve L} [W.IsElliptic] [W'.IsElliptic]
    (ψ : Isogeny W.toAffine W'.toAffine) {q : ℕ} (hq : q.Prime) (hqL : (q : L) ≠ 0)
    (hdeg : ψ.degree = q) :
    ∃ Q' : W'.toAffine.Point, addOrderOf Q' = q ∧
      AddSubgroup.zmultiples (Point.equivBaseChangeSelf W'.toAffine Q') = ψ.dual.ker := by
  have : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W'.toAffine.FunctionField :=
    ψ.isSeparable_dual_of_degree_ne_zero (hdeg ▸ hqL)
  have hcard : Nat.card ψ.dual.ker = q := by rw [card_ker_eq_degree, degree_dual, hdeg]
  have hnt : Nontrivial ψ.dual.ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hq.one_lt)
  obtain ⟨⟨R, hR⟩, hRne⟩ := exists_ne (0 : ψ.dual.ker)
  have hR0 : R ≠ 0 := fun h0 ↦ hRne (Subtype.ext h0)
  have hdvd : addOrderOf R ∣ q := by
    have h1 : addOrderOf (⟨R, hR⟩ : ψ.dual.ker) ∣ Nat.card ψ.dual.ker := addOrderOf_dvd_natCard _
    rwa [hcard, ← AddSubgroup.addOrderOf_coe] at h1
  have hordR : addOrderOf R = q := (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
    hR0 (by rw [← one_nsmul R, ← h1, addOrderOf_nsmul_eq_zero])
  let Q' : W'.toAffine.Point := (Point.equivBaseChangeSelf W'.toAffine).symm R
  have hRQ : Point.equivBaseChangeSelf W'.toAffine Q' = R := AddEquiv.apply_symm_apply _ R
  have hordQ' : addOrderOf Q' = q := by
    simpa [Q', AddEquiv.addOrderOf_eq] using hordR
  have hle : AddSubgroup.zmultiples R ≤ ψ.dual.ker := AddSubgroup.zmultiples_le.mpr hR
  have hcard_z : Nat.card (AddSubgroup.zmultiples R) = q := by
    rw [Nat.card_zmultiples, hordR]
  have heq : AddSubgroup.zmultiples R = ψ.dual.ker := by
    have hsub : (AddSubgroup.zmultiples R : Set (W'⁄L).toAffine.Point) ⊆
        (ψ.dual.ker : Set (W'⁄L).toAffine.Point) := hle
    have hfin : (ψ.dual.ker : Set (W'⁄L).toAffine.Point).Finite :=
      Set.finite_coe_iff.mp (inferInstanceAs (Finite ψ.dual.ker))
    refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub ?_ hfin)
    change Nat.card ψ.dual.ker ≤ Nat.card (AddSubgroup.zmultiples R)
    rw [hcard, hcard_z]
  exact ⟨Q', hordQ', hRQ ▸ heq⟩

/-- **Double-quotient / dual-isogeny identity**: over a separably closed field `L` with
`(q : L) ≠ 0`, given a degree-`q` isogeny `ψ : W → W'`, a point `P ∈ W(L)` of order `M ≥ 4`
coprime to `q`, and a generator `Q'` of `ker(ψ̂)`, the normalized Vélu–Tate quotient of
`(W', ψ(P), ⟨Q'⟩)` equals `(C_diam • W, (0, 0))` for a change of variables `C_diam` carrying
`q • P ↦ (0, 0)`, its isogeny factors as `C_diam ∘ ψ̂`, and the kernel of its dual is the
`C_diam`-image of `ker(ψ)`. -/
theorem dual_veluTate_eq_diamond {L : Type*} [Field L] [DecidableEq L] [IsSepClosed L]
    {W W' : WeierstrassCurve L} [W.IsElliptic] [W'.IsElliptic]
    (ψ : Isogeny W.toAffine W'.toAffine) {q M : ℕ} (hqL : (q : L) ≠ 0)
    (hdeg : ψ.degree = q) (h4 : 4 ≤ M) (hcop : Nat.Coprime q M)
    {P : W.toAffine.Point} (hordP : addOrderOf P = M)
    {Q' : W'.toAffine.Point}
    (hgen : AddSubgroup.zmultiples (Point.equivBaseChangeSelf W'.toAffine Q') = ψ.dual.ker) :
    let Φ' := AddSubgroup.zmultiples (Point.equivBaseChangeSelf W'.toAffine Q')
    let P' := (Hom.ofIsogeny ψ).pointMap P
    have hordP' : addOrderOf P' = M := by
      rw [addOrderOf_pointMap_of_coprime ψ (by rw [hdeg, hordP]; exact hcop), hordP]
    have hfinΦ' : Finite Φ' := by dsimp only [Φ']; rw [hgen]; infer_instance
    have hcardΦ' : Nat.card Φ' = q := by
      have : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W'.toAffine.FunctionField :=
        ψ.isSeparable_dual_of_degree_ne_zero (hdeg ▸ hqL)
      dsimp only [Φ']; rw [hgen, card_ker_eq_degree, degree_dual, hdeg]
    let q2 : VeluTateQuotient W' P' Φ' :=
      mkVeluTateQuotient W' h4 hordP' Φ' (by rw [hcardΦ']; exact hcop)
    let _ := q2.isElliptic
    ∃ (C_diam : VariableChange L) (hCd : C_diam • W = tateNormalForm q2.a' q2.b'),
      (Point.addEquivVariableChange W C_diam).symm (q • P) =
        pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b')) ∧
      q2.isogeny = (variableChangeIsogeny C_diam hCd).comp ψ.dual ∧
      ∀ R : W.toAffine.Point,
        Point.equivBaseChangeSelf (tateNormalForm q2.a' q2.b').toAffine
          (pointCast hCd ((Point.addEquivVariableChange W C_diam).symm R)) ∈ q2.isogeny.dual.ker ↔
        Point.equivBaseChangeSelf W.toAffine R ∈ ψ.ker := by
  intro Φ' P' hordP' hfinΦ' hcardΦ' q2
  let _ := q2.isElliptic
  have hsep_self : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.isSeparable_dual_and_self_iff.mpr (hdeg ▸ hqL)).2
  have hsep_dual : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W'.toAffine.FunctionField :=
    (ψ.isSeparable_dual_and_self_iff.mpr (hdeg ▸ hqL)).1
  have hker_eq : (veluIsogeny W'.toAffine Φ').ker = ψ.dual.ker := by
    rw [ker_veluIsogeny]; dsimp only [Φ']; exact hgen
  have hcard1 :
      Nat.card (veluIsogeny W'.toAffine Φ').ker = (veluIsogeny W'.toAffine Φ').degree := by
    rw [ker_veluIsogeny, degree_veluIsogeny]
  have hcard2 : Nat.card ψ.dual.ker = ψ.dual.degree := card_ker_eq_degree ψ.dual
  obtain ⟨D, ⟨hD, hDcomp⟩, -⟩ :=
    existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq hcard1 hcard2 hker_eq
  let C_diam : VariableChange L := q2.change * D⁻¹
  have hCd : C_diam • W = tateNormalForm q2.a' q2.b' := by
    change D • veluCurve W'.toAffine Φ' = W at hD
    rw [mul_smul, ← hD, inv_smul_smul, q2.change_smul]
  have hψ2 : q2.isogeny = (variableChangeIsogeny C_diam hCd).comp ψ.dual := by
    rw [q2.isogeny_eq, ← hDcomp, ← comp_assoc, variableChangeIsogeny_comp]
    congr 1
    exact (variableChangeIsogeny_inj _ _ _ _).mpr (by simp [C_diam, mul_assoc])
  have hqP : (Point.addEquivVariableChange W C_diam).symm (q • P) =
      pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b')) := by
    have hpt := q2.pointMap_eq
    rw [hψ2, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      pointMap_dual_pointMap ψ P, hdeg, pointMap_variableChangeIsogeny C_diam hCd] at hpt
    have h := congrArg (pointCast hCd.symm) hpt
    simpa [pointCast_trans] using h
  refine ⟨C_diam, hCd, hqP, hψ2, fun R ↦ ?_⟩
  have hsep2_dual : Algebra.IsSeparable q2.isogeny.dual.fieldPullback.fieldRange
      (tateNormalForm q2.a' q2.b').toAffine.FunctionField :=
    q2.isogeny.isSeparable_dual_of_degree_ne_zero (by rw [q2.degree_eq, hcardΦ']; exact hqL)
  rw [mem_ker_iff_toPointHom_eq_zero, mem_ker_iff_toPointHom_eq_zero,
    ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
  have hdual2 : q2.isogeny.dual =
      ψ.comp (variableChangeIsogeny C_diam⁻¹ (by rw [← hCd, inv_smul_smul])) := by
    rw [hψ2, ← dual_comp_dual, dual_dual, dual_variableChangeIsogeny]
  rw [hdual2, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, pointMap_variableChangeIsogeny]
  have hback : pointCast (by rw [← hCd, inv_smul_smul] :
        C_diam⁻¹ • tateNormalForm q2.a' q2.b' = W)
      ((Point.addEquivVariableChange (tateNormalForm q2.a' q2.b') C_diam⁻¹).symm
        (pointCast hCd ((Point.addEquivVariableChange W C_diam).symm R))) = R := by
    have h1 := Hom.comp_pointMap (Hom.ofIsogeny (variableChangeIsogeny C_diam⁻¹
      (by rw [← hCd, inv_smul_smul]))) (Hom.ofIsogeny (variableChangeIsogeny C_diam hCd)) R
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, ← Hom.id_def,
      Hom.id_pointMap, pointMap_variableChangeIsogeny, pointMap_variableChangeIsogeny] at h1
    exact h1.symm
  rw [hback]

end PaperLib.GaloisRepresentation.ModularNewform.VeluQuotientSpan
