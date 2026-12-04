module

public import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Basic

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel

/-!
# Moduli of Rational Cyclic `N`-Isogenies and `Y₀(N)(ℚ)`

This module defines the moduli of `K`-rational cyclic `N`-isogenies, geometric isomorphism classes
`WeierstrassCurve.CyclicIsogenyClassℚ`, geometric modular curve points
`WeierstrassCurve.Y0GeomPoint`, Galois-invariant `ℚ`-rational points `WeierstrassCurve.Y0RatPoint`,
the injective moduli embedding `WeierstrassCurve.CyclicIsogenyClassℚ.toY0RatPoint`, and the
`(W₁.j, W₂.j)` separation lemma.

## Main declarations

* `WeierstrassCurve.AdmitsCyclicIsogeny`, `WeierstrassCurve.CyclicIsogeny`,
  `WeierstrassCurve.GeomIsogenyRel`, `WeierstrassCurve.CyclicIsogenyClassℚ`
* `WeierstrassCurve.Y0GeomPoint`, `WeierstrassCurve.Y0RatPoint`
* `WeierstrassCurve.CyclicIsogenyClassℚ.toY0RatPoint`,
  `WeierstrassCurve.CyclicIsogenyClassℚ.toY0RatPoint_injective`,
  `WeierstrassCurve.CyclicIsogenyClassℚ.ne_of_j_pair_ne`
-/

public section

namespace WeierstrassCurve

open TauCeti TauCeti.Isogeny

/-- An elliptic curve `W` over `K` admits a cyclic `N`-isogeny over `K`. -/
def AdmitsCyclicIsogeny (K : Type*) [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ (_ : W.IsElliptic) (W' : WeierstrassCurve K) (_ : W'.IsElliptic)
    (φ : Isogeny W.toAffine W'.toAffine), IsCyclicOfDegree φ N

@[simp, grind =] theorem admitsCyclicIsogeny_iff (K : Type*) [Field K] (W : WeierstrassCurve K)
    (N : ℕ) : W.AdmitsCyclicIsogeny K N ↔
      ∃ (_ : W.IsElliptic) (W' : WeierstrassCurve K) (_ : W'.IsElliptic)
        (φ : Isogeny W.toAffine W'.toAffine), IsCyclicOfDegree φ N := Iff.rfl

theorem AdmitsCyclicIsogeny.isElliptic {K : Type*} [Field K] {W : WeierstrassCurve K} {N : ℕ}
    (h : W.AdmitsCyclicIsogeny K N) : W.IsElliptic := h.choose

theorem AdmitsCyclicIsogeny.ne_zero {K : Type*} [Field K] {W : WeierstrassCurve K} {N : ℕ}
    (h : W.AdmitsCyclicIsogeny K N) : N ≠ 0 := by
  obtain ⟨_, _, _, φ, hφ⟩ := h; rw [← hφ.degree_eq]; exact φ.degree_ne_zero

/-- A `K`-rational cyclic `N`-isogeny `domain ⟶ codomain`. -/
structure CyclicIsogeny (K : Type*) [Field K] (N : ℕ) where
  /-- The domain elliptic curve over `K`. -/
  domain : WeierstrassCurve K
  /-- Nonsingularity of `domain`. -/
  domain_isElliptic : domain.IsElliptic
  /-- The codomain elliptic curve over `K`. -/
  codomain : WeierstrassCurve K
  /-- Nonsingularity of `codomain`. -/
  codomain_isElliptic : codomain.IsElliptic
  /-- The underlying algebraic isogeny `domain ⟶ codomain`. -/
  isogeny : Isogeny domain.toAffine codomain.toAffine
  /-- Witness that `isogeny` is cyclic of degree `N`. -/
  isCyclicOfDegree : IsCyclicOfDegree isogeny N

attribute [instance] CyclicIsogeny.domain_isElliptic CyclicIsogeny.codomain_isElliptic

private noncomputable def CyclicIsogeny.mapIso {K : Type*} [Field K] {N : ℕ}
    (x : CyclicIsogeny K N) :
    Isogeny (x.domain.baseChange (AlgebraicClosure K)).toAffine
      (x.codomain.baseChange (AlgebraicClosure K)).toAffine :=
  x.isogeny.map (algebraMap K (AlgebraicClosure K))

/-- Geometric isomorphism of `K`-rational cyclic `N`-isogenies over `AlgebraicClosure K`. -/
def GeomIsogenyRel {K : Type*} [Field K] (N : ℕ) (x y : CyclicIsogeny K N) : Prop :=
  ∃ (C₁ : VariableChange (AlgebraicClosure K))
    (h₁ : C₁ • (x.domain.baseChange (AlgebraicClosure K)) =
      y.domain.baseChange (AlgebraicClosure K))
    (C₂ : VariableChange (AlgebraicClosure K))
    (h₂ : C₂ • (x.codomain.baseChange (AlgebraicClosure K)) =
      y.codomain.baseChange (AlgebraicClosure K)),
    (variableChangeIsogeny C₂ (congrArg WeierstrassCurve.toAffine h₂)).comp x.mapIso =
      y.mapIso.comp (variableChangeIsogeny C₁ (congrArg WeierstrassCurve.toAffine h₁))

private lemma variableChangeIsogeny_comp_cancel {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (C : VariableChange K) (h₁ : C • W₁ = W₂) (h₂ : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine h₁)).comp
      (variableChangeIsogeny C⁻¹ (congrArg WeierstrassCurve.toAffine h₂)) =
      Isogeny.id W₂.toAffine := by
  rw [variableChangeIsogeny_comp]
  convert variableChangeIsogeny_one (one_smul _ W₂.toAffine) using 2; exact mul_inv_cancel C

theorem geomIsogenyRel_equivalence {K : Type*} [Field K] (N : ℕ) :
    Equivalence (GeomIsogenyRel (K := K) N) where
  refl x := ⟨1, one_smul _ _, 1, one_smul _ _, by
    rw [variableChangeIsogeny_one, variableChangeIsogeny_one, Isogeny.id_comp, Isogeny.comp_id]⟩
  symm := by
    rintro x y ⟨C₁, h₁, C₂, h₂, hcomm⟩
    have h₁' : C₁⁻¹ • (y.domain.baseChange (AlgebraicClosure K)) =
        x.domain.baseChange (AlgebraicClosure K) := by rw [← h₁, inv_smul_smul]
    have h₂' : C₂⁻¹ • (y.codomain.baseChange (AlgebraicClosure K)) =
        x.codomain.baseChange (AlgebraicClosure K) := by rw [← h₂, inv_smul_smul]
    refine ⟨C₁⁻¹, h₁', C₂⁻¹, h₂', ?_⟩
    let v₁ := variableChangeIsogeny C₁ (congrArg WeierstrassCurve.toAffine h₁)
    let v₁' := variableChangeIsogeny C₁⁻¹ (congrArg WeierstrassCurve.toAffine h₁')
    let v₂ := variableChangeIsogeny C₂ (congrArg WeierstrassCurve.toAffine h₂)
    let v₂' := variableChangeIsogeny C₂⁻¹ (congrArg WeierstrassCurve.toAffine h₂')
    have hv₁ := variableChangeIsogeny_comp_cancel C₁ h₁ h₁'
    have hv₂ := variableChangeIsogeny_inv_comp C₂ (congrArg WeierstrassCurve.toAffine h₂)
      (congrArg WeierstrassCurve.toAffine h₂')
    calc v₂'.comp y.mapIso = (v₂'.comp y.mapIso).comp (v₁.comp v₁') := by rw [hv₁, Isogeny.comp_id]
      _ = (v₂'.comp (y.mapIso.comp v₁)).comp v₁' := by simp only [Isogeny.comp_assoc]
      _ = (v₂'.comp (v₂.comp x.mapIso)).comp v₁' := by rw [hcomm]
      _ = x.mapIso.comp v₁' := by rw [← Isogeny.comp_assoc v₂' v₂, hv₂, Isogeny.id_comp]
  trans := by
    rintro x y z ⟨C₁, h₁, C₂, h₂, hxy⟩ ⟨D₁, k₁, D₂, k₂, hyz⟩
    refine ⟨D₁ * C₁, by rw [mul_smul, h₁, k₁], D₂ * C₂, by rw [mul_smul, h₂, k₂], ?_⟩
    rw [← variableChangeIsogeny_comp C₂ D₂ (congrArg WeierstrassCurve.toAffine h₂)
        (congrArg WeierstrassCurve.toAffine k₂),
      ← variableChangeIsogeny_comp C₁ D₁ (congrArg WeierstrassCurve.toAffine h₁)
        (congrArg WeierstrassCurve.toAffine k₁),
      Isogeny.comp_assoc, hxy, ← Isogeny.comp_assoc, hyz, Isogeny.comp_assoc]

/-- Geometric isomorphism `Setoid` on `CyclicIsogeny K N`. -/
instance CyclicIsogeny.instSetoid (K : Type*) [Field K] (N : ℕ) :
    Setoid (CyclicIsogeny K N) where
  r := GeomIsogenyRel N; iseqv := geomIsogenyRel_equivalence N

/-- Geometric isomorphism classes of `ℚ`-rational cyclic `N`-isogenies. -/
abbrev CyclicIsogenyClassℚ (N : ℕ) : Type := Quotient (CyclicIsogeny.instSetoid ℚ N)

/-- An elliptic curve over `L` equipped with a cyclic subgroup of order `N`. -/
structure EllipticCyclicSubgroup (L : Type*) [Field L] [DecidableEq L] (N : ℕ) where
  /-- The underlying elliptic curve over `L`. -/
  curve : WeierstrassCurve L
  /-- Nonsingularity of `curve`. -/
  isElliptic : curve.IsElliptic
  /-- The cyclic subgroup of `L`-points on `curve`. -/
  subgroup : AddSubgroup curve.toAffine.Point
  /-- Cyclicity of `subgroup`. -/
  isAddCyclic : IsAddCyclic subgroup
  /-- Exact cardinality `N` of `subgroup`. -/
  card_subgroup : Nat.card subgroup = N

attribute [instance] EllipticCyclicSubgroup.isElliptic EllipticCyclicSubgroup.isAddCyclic

namespace EllipticCyclicSubgroup

/-- Isomorphism of `(W, C)` pairs over `L`. -/
def IsIso {L : Type*} [Field L] [DecidableEq L] {N : ℕ}
    (X Y : EllipticCyclicSubgroup L N) : Prop :=
  ∃ (C : VariableChange L) (hC : C • X.curve = Y.curve),
    X.subgroup.map (pointAddEquivVariableChange C hC).toAddMonoidHom = Y.subgroup

/-- Equivalence relation witness for `EllipticCyclicSubgroup.IsIso`. -/
theorem isIso_equivalence {L : Type*} [Field L] [DecidableEq L] (N : ℕ) :
    Equivalence (IsIso (L := L) (N := N)) where
  refl X := ⟨1, one_smul _ _, by simp [pointAddEquivVariableChange_one]⟩
  symm := by
    rintro X Y ⟨C, hC, hsub⟩; refine ⟨C⁻¹, by rw [← hC, inv_smul_smul], ?_⟩
    rw [← hsub, AddSubgroup.map_map]; convert AddSubgroup.map_id X.subgroup; ext P
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.id_apply]
    rw [← pointAddEquivVariableChange_symm C hC, AddEquiv.symm_apply_apply]
  trans := by
    rintro X Y Z ⟨C₁, h₁, hs₁⟩ ⟨C₂, h₂, hs₂⟩; refine ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂], ?_⟩
    rw [← pointAddEquivVariableChange_trans C₁ h₁ C₂ h₂, ← hs₂, ← hs₁, AddSubgroup.map_map]; rfl

/-- Isomorphism `Setoid` on `EllipticCyclicSubgroup L N`. -/
instance instSetoid (L : Type*) [Field L] [DecidableEq L] (N : ℕ) :
    Setoid (EllipticCyclicSubgroup L N) where
  r := IsIso; iseqv := isIso_equivalence N

end EllipticCyclicSubgroup

/-- The geometric modular curve points `Y₀(N)(ℚ̄)` as `ℚ̄`-isomorphism classes `[(W / ℚ̄, C)]`. -/
abbrev Y0GeomPoint (N : ℕ) : Type :=
  @Quotient (@EllipticCyclicSubgroup (AlgebraicClosure ℚ) _ (Classical.decEq _) N)
    (@EllipticCyclicSubgroup.instSetoid (AlgebraicClosure ℚ) _ (Classical.decEq _) N)

private noncomputable def mapAlongAddEquiv {L : Type*} [Field L] [DecidableEq L]
    {W : WeierstrassCurve L} (σ : L ≃+* L) :
    W.toAffine.Point ≃+ (W.map (σ : L →+* L)).toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (Affine.Point.mapAlong (σ : L →+* L) σ.injective)
      (Affine.Point.mapAlong_add _ _))
    ⟨Affine.Point.mapAlong_injective _ _, Affine.Point.mapAlong_surjective _ _ σ.surjective⟩

private lemma variableChange_map_smul_map {L : Type*} [Field L] (C : VariableChange L)
    (W : WeierstrassCurve L) (σ : L →+* L) : C.map σ • W.map σ = (C • W).map σ := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, WeierstrassCurve.map, VariableChange.map, map_ofNat]

private lemma pointAddEquivVariableChange_mapAlongAddEquiv {L : Type*} [Field L] [DecidableEq L]
    {W₁ W₂ : WeierstrassCurve L} (C : VariableChange L) (hC : C • W₁ = W₂) (σ : L ≃+* L)
    (hCσ : C.map (σ : L →+* L) • W₁.map (σ : L →+* L) = W₂.map (σ : L →+* L))
    (P : W₁.toAffine.Point) :
    pointAddEquivVariableChange (C.map (σ : L →+* L)) hCσ (mapAlongAddEquiv σ P) =
      mapAlongAddEquiv σ (pointAddEquivVariableChange C hC P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · change pointAddEquivVariableChange (C.map (σ : L →+* L)) hCσ
        (Affine.Point.mapAlong (σ : L →+* L) (σ : L →+* L).injective (.some x y h)) =
      Affine.Point.mapAlong (σ : L →+* L) (σ : L →+* L).injective
        (pointAddEquivVariableChange C hC (.some x y h))
    rw [Affine.Point.mapAlong_some (σ : L →+* L) (σ : L →+* L).injective h,
      pointAddEquivVariableChange_some, pointAddEquivVariableChange_some,
      Affine.Point.mapAlong_some (σ : L →+* L) (σ : L →+* L).injective]
    simp only [Affine.Point.some.injEq]
    have hinv : (C.map (σ : L →+* L))⁻¹ = C⁻¹.map (σ : L →+* L) := (VariableChange.map_inv _ C).symm
    rw [hinv]; simp only [VariableChange.map, Units.coe_map, RingHom.coe_coe]
    constructor <;> simp [map_add, map_mul, map_pow]

private noncomputable def galoisConjSubgroup {N : ℕ}
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (X : @EllipticCyclicSubgroup (AlgebraicClosure ℚ) _ (Classical.decEq _) N) :
    @EllipticCyclicSubgroup (AlgebraicClosure ℚ) _ (Classical.decEq _) N :=
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  { curve := X.curve.map (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
    isElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact RingHom.isUnit_map _ ((@WeierstrassCurve.isElliptic_iff _ _ X.curve).mp X.isElliptic)
    subgroup := X.subgroup.map (mapAlongAddEquiv (W := X.curve) σ.toRingEquiv).toAddMonoidHom
    isAddCyclic := ((AddEquiv.isAddCyclic (X.subgroup.equivMapOfInjective _
      (mapAlongAddEquiv _).injective).symm).mpr X.isAddCyclic)
    card_subgroup := by
      let f := (mapAlongAddEquiv (W := X.curve) σ.toRingEquiv).toAddMonoidHom
      rw [Nat.card_congr ((X.subgroup.equivMapOfInjective f
        (mapAlongAddEquiv _).injective).symm).toEquiv, X.card_subgroup] }

private noncomputable def galoisActionY0Geom {N : ℕ}
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (p : Y0GeomPoint N) : Y0GeomPoint N :=
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  Quotient.liftOn p (fun X ↦ Quotient.mk' (galoisConjSubgroup σ X)) fun X Y hXY ↦ by
    obtain ⟨C, hC, hs⟩ := hXY
    have hCσ : C.map (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) •
        X.curve.map (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) =
        Y.curve.map (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) := by
      rw [variableChange_map_smul_map, hC]
    refine Quotient.sound
      ⟨C.map (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), hCσ, ?_⟩
    ext Q; change Q ∈ (X.subgroup.map _).map _ ↔ Q ∈ Y.subgroup.map _
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨R, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨pointAddEquivVariableChange C hC P, hs ▸ ⟨P, hP, rfl⟩,
        (pointAddEquivVariableChange_mapAlongAddEquiv C hC σ.toRingEquiv hCσ P).symm⟩
    · rintro ⟨P, hP, rfl⟩; rw [← hs] at hP; obtain ⟨P₀, hP₀, rfl⟩ := hP
      exact ⟨mapAlongAddEquiv σ.toRingEquiv P₀, ⟨P₀, hP₀, rfl⟩,
        pointAddEquivVariableChange_mapAlongAddEquiv C hC σ.toRingEquiv hCσ P₀⟩

/-- The `ℚ`-rational points `Y₀(N)(ℚ)` as the `Gal(ℚ̄/ℚ)`-invariant classes in `Y₀(N)(ℚ̄)`. -/
def Y0RatPoint (N : ℕ) : Type :=
  { p : Y0GeomPoint N // ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    galoisActionY0Geom σ p = p }

/-- Canonical embedding `CyclicIsogenyClassℚ N → Y0RatPoint N` sending `[(W₁, W₂, φ)]` to
`[(W₁ / ℚ̄, ker φ_ℚ̄)]`. -/
noncomputable def CyclicIsogenyClassℚ.toY0RatPoint {N : ℕ} (c : CyclicIsogenyClassℚ N) :
    Y0RatPoint N := by
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  refine Quotient.liftOn c (fun x ↦ ⟨Quotient.mk' {
    curve := x.domain.baseChange (AlgebraicClosure ℚ)
    isElliptic := inferInstance
    subgroup := kerOn x.mapIso
    isAddCyclic := (kerOn_isAddCyclic_iff _).mpr x.isCyclicOfDegree.isAddCyclic_ker
    card_subgroup := by
      rw [card_kerOn, card_ker_eq_degree]
      exact (Isogeny.degree_map x.isogeny _).trans x.isCyclicOfDegree.degree_eq }, ?_⟩) ?_
  · intro σ; simp only [galoisActionY0Geom]; refine Quotient.sound ?_
    have hcurve : (x.domain.baseChange (AlgebraicClosure ℚ)).map
        (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) =
        x.domain.baseChange (AlgebraicClosure ℚ) := x.domain.map_baseChange σ.toAlgHom
    have hC : (1 : VariableChange (AlgebraicClosure ℚ)) •
        (x.domain.baseChange (AlgebraicClosure ℚ)).map
          (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) =
        x.domain.baseChange (AlgebraicClosure ℚ) := (one_smul _ _).trans hcurve
    refine ⟨1, hC, ?_⟩
    have hmap_pt (P : (x.domain.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :
        pointAddEquivVariableChange 1 hC (mapAlongAddEquiv σ.toRingEquiv P) =
          Affine.Point.map σ.toAlgHom P := by
      rcases P with _ | ⟨x₀, y₀, hxy⟩
      · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
      · change pointAddEquivVariableChange 1 hC
            (Affine.Point.mapAlong
              (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
              σ.toRingEquiv.injective (.some x₀ y₀ hxy)) =
          Affine.Point.map σ.toAlgHom (.some x₀ y₀ hxy)
        rw [Affine.Point.mapAlong_some
          (σ.toRingEquiv : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) σ.toRingEquiv.injective,
          pointAddEquivVariableChange_some]
        simp [VariableChange.inv_def, VariableChange.one_def, Affine.Point.map_some]
    have hmem (P : (x.domain.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :
        Affine.Point.map σ.toAlgHom P ∈ kerOn x.mapIso ↔ P ∈ kerOn x.mapIso := by
      let hhom_f : Hom (x.domain.baseChange (AlgebraicClosure ℚ)).toAffine
          (x.codomain.baseChange (AlgebraicClosure ℚ)).toAffine :=
        (Hom.ofIsogeny x.isogeny).map (algebraMap ℚ (AlgebraicClosure ℚ))
      have hiff (Q : (x.domain.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :
          Q ∈ kerOn x.mapIso ↔ hhom_f.pointMap Q = 0 := by
        rw [mem_kerOn_iff, ker_eq_map_ker_toPointHom, AddSubgroup.mem_map_equiv,
          AddEquiv.symm_apply_apply, AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
        have hhom : Hom.ofIsogeny x.mapIso = hhom_f :=
          (Hom.ofIsogeny_map x.isogeny (algebraMap ℚ (AlgebraicClosure ℚ))).symm
        rw [hhom]
      have hcomm : hhom_f.pointMap (Affine.Point.map σ.toAlgHom P) =
          Affine.Point.map (W' := x.codomain) σ.toAlgHom (hhom_f.pointMap P) :=
        Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny x.isogeny) σ.toAlgHom P
      rw [hiff, hiff, hcomm]
      exact ⟨fun h0 ↦ Affine.Point.map_injective σ.toAlgHom (h0.trans (map_zero _).symm),
        fun h0 ↦ by rw [h0, map_zero]⟩
    ext Q; change Q ∈ ((kerOn _).map _).map _ ↔ Q ∈ kerOn _
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨R, ⟨P, hP, rfl⟩, rfl⟩
      change pointAddEquivVariableChange 1 hC (mapAlongAddEquiv σ.toRingEquiv P) ∈ kerOn x.mapIso
      rw [hmap_pt]; exact (hmem P).mpr hP
    · intro hQ
      have hsurj : Function.Surjective (Affine.Point.map (W' := x.domain) σ.toAlgHom) := fun T ↦ by
        refine ⟨Affine.Point.map (W' := x.domain) σ.symm.toAlgHom T, ?_⟩
        rcases T with _ | ⟨x₀, y₀, hxy⟩
        · rw [← Affine.Point.zero_def, map_zero, map_zero]
        · simp [Affine.Point.map_some]
      obtain ⟨P, rfl⟩ := hsurj Q
      exact ⟨mapAlongAddEquiv σ.toRingEquiv P, ⟨P, (hmem P).mp hQ, rfl⟩, hmap_pt P⟩
  · intro x y hxy; apply Subtype.ext; simp only; refine Quotient.sound ?_
    obtain ⟨C₁, h₁, C₂, h₂, hcomm⟩ := hxy; refine ⟨C₁, h₁, ?_⟩
    change (kerOn x.mapIso).map (pointAddEquivVariableChange C₁ h₁).toAddMonoidHom = kerOn y.mapIso
    have heq : kerOn (y.mapIso.comp (variableChangeIsogeny C₁
        (congrArg WeierstrassCurve.toAffine h₁))) = kerOn x.mapIso := by
      rw [← hcomm, kerOn_def, kerOn_def,
        ker_comp_of_degree_eq_one _ _ (degree_variableChangeIsogeny _ _)]
    rw [kerOn_comp_variableChangeIsogeny y.mapIso C₁ h₁] at heq
    rw [← heq, AddSubgroup.map_map]; convert AddSubgroup.map_id (kerOn y.mapIso); ext P
    exact AddEquiv.apply_symm_apply (pointAddEquivVariableChange C₁ h₁) P

/-- `CyclicIsogenyClassℚ.toY0RatPoint` is injective. -/
theorem CyclicIsogenyClassℚ.toY0RatPoint_injective {N : ℕ} :
    Function.Injective (CyclicIsogenyClassℚ.toY0RatPoint (N := N)) := by
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  intro a b hab; refine Quotient.inductionOn₂ a b (fun x y h ↦ Quotient.sound ?_) hab
  obtain ⟨C₁, h₁, hs⟩ := Quotient.exact (congrArg Subtype.val h); dsimp only at h₁ hs
  let v₁ := variableChangeIsogeny C₁ (congrArg WeierstrassCurve.toAffine h₁)
  let φ₁ := x.mapIso; let φ₂ := y.mapIso.comp v₁
  have hker : φ₁.ker = φ₂.ker := by
    have hmap : kerOn φ₁ = kerOn φ₂ := by
      dsimp only [φ₁, φ₂]
      rw [kerOn_comp_variableChangeIsogeny y.mapIso C₁ h₁, ← hs, AddSubgroup.map_map]
      ext P; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply, exists_eq_right]
    ext P
    have hp := AddSubgroup.ext_iff.mp hmap ((Affine.Point.equivBaseChangeSelf _).symm P)
    simpa [mem_kerOn_iff] using hp
  obtain ⟨C₂, h₂, hC₂⟩ := (existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    (card_ker_eq_degree φ₁) (card_ker_eq_degree φ₂) hker).exists
  exact ⟨C₁, h₁, C₂, variableChange_toAffine_eq h₂, hC₂⟩

/-- **Separation by `(W₁.j, W₂.j)`:** two rational cyclic `N`-isogeny classes with distinct
`(domain.j, codomain.j)` pairs are distinct in `CyclicIsogenyClassℚ N`. -/
theorem CyclicIsogenyClassℚ.ne_of_j_pair_ne {N : ℕ} {x y : CyclicIsogeny ℚ N}
    (hj : (x.domain.j, x.codomain.j) ≠ (y.domain.j, y.codomain.j)) :
    (Quotient.mk' x : CyclicIsogenyClassℚ N) ≠ Quotient.mk' y := by
  intro heq; obtain ⟨C₁, h₁, C₂, h₂, _⟩ := Quotient.exact heq
  refine hj (Prod.ext ?_ ?_) <;> apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  · have hj₁ : (x.domain.baseChange (AlgebraicClosure ℚ)).j =
        (y.domain.baseChange (AlgebraicClosure ℚ)).j := by
      rw [← WeierstrassCurve.variableChange_j (x.domain.baseChange (AlgebraicClosure ℚ)) C₁]
      simp only [h₁]
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_j] using hj₁
  · have hj₂ : (x.codomain.baseChange (AlgebraicClosure ℚ)).j =
        (y.codomain.baseChange (AlgebraicClosure ℚ)).j := by
      rw [← WeierstrassCurve.variableChange_j (x.codomain.baseChange (AlgebraicClosure ℚ)) C₂]
      simp only [h₂]
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_j] using hj₂

end WeierstrassCurve
