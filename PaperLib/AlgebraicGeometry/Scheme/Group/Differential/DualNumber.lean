module

public import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.PointedTangent
public import TauCeti.AlgebraicGeometry.DualNumber

import Mathlib.RingTheory.DualNumber

/-!
# Dual-Number Functor-of-Points Bridge and Unit-Morphism Vanishing

Over a commutative ring `R`, we package `Spec R[ε]` as `PaperLib.AlgebraicGeometry.dualNumberOver R`
with its zero section `PaperLib.AlgebraicGeometry.dualNumberZeroSection R` and pointed `R[ε]`-valued
points `PaperLib.AlgebraicGeometry.PointedDualNumberHom x₀`.

Over an arbitrary field `K`, for any pointed `K`-scheme `(X, x₀)` we construct the functorial
bijection `PaperLib.AlgebraicGeometry.pointedTangentDualNumberEquiv x₀ : PointedTangentSpace x₀ ≃
PointedDualNumberHom x₀`, upgrade it to the `K`-linear isomorphism
`PaperLib.AlgebraicGeometry.pointedTangentDualNumberLinearEquiv x₀`, prove its naturality and
zero-vector identification, and deduce that formally unramified `K`-schemes (in particular `Spec K`)
have subsingleton pointed Zariski tangent spaces, so constant sections and unit morphisms
`1 : G ⟶ H` induce the zero differential.

## Main definitions

* `PaperLib.AlgebraicGeometry.dualNumberOver`, `PaperLib.AlgebraicGeometry.dualNumberZeroSection`,
  `PaperLib.AlgebraicGeometry.PointedDualNumberHom`: `Spec R[ε]` over `Spec R`, its zero section,
  and pointed dual-number points.
* `PaperLib.AlgebraicGeometry.pointedTangentDualNumberEquiv`,
  `PaperLib.AlgebraicGeometry.pointedTangentDualNumberLinearEquiv`: functor-of-points
  identification of Zariski tangent vectors with `Spec K[ε]`-morphisms.

## Main results

* `PaperLib.AlgebraicGeometry.pointedTangentDualNumberEquiv_naturality`,
  `PaperLib.AlgebraicGeometry.pointedTangentDualNumberEquiv_zero`: naturality and zero-vector
  identification for pointed dual-number morphisms.
* `PaperLib.AlgebraicGeometry.subsingleton_pointedTangentSpace_of_formallyUnramified`,
  `PaperLib.AlgebraicGeometry.subsingleton_pointedTangentSpace_tensorUnit`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_toUnit_comp`,
  `PaperLib.AlgebraicGeometry.lieMap_one`: vanishing of tangent spaces for formally unramified
  `K`-schemes and of differentials of constant and unit morphisms.

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS 32 (1967), §17.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace PaperLib

namespace AlgebraicGeometry

open PaperLib.CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

/-! ### Part 1: Dual-number scheme `Spec R[ε]` and pointed dual-number morphisms -/

section DualNumberBridge

/-- The dual-number scheme `Spec R[ε]` viewed as an object of `Over (Spec (.of R))`. -/
@[expose] noncomputable def dualNumberOver (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))))

/-- Explicit unfolding equation for `dualNumberOver`. -/
theorem dualNumberOver_def (R : Type u) [CommRing R] :
    dualNumberOver R = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))) := rfl

/-- The underlying scheme of `dualNumberOver R` is `Spec (.of (DualNumber R))`. -/
@[simp, grind =]
theorem dualNumberOver_left (R : Type u) [CommRing R] :
    (dualNumberOver R).left = Spec (.of (DualNumber R)) := rfl

/-- The structure morphism of `dualNumberOver R` is `Spec.map` of `algebraMap R (DualNumber R)`. -/
@[simp, grind =]
theorem dualNumberOver_hom (R : Type u) [CommRing R] :
    (dualNumberOver R).hom = Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) := rfl

/-- The canonical closed-immersion section `Spec R ⟶ Spec R[ε]` in `Over (Spec (.of R))` induced by
`TrivSqZeroExt.fstHom R R R`. -/
@[expose] noncomputable def dualNumberZeroSection (R : Type u) [CommRing R] :
    𝟙_ (Over (Spec (.of R))) ⟶ dualNumberOver R :=
  Over.homMk (TauCeti.AlgebraicGeometry.dualNumberSplitEpi R).section_
    (TauCeti.AlgebraicGeometry.dualNumberSplitEpi R).id

/-- Explicit unfolding equation for `dualNumberZeroSection`. -/
theorem dualNumberZeroSection_def (R : Type u) [CommRing R] :
    dualNumberZeroSection R =
      Over.homMk (TauCeti.AlgebraicGeometry.dualNumberSplitEpi R).section_
        (TauCeti.AlgebraicGeometry.dualNumberSplitEpi R).id := rfl

/-- The underlying scheme morphism of `dualNumberZeroSection R` is `Spec.map` of `fstHom`. -/
@[simp, grind =]
theorem dualNumberZeroSection_left (R : Type u) [CommRing R] :
    (dualNumberZeroSection R).left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) :=
  TauCeti.AlgebraicGeometry.dualNumberSplitEpi_section R

/-- Pointed `R[ε]`-valued points of an `R`-scheme `(X, x₀)`. -/
@[expose] def PointedDualNumberHom {R : Type u} [CommRing R] {X : Over (Spec (.of R))}
    (x₀ : 𝟙_ (Over (Spec (.of R))) ⟶ X) : Type u :=
  { γ : dualNumberOver R ⟶ X // dualNumberZeroSection R ≫ γ = x₀ }

/-- Explicit unfolding equation for `PointedDualNumberHom`. -/
theorem pointedDualNumberHom_def {R : Type u} [CommRing R] {X : Over (Spec (.of R))}
    (x₀ : 𝟙_ (Over (Spec (.of R))) ⟶ X) :
    PointedDualNumberHom x₀ = { γ : dualNumberOver R ⟶ X // dualNumberZeroSection R ≫ γ = x₀ } :=
  rfl

/-- Extensionality for `PointedDualNumberHom x₀`. -/
@[ext]
theorem PointedDualNumberHom.ext {R : Type u} [CommRing R] {X : Over (Spec (.of R))}
    {x₀ : 𝟙_ (Over (Spec (.of R))) ⟶ X} {γ₁ γ₂ : PointedDualNumberHom x₀}
    (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ := Subtype.ext h

/-! ### Part 2: Functor-of-points bijection over a field and vanishing criteria -/

section FieldDualNumber

variable {K : Type u} [Field K] {X Y : Over (Spec (.of K))}

private instance isLocalHom_fstHom_dualNumber :
    IsLocalHom (TrivSqZeroExt.fstHom K K K).toRingHom where
  map_nonunit _ hz := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hz

variable (K) in
private noncomputable def dualNumberZeroLeft :
    Spec (.of K) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)

private theorem dualNumberZeroLeft_closedPoint :
    dualNumberZeroLeft K (IsLocalRing.closedPoint (CommRingCat.of K)) =
      IsLocalRing.closedPoint (CommRingCat.of (DualNumber K)) := by
  let φ : CommRingCat.of (DualNumber K) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
  have _ : IsLocalHom φ.hom := isLocalHom_fstHom_dualNumber
  exact Spec_closedPoint (f := φ)

private theorem stalkClosedPointTo_dualNumberZeroLeft :
    Scheme.stalkClosedPointTo (dualNumberZeroLeft K) =
      ((Spec (.of (DualNumber K))).presheaf.stalkCongr
          (Inseparable.of_eq (dualNumberZeroLeft_closedPoint (K := K)))).hom ≫
        (stalkClosedPointIso (.of (DualNumber K))).hom ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom := by
  let φ : CommRingCat.of (DualNumber K) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
  have _ : IsLocalHom φ.hom := isLocalHom_fstHom_dualNumber
  apply TopCat.Presheaf.stalk_hom_ext; intro U hU
  have hmem : IsLocalRing.closedPoint (CommRingCat.of (DualNumber K)) ∈ U :=
    (dualNumberZeroLeft_closedPoint (K := K)) ▸ hU
  have htop : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hmem
  subst htop
  refine (Scheme.germ_stalkClosedPointTo_Spec φ).trans ?_; symm
  refine (TopCat.Presheaf.germ_stalkSpecializes_assoc (Spec (.of (DualNumber K))).presheaf
    (U := ⊤) trivial (specializes_of_eq (dualNumberZeroLeft_closedPoint (K := K)).symm)
    _).trans ?_
  exact germ_stalkClosedPointIso_hom_assoc (.of (DualNumber K)) φ

private noncomputable def dualNumberLeftHom {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) : Spec (.of (DualNumber K)) ⟶ X.left := γ.1.left

private theorem dualNumberZeroLeft_comp_dualNumberLeftHom {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) : dualNumberZeroLeft K ≫ dualNumberLeftHom γ = x₀.left := by
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ γ.1.left = x₀.left
  rw [← dualNumberZeroSection_left K]; exact congrArg Over.Hom.left γ.2

private theorem dualNumberLeftHom_over {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) :
    dualNumberLeftHom γ ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) :=
  Over.w γ.1

private theorem pointedDualNumberHom_closedPoint {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) :
    dualNumberLeftHom γ (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) =
      pointedBasePoint x₀ :=
  (congrArg (dualNumberLeftHom γ) dualNumberZeroLeft_closedPoint.symm).trans
    (congrArg (fun g : Spec (.of K) ⟶ X.left ↦ g (IsLocalRing.closedPoint K))
      (dualNumberZeroLeft_comp_dualNumberLeftHom γ))

private noncomputable def pointedDualNumberStalkHom {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) :
    X.left.presheaf.stalk (pointedBasePoint x₀) ⟶ CommRingCat.of (DualNumber K) :=
  (X.left.presheaf.stalkCongr (Inseparable.of_eq (pointedDualNumberHom_closedPoint γ).symm)).hom ≫
    Scheme.stalkClosedPointTo (dualNumberLeftHom γ)

private theorem spec_pointedDualNumberStalkHom_fromSpecStalk {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) :
    Spec.map (pointedDualNumberStalkHom γ) ≫ X.left.fromSpecStalk (pointedBasePoint x₀) =
      dualNumberLeftHom γ := by
  dsimp only [pointedDualNumberStalkHom, TopCat.Presheaf.stalkCongr_hom]
  refine (congrArg (· ≫ _) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (Spec.map (Scheme.stalkClosedPointTo (dualNumberLeftHom γ)) ≫ ·)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq (pointedDualNumberHom_closedPoint γ)))).trans ?_
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (dualNumberLeftHom γ)

private theorem pointedDualNumberStalkHom_fst {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) (r : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    (pointedDualNumberStalkHom γ r).fst = pointedStalkEval x₀ r := by
  have key : ∀ (g : Spec (.of K) ⟶ X.left) (_hg : dualNumberZeroLeft K ≫ dualNumberLeftHom γ = g)
      (hp : dualNumberLeftHom γ (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) =
        g (IsLocalRing.closedPoint (CommRingCat.of K))),
      (X.left.presheaf.stalkCongr (Inseparable.of_eq hp.symm)).hom ≫
        Scheme.stalkClosedPointTo (dualNumberLeftHom γ) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
      Scheme.stalkClosedPointTo g := by
    rintro _ rfl hp
    have hcomp :=
      (Scheme.stalkClosedPointTo_comp (dualNumberZeroLeft K) (dualNumberLeftHom γ)).trans
      (congrArg ((dualNumberLeftHom γ).stalkMap _ ≫ ·) stalkClosedPointTo_dualNumberZeroLeft)
    have hcongr : (X.left.presheaf.stalkCongr (Inseparable.of_eq hp.symm)).hom ≫
        (dualNumberLeftHom γ).stalkMap (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) =
        (dualNumberLeftHom γ).stalkMap
          (dualNumberZeroLeft K (IsLocalRing.closedPoint (CommRingCat.of K))) ≫
        ((Spec (.of (DualNumber K))).presheaf.stalkCongr
          (Inseparable.of_eq dualNumberZeroLeft_closedPoint)).hom := by
      apply TopCat.Presheaf.stalk_hom_ext; intro U hxU
      refine (TopCat.Presheaf.germ_stalkSpecializes_assoc X.left.presheaf hxU
        (specializes_of_eq hp)
        ((dualNumberLeftHom γ).stalkMap
          (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))))).trans ?_
      refine (Scheme.Hom.germ_stalkMap (dualNumberLeftHom γ) U _
        (show dualNumberLeftHom γ (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) ∈ U
          from hp.symm ▸ hxU)).trans ?_
      symm
      refine (Scheme.Hom.germ_stalkMap_assoc (dualNumberLeftHom γ) U _ hxU _).trans ?_
      exact congrArg ((dualNumberLeftHom γ).app U ≫ ·)
        (TopCat.Presheaf.germ_stalkSpecializes (Spec (.of (DualNumber K))).presheaf
          (show dualNumberZeroLeft K (IsLocalRing.closedPoint (CommRingCat.of K)) ∈
            dualNumberLeftHom γ ⁻¹ᵁ U from hxU)
          (specializes_of_eq dualNumberZeroLeft_closedPoint.symm))
    let tail := (stalkClosedPointIso (.of (DualNumber K))).hom ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
    have hstep : (X.left.presheaf.stalkCongr (Inseparable.of_eq hp.symm)).hom ≫
        Scheme.stalkClosedPointTo (dualNumberLeftHom γ) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
        ((X.left.presheaf.stalkCongr (Inseparable.of_eq hp.symm)).hom ≫
          (dualNumberLeftHom γ).stalkMap
            (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K)))) ≫ tail := by
      simp only [Scheme.stalkClosedPointTo, tail, Category.assoc]
    exact hstep.trans ((congrArg (· ≫ tail) hcongr).trans
      ((Category.assoc _ _ tail).trans hcomp.symm))
  rw [pointedStalkEval_apply]
  exact ConcreteCategory.congr_hom
    (key x₀.left (dualNumberZeroLeft_comp_dualNumberLeftHom γ)
      (pointedDualNumberHom_closedPoint γ)) r

private theorem pointedDualNumberStalkHom_baseRingHom {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    (γ : PointedDualNumberHom x₀) (c : K) :
    pointedDualNumberStalkHom γ (pointedStalkBaseRingHom x₀ c) =
      algebraMap K (DualNumber K) c := by
  let α : CommRingCat.of K ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom (algebraMap K (DualNumber K))
  let s := (Scheme.ΓSpecIso (.of K)).inv c
  rw [pointedStalkBaseRingHom_apply]
  dsimp only [pointedDualNumberStalkHom]
  have h1 := TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf (U := ⊤) trivial
    (specializes_of_eq (pointedDualNumberHom_closedPoint γ)) (X.hom.appTop s)
  have hcomp : (Spec (.of K)).presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo (dualNumberLeftHom γ ≫ X.hom) = (Scheme.ΓSpecIso (.of K)).hom ≫ α :=
    (congrArg (fun ψ : Spec (.of (DualNumber K)) ⟶ Spec (.of K) ↦
        (Spec (.of K)).presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo ψ)
      (dualNumberLeftHom_over γ)).trans (Scheme.germ_stalkClosedPointTo_Spec α)
  have hcomp' : (Spec (.of K)).presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo (dualNumberLeftHom γ ≫ X.hom) =
      X.hom.app ⊤ ≫ X.left.presheaf.germ ⊤ _ trivial ≫
        Scheme.stalkClosedPointTo (dualNumberLeftHom γ) :=
    (congrArg ((Spec (.of K)).presheaf.germ ⊤ _ trivial ≫ ·)
      (Scheme.stalkClosedPointTo_comp (dualNumberLeftHom γ) X.hom)).trans
      (Scheme.Hom.germ_stalkMap_assoc X.hom ⊤ _ trivial _)
  refine (congrArg (Scheme.stalkClosedPointTo (dualNumberLeftHom γ)) h1).trans ?_
  refine (ConcreteCategory.congr_hom (hcomp'.symm.trans hcomp) s).trans ?_
  change α ((Scheme.ΓSpecIso (.of K)).hom ((Scheme.ΓSpecIso (.of K)).inv c)) = _
  rw [Iso.inv_hom_id_apply]; rfl

private theorem sub_pointedStalkBaseRingHom_mem_maximalIdeal (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (r : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    r - pointedStalkBaseRingHom x₀ (pointedStalkEval x₀ r) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk (pointedBasePoint x₀)) := by
  rw [← IsLocalRing.residue_eq_zero_iff]
  apply (pointedResidueFieldRingEquiv x₀).injective
  rw [map_zero, map_sub, map_sub, pointedResidueFieldRingEquiv_residue,
    pointedResidueFieldRingEquiv_residue, ← pointedStalkEval_apply, ← pointedStalkEval_apply,
    stalkClosedPointTo_comp_pointedStalkBaseRingHom, sub_self]

private noncomputable def stalkRingHomOfCotangentFunctional (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀)) :
    (X.left.presheaf.stalk (pointedBasePoint x₀) : Type u) →+* DualNumber K :=
  let ev := pointedStalkEval x₀
  let ιK := pointedStalkBaseRingHom x₀
  { toFun := fun (r : X.left.presheaf.stalk (pointedBasePoint x₀)) ↦
      TrivSqZeroExt.inl (ev r) + TrivSqZeroExt.inr
        (ℓ ((pointedCotangentLinearEquiv x₀).symm ((IsLocalRing.maximalIdeal _).toCotangent
          ⟨r - ιK (ev r), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ r⟩)))
    map_one' := TrivSqZeroExt.ext (by simp [ev]) <| by
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_one]
      rw [((IsLocalRing.maximalIdeal _).toCotangent_eq_zero _).mpr (by simp [ev, ιK]),
        map_zero, map_zero]
    map_zero' := TrivSqZeroExt.ext (by simp [ev]) <| by
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_zero]
      rw [((IsLocalRing.maximalIdeal _).toCotangent_eq_zero _).mpr (by simp [ev, ιK]),
        map_zero, map_zero]
    map_add' := fun r s ↦ by
      have hadd : (⟨r + s - ιK (ev (r + s)),
          sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ (r + s)⟩ : IsLocalRing.maximalIdeal _) =
          ⟨r - ιK (ev r), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ r⟩ +
            ⟨s - ιK (ev s), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ s⟩ := by
        ext; simp only [Submodule.coe_add, map_add]; ring
      refine TrivSqZeroExt.ext (by simp [map_add]) ?_
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [hadd, map_add, map_add, map_add]
    map_mul' := fun r s ↦ by
      let mr : IsLocalRing.maximalIdeal _ :=
        ⟨r - ιK (ev r), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ r⟩
      let ms : IsLocalRing.maximalIdeal _ :=
        ⟨s - ιK (ev s), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ s⟩
      have hcot : (IsLocalRing.maximalIdeal _).toCotangent
          ⟨r * s - ιK (ev (r * s)), sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ (r * s)⟩ =
          (pointedResidueFieldRingEquiv x₀).symm (ev s) •
              (IsLocalRing.maximalIdeal _).toCotangent mr
          + (pointedResidueFieldRingEquiv x₀).symm (ev r) •
            (IsLocalRing.maximalIdeal _).toCotangent ms := by
        rw [← residue_pointedStalkBaseRingHom x₀ (ev s),
          ← residue_pointedStalkBaseRingHom x₀ (ev r)]
        change _ = ιK (ev s) • (IsLocalRing.maximalIdeal _).toCotangent mr +
          ιK (ev r) • (IsLocalRing.maximalIdeal _).toCotangent ms
        rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
        have hd : (r * s - ιK (ev (r * s))) - (ιK (ev s) * mr.1 + ιK (ev r) * ms.1) =
            mr.1 * ms.1 := by rw [map_mul, map_mul]; dsimp only [mr, ms]; ring
        change (r * s - ιK (ev (r * s))) - (ιK (ev s) * mr.1 + ιK (ev r) * ms.1) ∈ _
        rw [hd, pow_two]; exact Submodule.mul_mem_mul mr.2 ms.2
      refine TrivSqZeroExt.ext (by simp) ?_
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have hsmul (c : K) (z : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left
          (pointedBasePoint x₀)) :
          (pointedCotangentLinearEquiv x₀).symm ((pointedResidueFieldRingEquiv x₀).symm c • z) =
            c • (pointedCotangentLinearEquiv x₀).symm z :=
        (pointedCotangentLinearEquiv x₀).injective (by simp)
      rw [hcot, map_add, hsmul, hsmul, map_add, ℓ.map_smul, ℓ.map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [mr, ms]; ring }

private noncomputable def stalkHomOfCotangentFunctional (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀)) :
    X.left.presheaf.stalk (pointedBasePoint x₀) ⟶ CommRingCat.of (DualNumber K) :=
  CommRingCat.ofHom (stalkRingHomOfCotangentFunctional x₀ ℓ)

private theorem stalkHomOfCotangentFunctional_fst (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀))
    (r : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    (stalkHomOfCotangentFunctional x₀ ℓ r).fst = pointedStalkEval x₀ r := by
  change (stalkRingHomOfCotangentFunctional x₀ ℓ r).fst = _
  dsimp [stalkRingHomOfCotangentFunctional]; simp

private theorem stalkHomOfCotangentFunctional_snd (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀))
    (r : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    (stalkHomOfCotangentFunctional x₀ ℓ r).snd =
      ℓ ((pointedCotangentLinearEquiv x₀).symm ((IsLocalRing.maximalIdeal _).toCotangent
        ⟨r - pointedStalkBaseRingHom x₀ (pointedStalkEval x₀ r),
          sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ r⟩)) := by
  change (stalkRingHomOfCotangentFunctional x₀ ℓ r).snd = _
  dsimp [stalkRingHomOfCotangentFunctional]; simp

private instance isLocalHom_stalkHomOfCotangentFunctional (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀)) :
    IsLocalHom (stalkHomOfCotangentFunctional x₀ ℓ).hom where
  map_nonunit r hr := by
    have hfst : IsUnit (pointedStalkEval x₀ r) := by
      rw [← stalkHomOfCotangentFunctional_fst x₀ ℓ r]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hr
    exact IsLocalHom.map_nonunit r hfst

private theorem stalkHomOfCotangentFunctional_comp_fstHom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀)) :
    stalkHomOfCotangentFunctional x₀ ℓ ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
      Scheme.stalkClosedPointTo x₀.left := by
  ext r; exact (stalkHomOfCotangentFunctional_fst x₀ ℓ r).trans (pointedStalkEval_apply x₀ r)

private theorem baseRingHom_comp_stalkHomOfCotangentFunctional (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (ℓ : Module.Dual K (PointedCotangentSpace x₀)) :
    CommRingCat.ofHom (pointedStalkBaseRingHom x₀) ≫ stalkHomOfCotangentFunctional x₀ ℓ =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
  ext c
  · change (stalkHomOfCotangentFunctional x₀ ℓ (pointedStalkBaseRingHom x₀ c)).fst = _
    rw [stalkHomOfCotangentFunctional_fst, stalkClosedPointTo_comp_pointedStalkBaseRingHom]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  · change (stalkHomOfCotangentFunctional x₀ ℓ (pointedStalkBaseRingHom x₀ c)).snd = _
    rw [stalkHomOfCotangentFunctional_snd]
    rw [((IsLocalRing.maximalIdeal _).toCotangent_eq_zero _).mpr (by simp),
      map_zero, map_zero]
    simp [TrivSqZeroExt.algebraMap_eq_inl]

private noncomputable def cotangentFunctionalOfDualNumberHom
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (γ : PointedDualNumberHom x₀) :
    Module.Dual K (PointedCotangentSpace x₀) :=
  let φ := pointedDualNumberStalkHom γ
  let _ : Algebra K (X.left.presheaf.stalk (pointedBasePoint x₀)) :=
    (pointedStalkBaseRingHom x₀).toAlgebra
  let linMax : IsLocalRing.maximalIdeal (X.left.presheaf.stalk (pointedBasePoint x₀)) →ₗ[K] K :=
    { toFun m := (φ m.1).snd
      map_add' _ _ := by simp [map_add]
      map_smul' c m := by
        change (φ (pointedStalkBaseRingHom x₀ c * m.1)).snd = c * (φ m.1).snd
        rw [map_mul, pointedDualNumberStalkHom_baseRingHom γ c]
        simp [TrivSqZeroExt.algebraMap_eq_inl] }
  have hmul (x y : IsLocalRing.maximalIdeal (X.left.presheaf.stalk (pointedBasePoint x₀))) :
      linMax (x * y) = 0 := by
    have hx : (φ x.1).fst = 0 := by
      rw [pointedDualNumberStalkHom_fst, pointedStalkEval_apply,
        ← pointedResidueFieldRingEquiv_residue, (IsLocalRing.residue_eq_zero_iff _).mpr x.2,
        map_zero]
    have hy : (φ y.1).fst = 0 := by
      rw [pointedDualNumberStalkHom_fst, pointedStalkEval_apply,
        ← pointedResidueFieldRingEquiv_residue, (IsLocalRing.residue_eq_zero_iff _).mpr y.2,
        map_zero]
    change (φ (x.1 * y.1)).snd = 0
    rw [map_mul]; simp [TrivSqZeroExt.snd_mul, hx, hy]
  let L := Ideal.Cotangent.lift linMax hmul
  { toFun ω := L (pointedCotangentLinearEquiv x₀ ω)
    map_add' _ _ := by simp [map_add]
    map_smul' c ω := by
      have hsmul : (pointedResidueFieldRingEquiv x₀).symm c • pointedCotangentLinearEquiv x₀ ω =
          c • pointedCotangentLinearEquiv x₀ ω := by
        rw [← residue_pointedStalkBaseRingHom x₀ c]; rfl
      rw [RingHom.id_apply, pointedCotangentLinearEquiv_smul_field, hsmul, L.map_smul] }

private theorem cotangentFunctionalOfDualNumberHom_toCotangent
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (γ : PointedDualNumberHom x₀)
    (m : IsLocalRing.maximalIdeal (X.left.presheaf.stalk (pointedBasePoint x₀))) :
    cotangentFunctionalOfDualNumberHom x₀ γ
      ((pointedCotangentLinearEquiv x₀).symm ((IsLocalRing.maximalIdeal _).toCotangent m)) =
      (pointedDualNumberStalkHom γ m.1).snd := by
  unfold cotangentFunctionalOfDualNumberHom
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  rfl

/-- Functor-of-points bijection `T_{x₀} X ≃ PointedDualNumberHom x₀` identifying Zariski tangent
vectors at `x₀` with pointed `Spec K[ε]`-morphisms into `(X, x₀)`. -/
noncomputable def pointedTangentDualNumberEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    PointedTangentSpace x₀ ≃ PointedDualNumberHom x₀ where
  toFun v :=
    let φ := stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ v)
    let g : Spec (.of (DualNumber K)) ⟶ X.left :=
      Spec.map φ ≫ X.left.fromSpecStalk (pointedBasePoint x₀)
    have hover : g ≫ X.hom = (dualNumberOver K).hom := by
      have hfrom : X.left.fromSpecStalk (pointedBasePoint x₀) ≫ X.hom =
          Spec.map (CommRingCat.ofHom (pointedStalkBaseRingHom x₀)) :=
        fromSpecStalk_pointedBasePoint_comp_hom x₀
      dsimp only [g, dualNumberOver_hom]
      rw [Category.assoc, hfrom, ← Spec.map_comp]
      exact congrArg Spec.map (baseRingHom_comp_stalkHomOfCotangentFunctional x₀ _)
    have hsec : dualNumberZeroLeft K ≫ g = x₀.left :=
      (Spec.map_comp_assoc _ _ _).symm.trans
        ((congrArg (fun ψ ↦ Spec.map ψ ≫ _) (stalkHomOfCotangentFunctional_comp_fstHom x₀ _)).trans
          (Scheme.Spec_stalkClosedPointTo_fromSpecStalk x₀.left))
    ⟨Over.homMk g hover, Over.OverMorphism.ext (by
      change (dualNumberZeroSection K).left ≫ g = x₀.left
      exact (congrArg (· ≫ g) (dualNumberZeroSection_left K)).trans hsec)⟩
  invFun γ := (pointedTangentEval x₀).symm (cotangentFunctionalOfDualNumberHom x₀ γ)
  left_inv v := by
    apply (pointedTangentEval x₀).injective
    rw [LinearEquiv.apply_symm_apply]; ext ω
    obtain ⟨m, hm⟩ := (IsLocalRing.maximalIdeal _).toCotangent_surjective
      (pointedCotangentLinearEquiv x₀ ω)
    have hω : ω = (pointedCotangentLinearEquiv x₀).symm
        ((IsLocalRing.maximalIdeal _).toCotangent m) := by rw [hm, LinearEquiv.symm_apply_apply]
    rw [hω]
    refine (cotangentFunctionalOfDualNumberHom_toCotangent x₀ _ m).trans ?_
    let φ := stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ v)
    let g : Spec (.of (DualNumber K)) ⟶ X.left :=
      Spec.map φ ≫ X.left.fromSpecStalk (pointedBasePoint x₀)
    have hpt :
        g (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) = pointedBasePoint x₀ := by
      have _ : IsLocalHom φ.hom := isLocalHom_stalkHomOfCotangentFunctional x₀ _
      change X.left.fromSpecStalk (pointedBasePoint x₀)
          (Spec.map φ (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K)))) =
            pointedBasePoint x₀
      rw [Spec_closedPoint (f := φ), Scheme.fromSpecStalk_closedPoint]
    have hstalk : (X.left.presheaf.stalkCongr (Inseparable.of_eq hpt.symm)).hom ≫
        Scheme.stalkClosedPointTo g = φ := by
      apply TopCat.Presheaf.stalk_hom_ext; intro U hxU
      refine (TopCat.Presheaf.germ_stalkSpecializes_assoc X.left.presheaf hxU
        (specializes_of_eq hpt) (Scheme.stalkClosedPointTo g)).trans ?_
      exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk φ U (hpt.symm ▸ hxU)
    have hm0 : pointedStalkEval x₀ m.1 = 0 := by
      rw [pointedStalkEval_apply, ← pointedResidueFieldRingEquiv_residue,
        (IsLocalRing.residue_eq_zero_iff _).mpr m.2, map_zero]
    change (((X.left.presheaf.stalkCongr _).hom ≫ Scheme.stalkClosedPointTo g) m.1).snd =
      pointedTangentEval x₀ v ((pointedCotangentLinearEquiv x₀).symm
        ((IsLocalRing.maximalIdeal _).toCotangent m))
    have hstalk' : (X.left.presheaf.stalkCongr _).hom ≫ Scheme.stalkClosedPointTo g = φ := hstalk
    rw [hstalk', stalkHomOfCotangentFunctional_snd]
    have hsub : (⟨m.1 - pointedStalkBaseRingHom x₀ (pointedStalkEval x₀ m.1),
        sub_pointedStalkBaseRingHom_mem_maximalIdeal x₀ m.1⟩ : IsLocalRing.maximalIdeal _) = m := by
      ext; simp [hm0]
    rw [hsub]
  right_inv γ := by
    apply PointedDualNumberHom.ext; apply Over.OverMorphism.ext
    change Spec.map (stalkHomOfCotangentFunctional x₀
        (pointedTangentEval x₀ ((pointedTangentEval x₀).symm
          (cotangentFunctionalOfDualNumberHom x₀ γ)))) ≫
      X.left.fromSpecStalk (pointedBasePoint x₀) = dualNumberLeftHom γ
    rw [LinearEquiv.apply_symm_apply]
    suffices hφ : stalkHomOfCotangentFunctional x₀ (cotangentFunctionalOfDualNumberHom x₀ γ) =
        pointedDualNumberStalkHom γ by
      exact (congrArg (fun ψ ↦ Spec.map ψ ≫ _) hφ).trans
        (spec_pointedDualNumberStalkHom_fromSpecStalk γ)
    ext r
    · exact (stalkHomOfCotangentFunctional_fst x₀ _ r).trans
        (pointedDualNumberStalkHom_fst γ r).symm
    · rw [stalkHomOfCotangentFunctional_snd, cotangentFunctionalOfDualNumberHom_toCotangent]
      change (pointedDualNumberStalkHom γ
        (r - pointedStalkBaseRingHom x₀ (pointedStalkEval x₀ r))).snd =
        (pointedDualNumberStalkHom γ r).snd
      rw [map_sub, pointedDualNumberStalkHom_baseRingHom γ, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, sub_zero]

/-- Additive commutative group structure on `PointedDualNumberHom x₀` transported along
`pointedTangentDualNumberEquiv x₀`. -/
noncomputable instance instAddCommGroupPointedDualNumberHom
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : AddCommGroup (PointedDualNumberHom x₀) :=
  (pointedTangentDualNumberEquiv x₀).symm.addCommGroup

/-- `K`-vector space structure on `PointedDualNumberHom x₀` transported along
`pointedTangentDualNumberEquiv x₀`. -/
noncomputable instance instModulePointedDualNumberHom
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Module K (PointedDualNumberHom x₀) :=
  AddEquiv.module K (pointedTangentDualNumberEquiv x₀).symm.addEquiv

/-- Canonical `K`-linear isomorphism `T_{x₀} X ≃ₗ[K] PointedDualNumberHom x₀`. -/
noncomputable def pointedTangentDualNumberLinearEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    PointedTangentSpace x₀ ≃ₗ[K] PointedDualNumberHom x₀ :=
  (AddEquiv.linearEquiv K (pointedTangentDualNumberEquiv x₀).symm.addEquiv).symm

/-- Explicit unfolding equation for `pointedTangentDualNumberLinearEquiv`. -/
theorem pointedTangentDualNumberLinearEquiv_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedTangentDualNumberLinearEquiv x₀ =
      (AddEquiv.linearEquiv K (pointedTangentDualNumberEquiv x₀).symm.addEquiv).symm := by
  unfold pointedTangentDualNumberLinearEquiv; rfl

/-- Underlying function of `pointedTangentDualNumberLinearEquiv x₀` agrees with
`pointedTangentDualNumberEquiv x₀`. -/
@[simp, grind =]
theorem pointedTangentDualNumberLinearEquiv_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (v : PointedTangentSpace x₀) :
    pointedTangentDualNumberLinearEquiv x₀ v = pointedTangentDualNumberEquiv x₀ v := by
  unfold pointedTangentDualNumberLinearEquiv; rfl

/-- Underlying inverse of `pointedTangentDualNumberLinearEquiv x₀` agrees with
`(pointedTangentDualNumberEquiv x₀).symm`. -/
@[simp, grind =]
theorem pointedTangentDualNumberLinearEquiv_symm_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (γ : PointedDualNumberHom x₀) :
    (pointedTangentDualNumberLinearEquiv x₀).symm γ =
      (pointedTangentDualNumberEquiv x₀).symm γ := by
  unfold pointedTangentDualNumberLinearEquiv; rfl

/-- Naturality of `pointedTangentDualNumberEquiv` along pointed `K`-morphisms. -/
@[simp, grind =]
theorem pointedTangentDualNumberEquiv_naturality {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y} (f : X ⟶ Y) (hf : x₀ ≫ f = y₀)
    (v : PointedTangentSpace x₀) :
    (pointedTangentDualNumberEquiv y₀ (pointedTangentMap f hf v)).1 =
      (pointedTangentDualNumberEquiv x₀ v).1 ≫ f := by
  symm; apply Over.OverMorphism.ext; unfold pointedTangentDualNumberEquiv
  change (Spec.map (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ v)) ≫
      X.left.fromSpecStalk (pointedBasePoint x₀)) ≫ f.left =
    Spec.map (stalkHomOfCotangentFunctional y₀
      (pointedTangentEval y₀ (pointedTangentMap f hf v))) ≫
      Y.left.fromSpecStalk (pointedBasePoint y₀)
  rw [Category.assoc, ← SpecMap_pointedStalkMap_fromSpecStalk f hf, ← Spec.map_comp_assoc]
  congr 2; ext b
  · change (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ v) (pointedStalkMap f hf b)).fst
      = (stalkHomOfCotangentFunctional y₀ (pointedTangentEval y₀ (pointedTangentMap f hf v)) b).fst
    rw [stalkHomOfCotangentFunctional_fst, stalkHomOfCotangentFunctional_fst,
      stalkClosedPointTo_pointedStalkMap]
  · change (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ v) (pointedStalkMap f hf b)).snd
      = (stalkHomOfCotangentFunctional y₀ (pointedTangentEval y₀ (pointedTangentMap f hf v)) b).snd
    rw [stalkHomOfCotangentFunctional_snd, stalkHomOfCotangentFunctional_snd,
      pointedTangentEval_pointedTangentMap]
    congr 1; apply (pointedCotangentLinearEquiv x₀).injective
    rw [pointedCotangentMap_toCotangent, LinearEquiv.apply_symm_apply]
    refine congrArg (IsLocalRing.maximalIdeal _).toCotangent (Subtype.ext ?_)
    simp [map_sub, stalkClosedPointTo_pointedStalkMap, pointedStalkMap_comp_baseRingHom]

/-- Under `pointedTangentDualNumberEquiv`, `0 ∈ T_{x₀} X` corresponds to `toUnit _ ≫ x₀`. -/
@[simp, grind =]
theorem pointedTangentDualNumberEquiv_zero (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    (pointedTangentDualNumberEquiv x₀ 0).1 = toUnit (dualNumberOver K) ≫ x₀ := by
  apply Over.OverMorphism.ext; unfold pointedTangentDualNumberEquiv
  change Spec.map (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ 0)) ≫
      X.left.fromSpecStalk (pointedBasePoint x₀) =
    Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ x₀.left
  have hφ : stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ 0) =
      Scheme.stalkClosedPointTo x₀.left ≫ CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    ext r
    · change (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ 0) r).fst =
        (algebraMap K (DualNumber K) (Scheme.stalkClosedPointTo x₀.left r)).fst
      rw [stalkHomOfCotangentFunctional_fst, pointedStalkEval_apply,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
    · change (stalkHomOfCotangentFunctional x₀ (pointedTangentEval x₀ 0) r).snd =
        (algebraMap K (DualNumber K) (Scheme.stalkClosedPointTo x₀.left r)).snd
      rw [stalkHomOfCotangentFunctional_snd, map_zero, LinearMap.zero_apply,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
  exact (congrArg (fun ψ ↦ Spec.map ψ ≫ _) hφ).trans
    ((Spec.map_comp_assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk x₀.left)))

private theorem isNilpotent_ker_fstHom_dualNumber :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [pow_two (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom)]
  refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
  change a.fst = 0 at ha; change b.fst = 0 at hb
  ext <;> simp [ha, hb]

/-- If `X.hom : X.left ⟶ Spec (.of K)` is formally unramified, then `PointedTangentSpace x₀` is a
subsingleton. -/
instance subsingleton_pointedTangentSpace_of_formallyUnramified
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) [FormallyUnramified X.hom] :
    Subsingleton (PointedTangentSpace x₀) := by
  let p₀ := pointedBasePoint x₀
  let _ : Algebra K (X.left.presheaf.stalk p₀) := (pointedStalkBaseRingHom x₀).toAlgebra
  have hfu_stalk : (X.hom.stalkMap p₀).hom.FormallyUnramified :=
    FormallyUnramified.stalkMap X.hom p₀
  have hfu_iso : ((stalkClosedPointIso (.of K)).inv ≫
      ((Spec (.of K)).presheaf.stalkCongr
        (Inseparable.of_eq (hom_pointedBasePoint x₀).symm)).hom).hom.FormallyUnramified :=
    RingHom.FormallyUnramified.of_surjective (ConcreteCategory.bijective_of_isIso _).2
  have hbase_eq : pointedStalkBaseRingHom x₀ =
      (((stalkClosedPointIso (.of K)).inv ≫
        ((Spec (.of K)).presheaf.stalkCongr
          (Inseparable.of_eq (hom_pointedBasePoint x₀).symm)).hom) ≫
        X.hom.stalkMap p₀).hom := by
    ext c
    rw [pointedStalkBaseRingHom_apply]
    have hc : (stalkClosedPointIso (.of K)).inv c =
        (Spec (.of K)).presheaf.germ ⊤ (IsLocalRing.closedPoint (CommRingCat.of K)) trivial
          ((Scheme.ΓSpecIso (.of K)).inv c) := by
      rw [← ΓSpecIso_hom_stalkClosedPointIso_inv]; simp
    let hsp_pf : X.hom p₀ ⤳ IsLocalRing.closedPoint (CommRingCat.of K) :=
      specializes_of_eq (hom_pointedBasePoint x₀)
    have hsp := TopCat.Presheaf.germ_stalkSpecializes_apply (Spec (.of K)).presheaf (U := ⊤)
      trivial hsp_pf ((Scheme.ΓSpecIso (.of K)).inv c)
    change X.left.presheaf.germ ⊤ p₀ trivial (X.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
      (X.hom.stalkMap p₀) (((Spec (.of K)).presheaf.stalkSpecializes hsp_pf)
        ((stalkClosedPointIso (.of K)).inv c))
    rw [hc, hsp]
    exact (Scheme.Hom.germ_stalkMap_apply X.hom ⊤ p₀ trivial _).symm
  have _ : Algebra.FormallyUnramified K (X.left.presheaf.stalk p₀) := by
    rw [← RingHom.formallyUnramified_algebraMap]
    change (pointedStalkBaseRingHom x₀).FormallyUnramified
    rw [hbase_eq, CommRingCat.hom_comp]
    exact RingHom.FormallyUnramified.comp hfu_iso hfu_stalk
  have _ : Subsingleton (PointedDualNumberHom x₀) := ⟨fun γ₁ γ₂ ↦ by
    apply PointedDualNumberHom.ext; apply Over.OverMorphism.ext
    change dualNumberLeftHom γ₁ = dualNumberLeftHom γ₂
    let α₁ : X.left.presheaf.stalk p₀ →ₐ[K] DualNumber K :=
      ⟨(pointedDualNumberStalkHom γ₁).hom, pointedDualNumberStalkHom_baseRingHom γ₁⟩
    let α₂ : X.left.presheaf.stalk p₀ →ₐ[K] DualNumber K :=
      ⟨(pointedDualNumberStalkHom γ₂).hom, pointedDualNumberStalkHom_baseRingHom γ₂⟩
    have hα : α₁ = α₂ := Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom K K K).toRingHom
      isNilpotent_ker_fstHom_dualNumber α₁ α₂ fun r ↦
        (pointedDualNumberStalkHom_fst γ₁ r).trans (pointedDualNumberStalkHom_fst γ₂ r).symm
    have hψ : pointedDualNumberStalkHom γ₁ = pointedDualNumberStalkHom γ₂ :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom hα)
    rw [← spec_pointedDualNumberStalkHom_fromSpecStalk γ₁,
      ← spec_pointedDualNumberStalkHom_fromSpecStalk γ₂, hψ]⟩
  exact (pointedTangentDualNumberEquiv x₀).injective.subsingleton

/-- The Zariski tangent space `Lie(Spec K)` of `𝟙_ (Over (Spec (.of K)))` is a subsingleton. -/
instance subsingleton_pointedTangentSpace_tensorUnit
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ 𝟙_ (Over (Spec (.of K)))) :
    Subsingleton (PointedTangentSpace x₀) := by
  have _ : FormallyUnramified (𝟙_ (Over (Spec (.of K)))).hom :=
    inferInstanceAs (FormallyUnramified (𝟙 (Spec (.of K))))
  exact subsingleton_pointedTangentSpace_of_formallyUnramified x₀

/-- Any constant section morphism `toUnit X ≫ y₀ : X ⟶ Y` induces the zero `K`-linear map on
pointed Zariski tangent spaces. -/
@[simp, grind =]
theorem pointedTangentMap_toUnit_comp (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    pointedTangentMap (toUnit X ≫ y₀) (comp_toUnit_comp_section x₀ y₀) = 0 := by
  have htu : x₀ ≫ toUnit X = 𝟙 (𝟙_ (Over (Spec (.of K)))) := toUnit_unique (x₀ ≫ toUnit X) (𝟙 _)
  rw [pointedTangentMap_comp (toUnit X) y₀ htu (Category.id_comp y₀)]
  ext v
  have hzero : pointedTangentMap (toUnit X) htu v = 0 := Subsingleton.elim _ _
  simp [hzero]

/-- For any monoid schemes `G, H` over `Spec K`, `Lie(1 : G ⟶ H) = 0`. -/
@[simp, grind =]
theorem lieMap_one (G H : Over (Spec (.of K))) [MonObj G] [MonObj H] :
    lieMap (1 : G ⟶ H) = 0 := by
  have h1 : (1 : G ⟶ H) = toUnit G ≫ η[H] := Hom.one_def
  have _ : IsOneHom (toUnit G ≫ η[H]) := h1 ▸ inferInstance
  rw [lieMap_congr h1, lieMap_def, pointedTangentMap_toUnit_comp]

end FieldDualNumber

end DualNumberBridge

end AlgebraicGeometry

end PaperLib
