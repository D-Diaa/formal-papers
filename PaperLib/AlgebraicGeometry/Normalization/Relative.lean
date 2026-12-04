module

public import TauCeti.AlgebraicGeometry.Normalization.Basic

import PaperLib.AlgebraicGeometry.Cover.Refinement
import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-!
# Square Functoriality, Idempotence, and Integral Towers for Relative Normalization

Let $f : X \to Y$ be a quasi-compact and quasi-separated morphism of schemes, with relative
normalization factorization $X \xrightarrow{\iota_f} Y^{\nu, f} \xrightarrow{\pi_f} Y$. This module
develops the two-sided square functoriality, smooth base-change Cartesianness, idempotence,
integral-tower invariance, affine coordinate-ring description, and dominant surjectivity of
relative normalization:

1. **Square functoriality (`SquareFunctoriality`)**: Given quasi-compact quasi-separated morphisms
   $f_1 : X_1 \to Y_1$ and $f_2 : X_2 \to Y_2$ and a commutative square $f_1 \gg b = a \gg f_2$,
   we construct the unique induced morphism `AlgebraicGeometry.Scheme.Hom.normalizationMapSq`
   between relative normalizations commuting with both `toNormalization` and `fromNormalization`,
   establish identity, composition, and agreement with
   `AlgebraicGeometry.Scheme.Hom.normalizationMap` when $b = \mathrm{id}$, prove that smooth
   Cartesian squares induce Cartesian squares on normalizations
   (`AlgebraicGeometry.Scheme.Hom.isPullback_normalizationMapSq_of_smooth`), and package arrow
   isomorphisms via `AlgebraicGeometry.Scheme.Hom.normalizationCongrIso`.
2. **Idempotence and integral towers (`TowerAndIdempotence`)**: We prove that the relative
   normalization of $Y^{\nu, f}$ along $\iota_f = f.\mathrm{toNormalization}$ has an isomorphism
   as its structural projection
   (`AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_toNormalization`,
   `AlgebraicGeometry.Scheme.Hom.toNormalizationNormalizationIso`), and that post-composing $f$
   with an integral morphism $g : Y \to Z$ leaves the relative normalization canonically unchanged
   (`AlgebraicGeometry.Scheme.Hom.normalizationCompIsoOfIsIntegralHom`).
3. **Affine description and dominant surjectivity (`AffineAndDominant`)**: We package the integral
   closure subring of a ring homomorphism $\varphi : A \to B$ (`RingHom.integralClosureRing`,
   `RingHom.integralClosureValRingHom`, `RingHom.integralClosureAlgebraMap`), establish canonical
   isomorphisms `AlgebraicGeometry.Scheme.Hom.normalizationToSpecIso` and
   `AlgebraicGeometry.Scheme.Hom.normalizationSpecIso` over affine targets, prove that dominant
   morphisms induce surjective (and dominant) normalization projections, and exhibit
   domain-authentic nontrivial positive and negative witnesses on $\mathrm{Spec}(\mathbb{Z})$ and
   $\mathrm{Spec}(\mathbb{Q}[t])$.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.normalizationMapSq`,
  `AlgebraicGeometry.Scheme.Hom.isPullback_normalizationMapSq_of_smooth`,
  `AlgebraicGeometry.Scheme.Hom.normalizationCongrIso`
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_toNormalization`,
  `AlgebraicGeometry.Scheme.Hom.toNormalizationNormalizationIso`,
  `AlgebraicGeometry.Scheme.Hom.normalizationCompIsoOfIsIntegralHom`
* `RingHom.integralClosureRing`, `RingHom.integralClosureValRingHom`,
  `RingHom.integralClosureAlgebraMap`
* `AlgebraicGeometry.Scheme.Hom.normalizationToSpecIso`,
  `AlgebraicGeometry.Scheme.Hom.normalizationSpecIso`
* `AlgebraicGeometry.Scheme.Hom.isDominant_fromNormalization`,
  `AlgebraicGeometry.Scheme.Hom.surjective_fromNormalization`
-/

@[expose] public section

open CategoryTheory Limits
open scoped Polynomial

namespace RingHom

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- The integral closure subring of $B$ over $A$ along a ring homomorphism $\varphi : A \to+* B$,
consisting of all elements of $B$ that are integral over $A$ with respect to $\varphi$. -/
def integralClosureRing (φ : A →+* B) : Subring B where
  carrier := { b : B | φ.IsIntegralElem b }
  zero_mem' := φ.isIntegralElem_zero
  one_mem' := φ.isIntegralElem_one
  add_mem' hx hy := hx.add φ hy
  neg_mem' hx := hx.neg φ
  mul_mem' hx hy := hx.mul φ hy

/-- Definitional unfolding of the carrier of `RingHom.integralClosureRing`. -/
theorem integralClosureRing_def (φ : A →+* B) :
    (φ.integralClosureRing : Set B) = { b : B | φ.IsIntegralElem b } :=
  rfl

/-- An element `b : B` belongs to `φ.integralClosureRing` if and only if it is integral over
`A` along `φ`. -/
@[simp, grind =]
theorem mem_integralClosureRing_iff (φ : A →+* B) {b : B} :
    b ∈ φ.integralClosureRing ↔ φ.IsIntegralElem b :=
  Iff.rfl

/-- The canonical injective subring inclusion `φ.integralClosureRing →+* B`. -/
def integralClosureValRingHom (φ : A →+* B) : φ.integralClosureRing →+* B :=
  φ.integralClosureRing.subtype

/-- Definitional unfolding of `RingHom.integralClosureValRingHom`. -/
theorem integralClosureValRingHom_def (φ : A →+* B) :
    φ.integralClosureValRingHom = φ.integralClosureRing.subtype :=
  rfl

/-- Applying `φ.integralClosureValRingHom` returns the underlying element in `B`. -/
@[simp, grind =]
theorem integralClosureValRingHom_apply (φ : A →+* B) (x : φ.integralClosureRing) :
    φ.integralClosureValRingHom x = x.1 :=
  rfl

/-- The subring inclusion `φ.integralClosureValRingHom` is injective. -/
theorem integralClosureValRingHom_injective (φ : A →+* B) :
    Function.Injective φ.integralClosureValRingHom :=
  Subtype.val_injective

/-- The canonical integral ring homomorphism `A →+* φ.integralClosureRing` restricting the codomain
of $\varphi$. -/
def integralClosureAlgebraMap (φ : A →+* B) : A →+* φ.integralClosureRing :=
  φ.codRestrict φ.integralClosureRing fun _ ↦ φ.isIntegralElem_map

/-- Definitional unfolding of `RingHom.integralClosureAlgebraMap`. -/
theorem integralClosureAlgebraMap_def (φ : A →+* B) :
    φ.integralClosureAlgebraMap =
      φ.codRestrict φ.integralClosureRing (fun _ ↦ φ.isIntegralElem_map) :=
  rfl

/-- Applying `φ.integralClosureAlgebraMap` to `a : A` yields `φ a` as an element of
`φ.integralClosureRing`. -/
@[simp, grind =]
theorem integralClosureAlgebraMap_apply (φ : A →+* B) (a : A) :
    φ.integralClosureAlgebraMap a = ⟨φ a, φ.isIntegralElem_map⟩ :=
  rfl

/-- Evaluating `φ.integralClosureValRingHom` on `φ.integralClosureAlgebraMap a` recovers `φ a`. -/
@[simp, grind =]
theorem integralClosureValRingHom_integralClosureAlgebraMap (φ : A →+* B) (a : A) :
    φ.integralClosureValRingHom (φ.integralClosureAlgebraMap a) = φ a :=
  rfl

/-- Composing `φ.integralClosureValRingHom` with `φ.integralClosureAlgebraMap` recovers `φ`. -/
@[simp, grind =]
theorem integralClosureValRingHom_comp_integralClosureAlgebraMap (φ : A →+* B) :
    φ.integralClosureValRingHom.comp φ.integralClosureAlgebraMap = φ := by
  ext a
  rfl

/-- The canonical ring homomorphism `φ.integralClosureAlgebraMap : A →+* φ.integralClosureRing` is
integral. -/
theorem isIntegral_integralClosureAlgebraMap (φ : A →+* B) :
    φ.integralClosureAlgebraMap.IsIntegral := by
  intro x
  obtain ⟨p, hp, hpe⟩ := x.2
  refine ⟨p, hp, ?_⟩
  apply φ.integralClosureValRingHom_injective
  rw [map_zero, Polynomial.hom_eval₂, integralClosureValRingHom_comp_integralClosureAlgebraMap,
    integralClosureValRingHom_apply]
  exact hpe

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

section SquareFunctoriality

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Scheme.{u}}

/-- Given quasi-compact quasi-separated morphisms `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` and morphisms
`a : X₁ ⟶ X₂` and `b : Y₁ ⟶ Y₂` forming a commutative square `f₁ ≫ b = a ≫ f₂`, this is the
canonical induced morphism `f₁.normalization ⟶ f₂.normalization` between relative normalizations. -/
@[stacks 035J]
noncomputable def normalizationMapSq (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (H : f₁ ≫ b = a ≫ f₂) :
    f₁.normalization ⟶ f₂.normalization :=
  f₁.normalizationDesc
    (pullback.lift (a ≫ f₂.toNormalization) f₁
      (by rw [Category.assoc, f₂.toNormalization_fromNormalization, H]))
    (pullback.snd f₂.fromNormalization b)
    (by simp) ≫ pullback.fst f₂.fromNormalization b

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.normalizationMapSq`. -/
theorem normalizationMapSq_def (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (H : f₁ ≫ b = a ≫ f₂) :
    normalizationMapSq f₁ f₂ a b H =
      f₁.normalizationDesc
        (pullback.lift (a ≫ f₂.toNormalization) f₁
          (by rw [Category.assoc, f₂.toNormalization_fromNormalization, H]))
        (pullback.snd f₂.fromNormalization b)
        (by simp) ≫ pullback.fst f₂.fromNormalization b :=
  rfl

/-- Commutativity of `normalizationMapSq` with `toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationMapSq (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (H : f₁ ≫ b = a ≫ f₂) :
    f₁.toNormalization ≫ normalizationMapSq f₁ f₂ a b H = a ≫ f₂.toNormalization := by
  simp [normalizationMapSq]

/-- Commutativity of `normalizationMapSq` with `fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationMapSq_fromNormalization (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (H : f₁ ≫ b = a ≫ f₂) :
    normalizationMapSq f₁ f₂ a b H ≫ f₂.fromNormalization = f₁.fromNormalization ≫ b := by
  rw [normalizationMapSq, Category.assoc, pullback.condition,
    ← Category.assoc, f₁.normalizationDesc_comp]

/-- Uniqueness characterization of `normalizationMapSq`: any morphism `g : f₁.normalization ⟶
f₂.normalization` intertwining `toNormalization` with `a` and `fromNormalization` with `b` equals
`normalizationMapSq f₁ f₂ a b H`. -/
theorem eq_normalizationMapSq {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} (H : f₁ ≫ b = a ≫ f₂)
    {g : f₁.normalization ⟶ f₂.normalization}
    (h_to : f₁.toNormalization ≫ g = a ≫ f₂.toNormalization)
    (h_from : g ≫ f₂.fromNormalization = f₁.fromNormalization ≫ b) :
    g = normalizationMapSq f₁ f₂ a b H := by
  set u := f₁.normalizationDesc
    (pullback.lift (a ≫ f₂.toNormalization) f₁
      (by rw [Category.assoc, f₂.toNormalization_fromNormalization, H]))
    (pullback.snd f₂.fromNormalization b)
    (by simp)
  suffices h_lift : pullback.lift g f₁.fromNormalization h_from = u by
    simpa [normalizationMapSq, u] using
      congrArg (· ≫ pullback.fst f₂.fromNormalization b) h_lift
  refine normalization.hom_ext f₁ _ _ (pullback.snd f₂.fromNormalization b) ?_
    (pullback.lift_snd _ _ _) (f₁.normalizationDesc_comp _ _ _)
  apply pullback.hom_ext
  · simp [u, h_to]
  · simp [u]

/-- Extensionality for morphisms between relative normalizations over a base morphism `b : Y₁ ⟶ Y₂`:
two morphisms `g₁, g₂ : f₁.normalization ⟶ f₂.normalization` agree whenever they agree after
precomposition with `f₁.toNormalization` and compose with `f₂.fromNormalization` to
`f₁.fromNormalization ≫ b`. -/
theorem normalizationMapSq_ext {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    {g₁ g₂ : f₁.normalization ⟶ f₂.normalization} (b : Y₁ ⟶ Y₂)
    (h_to : f₁.toNormalization ≫ g₁ = f₁.toNormalization ≫ g₂)
    (hg₁ : g₁ ≫ f₂.fromNormalization = f₁.fromNormalization ≫ b)
    (hg₂ : g₂ ≫ f₂.fromNormalization = f₁.fromNormalization ≫ b) :
    g₁ = g₂ := by
  have h_lift : pullback.lift g₁ f₁.fromNormalization hg₁ =
      pullback.lift g₂ f₁.fromNormalization hg₂ := by
    refine normalization.hom_ext f₁ _ _ (pullback.snd f₂.fromNormalization b) ?_
      (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    apply pullback.hom_ext
    · simpa using h_to
    · simp
  simpa using congrArg (· ≫ pullback.fst f₂.fromNormalization b) h_lift

/-- Identity functoriality of `normalizationMapSq`. -/
@[simp]
theorem normalizationMapSq_id (f₁ : X₁ ⟶ Y₁) [QuasiCompact f₁] [QuasiSeparated f₁] :
    normalizationMapSq f₁ f₁ (𝟙 X₁) (𝟙 Y₁) (by simp) = 𝟙 f₁.normalization :=
  (eq_normalizationMapSq (by simp) (by simp) (by simp)).symm

/-- Horizontal composition functoriality of `normalizationMapSq`. -/
@[reassoc (attr := simp)]
theorem normalizationMapSq_comp (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    [QuasiCompact f₃] [QuasiSeparated f₃]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (H : f₁ ≫ b = a ≫ f₂)
    (a' : X₂ ⟶ X₃) (b' : Y₂ ⟶ Y₃) (H' : f₂ ≫ b' = a' ≫ f₃) :
    normalizationMapSq f₁ f₂ a b H ≫ normalizationMapSq f₂ f₃ a' b' H' =
      normalizationMapSq f₁ f₃ (a ≫ a') (b ≫ b') (by rw [reassoc_of% H, H', Category.assoc]) :=
  eq_normalizationMapSq _ (by simp) (by simp)

/-- Over a common target ($b = \mathrm{id}$), `normalizationMapSq` agrees with `TauCeti`'s
`normalizationMap`. -/
theorem normalizationMapSq_id_right {Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (ha : a ≫ f₂ = f₁) :
    normalizationMapSq f₁ f₂ a (𝟙 Y) (by rw [Category.comp_id, ha]) =
      f₁.normalizationMap f₂ a ha :=
  (eq_normalizationMapSq _ (by simp) (by simp)).symm

/-- Smooth base-change Cartesianness for `normalizationMapSq`: if `f₁ ≫ b = a ≫ f₂` is a pullback
square (`IsPullback a f₁ f₂ b`) and `b : Y₁ ⟶ Y₂` is smooth, then the induced square on relative
normalizations is a pullback square. -/
@[stacks 03GV]
theorem isPullback_normalizationMapSq_of_smooth {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} [Smooth b] (hpb : IsPullback a f₁ f₂ b) :
    IsPullback (normalizationMapSq f₁ f₂ a b hpb.w.symm)
      f₁.fromNormalization f₂.fromNormalization b := by
  let e : X₁ ≅ pullback f₂ b := hpb.isoPullback
  have he_snd : e.hom ≫ pullback.snd f₂ b = f₁ := hpb.isoPullback_hom_snd
  have he_fst : e.hom ≫ pullback.fst f₂ b = a := hpb.isoPullback_hom_fst
  let eN : f₁.normalization ≅ (pullback.snd f₂ b).normalization :=
    { hom := f₁.normalizationMap (pullback.snd f₂ b) e.hom he_snd
      inv := (pullback.snd f₂ b).normalizationMap f₁ e.inv
        (by rw [Iso.inv_comp_eq, he_snd])
      hom_inv_id := by simp
      inv_hom_id := by simp }
  let eP : (pullback.snd f₂ b).normalization ≅ pullback f₂.fromNormalization b :=
    asIso (f₂.normalizationPullback b)
  have hcomp_snd : (eN ≪≫ eP).hom ≫ pullback.snd f₂.fromNormalization b =
      f₁.fromNormalization := by
    simp [eN, eP]
  have hcomp_fst : (eN ≪≫ eP).hom ≫ pullback.fst f₂.fromNormalization b =
      normalizationMapSq f₁ f₂ a b hpb.w.symm := by
    refine eq_normalizationMapSq hpb.w.symm ?_ ?_
    · rw [Iso.trans_hom, Category.assoc]
      dsimp only [eN, eP, asIso_hom]
      rw [toNormalization_normalizationMap_assoc, toNormalization_normalizationPullback_fst,
        reassoc_of% he_fst]
    · rw [Category.assoc, pullback.condition, reassoc_of% hcomp_snd]
  exact (IsPullback.of_hasPullback f₂.fromNormalization b).of_iso
    (eN ≪≫ eP).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
      exact hcomp_fst)
    (by
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
      exact hcomp_snd)
    (by simp) (by simp)

/-- When `a : X₁ ⟶ X₂` and `b : Y₁ ⟶ Y₂` are isomorphisms in a commutative square `f₁ ≫ b = a ≫ f₂`,
the induced morphism `normalizationMapSq f₁ f₂ a b H` is an isomorphism. -/
instance isIso_normalizationMapSq (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) [IsIso a] [IsIso b] (H : f₁ ≫ b = a ≫ f₂) :
    IsIso (normalizationMapSq f₁ f₂ a b H) := by
  have H_inv : f₂ ≫ inv b = inv a ≫ f₁ := by
    rw [← cancel_epi a, IsIso.hom_inv_id_assoc, ← Category.assoc, ← H, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  refine ⟨⟨normalizationMapSq f₂ f₁ (inv a) (inv b) H_inv, ?_, ?_⟩⟩
  · simp
  · simp

/-- An isomorphism `Arrow.mk f₁ ≅ Arrow.mk f₂` of quasi-compact quasi-separated scheme morphisms
induces a canonical isomorphism `f₁.normalization ≅ f₂.normalization` of relative normalizations. -/
noncomputable def normalizationCongrIso {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (e : Arrow.mk f₁ ≅ Arrow.mk f₂) :
    f₁.normalization ≅ f₂.normalization where
  hom := normalizationMapSq f₁ f₂ e.hom.left e.hom.right (Arrow.w e.hom).symm
  inv := normalizationMapSq f₂ f₁ e.inv.left e.inv.right (Arrow.w e.inv).symm
  hom_inv_id := by
    have hl : e.hom.left ≫ e.inv.left = 𝟙 X₁ := congrArg Arrow.Hom.left e.hom_inv_id
    have hr : e.hom.right ≫ e.inv.right = 𝟙 Y₁ := congrArg Arrow.Hom.right e.hom_inv_id
    simp [hl, hr]
  inv_hom_id := by
    have hl : e.inv.left ≫ e.hom.left = 𝟙 X₂ := congrArg Arrow.Hom.left e.inv_hom_id
    have hr : e.inv.right ≫ e.hom.right = 𝟙 Y₂ := congrArg Arrow.Hom.right e.inv_hom_id
    simp [hl, hr]

/-- Definitional unfolding of the forward and inverse morphisms of `normalizationCongrIso`. -/
theorem normalizationCongrIso_def {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (e : Arrow.mk f₁ ≅ Arrow.mk f₂) :
    (normalizationCongrIso e).hom =
      normalizationMapSq f₁ f₂ e.hom.left e.hom.right (Arrow.w e.hom).symm ∧
    (normalizationCongrIso e).inv =
      normalizationMapSq f₂ f₁ e.inv.left e.inv.right (Arrow.w e.inv).symm :=
  ⟨rfl, rfl⟩

/-- Forward morphism of `normalizationCongrIso e`. -/
@[simp]
theorem normalizationCongrIso_hom {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (e : Arrow.mk f₁ ≅ Arrow.mk f₂) :
    (normalizationCongrIso e).hom =
      normalizationMapSq f₁ f₂ e.hom.left e.hom.right (Arrow.w e.hom).symm :=
  rfl

/-- Inverse morphism of `normalizationCongrIso e`. -/
@[simp]
theorem normalizationCongrIso_inv {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]
    (e : Arrow.mk f₁ ≅ Arrow.mk f₂) :
    (normalizationCongrIso e).inv =
      normalizationMapSq f₂ f₁ e.inv.left e.inv.right (Arrow.w e.inv).symm :=
  rfl

end SquareFunctoriality

section TowerAndIdempotence

variable {X Y Z : Scheme.{u}}

/-- Idempotence of relative normalization: for a quasi-compact quasi-separated morphism `f : X ⟶ Y`,
the structural projection `f.toNormalization.fromNormalization :
f.toNormalization.normalization ⟶ f.normalization` of the iterated relative normalization along
`f.toNormalization` is an isomorphism. -/
instance isIso_fromNormalization_toNormalization (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    IsIso f.toNormalization.fromNormalization := by
  let s : f.normalization ⟶ f.toNormalization.normalization :=
    f.normalizationDesc f.toNormalization.toNormalization
      (f.toNormalization.fromNormalization ≫ f.fromNormalization)
      (by rw [← Category.assoc, toNormalization_fromNormalization,
        toNormalization_fromNormalization])
  have hs_from : s ≫ f.toNormalization.fromNormalization = 𝟙 f.normalization := by
    refine TauCeti.ext_of_isSchemeTheoreticallyDominant f.toNormalization f.fromNormalization ?_ ?_
    · rw [Category.assoc, Category.id_comp, f.normalizationDesc_comp]
    · rw [Category.comp_id, ← Category.assoc, f.toNormalization_normalizationDesc,
        toNormalization_fromNormalization]
  refine ⟨⟨s, ?_, hs_from⟩⟩
  refine normalization.hom_ext f.toNormalization _ _ f.toNormalization.fromNormalization ?_ ?_
    (Category.id_comp _)
  · rw [Category.comp_id, ← Category.assoc, toNormalization_fromNormalization,
      f.toNormalization_normalizationDesc]
  · rw [Category.assoc, hs_from, Category.comp_id]

/-- Canonical idempotence isomorphism `f.toNormalization.normalization ≅ f.normalization` for a
quasi-compact quasi-separated morphism `f : X ⟶ Y`. -/
noncomputable def toNormalizationNormalizationIso (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalization.normalization ≅ f.normalization :=
  asIso f.toNormalization.fromNormalization

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.toNormalizationNormalizationIso`. -/
theorem toNormalizationNormalizationIso_def (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalizationNormalizationIso = asIso f.toNormalization.fromNormalization :=
  rfl

/-- The forward morphism of `f.toNormalizationNormalizationIso` is
`f.toNormalization.fromNormalization`. -/
@[simp]
theorem toNormalizationNormalizationIso_hom (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalizationNormalizationIso.hom = f.toNormalization.fromNormalization :=
  rfl

/-- Compatibility of `f.toNormalizationNormalizationIso.inv` with `f.toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_toNormalizationNormalizationIso_inv (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalization ≫ f.toNormalizationNormalizationIso.inv =
      f.toNormalization.toNormalization := by
  rw [Iso.comp_inv_eq, toNormalizationNormalizationIso_hom, toNormalization_fromNormalization]

/-- Composing `f.toNormalizationNormalizationIso.inv` with `f.toNormalization.fromNormalization`
is the identity on `f.normalization`. -/
@[reassoc (attr := simp)]
theorem toNormalizationNormalizationIso_inv_fromNormalization (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalizationNormalizationIso.inv ≫ f.toNormalization.fromNormalization =
      𝟙 f.normalization :=
  f.toNormalizationNormalizationIso.inv_hom_id

/-- In an integral tower `X ⟶ Y ⟶ Z` with `f : X ⟶ Y` quasi-compact quasi-separated and `g : Y ⟶ Z`
integral, the canonical comparison morphism `(f ≫ g).normalization ⟶ f.normalization` induced by
`f.toNormalization` and `f.fromNormalization ≫ g` is an isomorphism. -/
instance isIso_normalizationDesc_comp_of_isIntegralHom (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    IsIso ((f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g)
      (by rw [← Category.assoc, f.toNormalization_fromNormalization])) := by
  rw [isIso_normalizationDesc_iff]
  intro W hW
  have hU : IsAffineOpen (g ⁻¹ᵁ W) := hW.preimage g
  let algY : Algebra Γ(Y, g ⁻¹ᵁ W) Γ(X, f ⁻¹ᵁ g ⁻¹ᵁ W) := (f.app (g ⁻¹ᵁ W)).hom.toAlgebra
  have hle : f ⁻¹ᵁ g ⁻¹ᵁ W ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ g ⁻¹ᵁ W := by
    rw [← f.toNormalization.comp_preimage, f.toNormalization_fromNormalization]
  have hval := f.normalizationObjIso_hom_val hU
  have he : Function.Bijective (f.normalizationObjIso hU).hom.hom :=
    ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).hom
  have happ : ((f ≫ g).app W).hom = (f.app (g ⁻¹ᵁ W)).hom.comp (g.app W).hom := by
    rw [Scheme.Hom.comp_app]
    rfl
  change Function.Injective (f.toNormalization.appLE _ _ hle) ∧
    ∀ s : Γ(X, f ⁻¹ᵁ g ⁻¹ᵁ W), ((f ≫ g).app W).hom.IsIntegralElem s →
      s ∈ (f.toNormalization.appLE _ _ hle).hom.range
  rw [← hval]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · change Function.Injective
      (Subtype.val ∘ (f.normalizationObjIso hU).hom.hom)
    exact Subtype.val_injective.comp he.injective
  · have hsY : _root_.IsIntegral Γ(Y, g ⁻¹ᵁ W) s := by
      rw [happ] at hs
      exact RingHom.isIntegralElem.of_comp (g.app W).hom (f.app (g ⁻¹ᵁ W)).hom hs
    obtain ⟨t, ht⟩ := he.surjective ⟨s, hsY⟩
    exact ⟨t, congrArg Subtype.val ht⟩

/-- Integral-tower invariance of relative normalization: for a quasi-compact quasi-separated
morphism `f : X ⟶ Y` and an integral morphism `g : Y ⟶ Z`, the relative normalization of `Z` in `X`
along `f ≫ g` is canonically isomorphic to `f.normalization`. -/
noncomputable def normalizationCompIsoOfIsIntegralHom (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    (f ≫ g).normalization ≅ f.normalization :=
  asIso ((f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g)
    (by rw [← Category.assoc, f.toNormalization_fromNormalization]))

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.normalizationCompIsoOfIsIntegralHom`. -/
theorem normalizationCompIsoOfIsIntegralHom_def (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    normalizationCompIsoOfIsIntegralHom f g =
      asIso ((f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g)
        (by rw [← Category.assoc, f.toNormalization_fromNormalization])) :=
  rfl

/-- Compatibility of `(normalizationCompIsoOfIsIntegralHom f g).hom` with `toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIsoOfIsIntegralHom_hom (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    (f ≫ g).toNormalization ≫ (normalizationCompIsoOfIsIntegralHom f g).hom =
      f.toNormalization := by
  simp [normalizationCompIsoOfIsIntegralHom]

/-- Compatibility of `(normalizationCompIsoOfIsIntegralHom f g).inv` with `toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIsoOfIsIntegralHom_inv (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    f.toNormalization ≫ (normalizationCompIsoOfIsIntegralHom f g).inv =
      (f ≫ g).toNormalization := by
  rw [Iso.comp_inv_eq, toNormalization_normalizationCompIsoOfIsIntegralHom_hom]

/-- Compatibility of `(normalizationCompIsoOfIsIntegralHom f g).hom` with `fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationCompIsoOfIsIntegralHom_hom_fromNormalization_comp (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    (normalizationCompIsoOfIsIntegralHom f g).hom ≫ f.fromNormalization ≫ g =
      (f ≫ g).fromNormalization := by
  simp [normalizationCompIsoOfIsIntegralHom]

/-- Compatibility of `(normalizationCompIsoOfIsIntegralHom f g).inv` with `fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationCompIsoOfIsIntegralHom_inv_fromNormalization (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Z) [IsIntegralHom g] :
    (normalizationCompIsoOfIsIntegralHom f g).inv ≫ (f ≫ g).fromNormalization =
      f.fromNormalization ≫ g := by
  rw [Iso.inv_comp_eq, normalizationCompIsoOfIsIntegralHom_hom_fromNormalization_comp]

end TowerAndIdempotence

section AffineAndDominant

variable {X Y : Scheme.{u}}

/-- The spectrum morphism induced by `φ.integralClosureAlgebraMap` is an integral morphism of
schemes. -/
instance isIntegralHom_specMap_integralClosureAlgebraMap {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap)) :=
  IsIntegralHom.SpecMap_iff.mpr φ.isIntegral_integralClosureAlgebraMap

/-- Over an affine target `Spec (.of R)`, the canonical comparison morphism from `f.normalization`
to `Spec` of the integral closure subring of `Γ(X, ⊤)` over `R` is an isomorphism. -/
instance isIso_normalizationDesc_toSpec {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    IsIso (f.normalizationDesc
      (X.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureValRingHom)))
      (Spec.map (CommRingCat.ofHom
        ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureAlgebraMap)))
      (by
        rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          RingHom.integralClosureValRingHom_comp_integralClosureAlgebraMap,
          CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
          Spec.map_comp, ← Category.assoc,
          ← Scheme.toSpecΓ_naturality f, Category.assoc,
          toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])) := by
  let φ : R →+* Γ(X, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let q : X ⟶ Spec (.of φ.integralClosureRing) :=
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom)
  have hfac : f = q ≫ Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) := by
    dsimp only [q, φ]
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      RingHom.integralClosureValRingHom_comp_integralClosureAlgebraMap,
      CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
          Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality f, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let d := f.normalizationDesc q
    (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap)) hfac
  change IsIso d
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have hd : IsIso (d.app ⊤) := by
    rw [show (⊤ : (Spec (.of φ.integralClosureRing)).Opens) =
      Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) ⁻¹ᵁ ⊤ from rfl]
    rw [f.isIso_normalizationDesc_app_iff q
      (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap))
      hfac (isAffineOpen_top (Spec (.of R)))]
    have hle : f ⁻¹ᵁ ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    have happLE : q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle =
        (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom ≫
          CommRingCat.ofHom φ.integralClosureValRingHom := by
      have h1 : q.appLE ⊤ (q ⁻¹ᵁ ⊤) le_rfl = q.appTop := Scheme.Hom.appLE_eq_app q
      have h2 : q.appTop = (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom ≫
          CommRingCat.ofHom φ.integralClosureValRingHom := by
        dsimp only [q]
        rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
        exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.integralClosureValRingHom)
      exact h1.trans h2
    change Function.Injective (q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle) ∧
      ∀ s : Γ(X, ⊤), (f.app ⊤).hom.IsIntegralElem s →
        s ∈ (q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle).hom.range
    rw [happLE]
    have he : Function.Bijective (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom
    refine ⟨?_, fun s hs ↦ ?_⟩
    · change Function.Injective
        (φ.integralClosureValRingHom ∘ (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom.hom)
      exact φ.integralClosureValRingHom_injective.comp he.injective
    · have hsφ : φ.IsIntegralElem s := by
        have hcomp : φ.comp (Scheme.ΓSpecIso (.of R)).hom.hom = (f.app ⊤).hom := by
          ext g
          have hg : (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom g) = g :=
            (Scheme.ΓSpecIso (.of R)).hom_inv_id_apply g
          dsimp only [φ, RingHom.comp_apply]
          change f.appTop ((Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom g)) =
            f.app ⊤ g
          rw [hg]
          rfl
        obtain ⟨p, hp, hpe⟩ := hs
        refine ⟨p.map (Scheme.ΓSpecIso (.of R)).hom.hom, hp.map _, ?_⟩
        rw [Polynomial.eval₂_map, hcomp]
        exact hpe
      obtain ⟨c, hc⟩ := he.surjective ⟨s, hsφ⟩
      exact ⟨c, congrArg Subtype.val hc⟩
  have hd_spec : IsIso (Spec.map d.appTop) := by
    change IsIso (Scheme.Spec.map (d.app ⊤).op)
    infer_instance
  have hnat := Scheme.isoSpec_hom_naturality d
  have : IsIso (d ≫ (Spec (.of φ.integralClosureRing)).isoSpec.hom) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right d (Spec (.of φ.integralClosureRing)).isoSpec.hom

/-- Over an affine target `Spec (.of R)`, the relative normalization of `f : X ⟶ Spec (.of R)` is
canonically isomorphic to `Spec` of the integral closure subring of `Γ(X, ⊤)` over `R`. -/
noncomputable def normalizationToSpecIso {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    f.normalization ≅
      Spec (.of ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureRing)) :=
  asIso (f.normalizationDesc
    (X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureValRingHom)))
    (Spec.map (CommRingCat.ofHom
      ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureAlgebraMap)))
    (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        RingHom.integralClosureValRingHom_comp_integralClosureAlgebraMap,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
          Spec.map_comp, ← Category.assoc,
        ← Scheme.toSpecΓ_naturality f, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]))

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.normalizationToSpecIso`. -/
theorem normalizationToSpecIso_def {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    f.normalizationToSpecIso =
      asIso (f.normalizationDesc
        (X.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom
            ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureValRingHom)))
        (Spec.map (CommRingCat.ofHom
          ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureAlgebraMap)))
        (by
          rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            RingHom.integralClosureValRingHom_comp_integralClosureAlgebraMap,
            CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
          Spec.map_comp, ← Category.assoc,
            ← Scheme.toSpecΓ_naturality f, Category.assoc,
            toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])) :=
  rfl

/-- Compatibility of `f.normalizationToSpecIso.hom` with `f.toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationToSpecIso_hom {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    f.toNormalization ≫ (f.normalizationToSpecIso).hom =
      X.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureValRingHom)) := by
  simp [normalizationToSpecIso]

/-- Compatibility of `normalizationToSpecIso.inv` with `toNormalization`. -/
@[reassoc]
theorem toSpecΓ_specMap_normalizationToSpecIso_inv {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureValRingHom)) ≫
      (f.normalizationToSpecIso).inv = f.toNormalization := by
  rw [← Category.assoc, Iso.comp_inv_eq, toNormalization_normalizationToSpecIso_hom]

/-- Compatibility of `f.normalizationToSpecIso.hom` with `f.fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationToSpecIso_hom_specMap {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    (f.normalizationToSpecIso).hom ≫
      Spec.map (CommRingCat.ofHom
        ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureAlgebraMap)) =
      f.fromNormalization := by
  simp [normalizationToSpecIso]

/-- Compatibility of `f.normalizationToSpecIso.inv` with `f.fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationToSpecIso_inv_fromNormalization {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f] :
    (f.normalizationToSpecIso).inv ≫ f.fromNormalization =
      Spec.map (CommRingCat.ofHom
        ((f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).integralClosureAlgebraMap)) := by
  rw [Iso.inv_comp_eq, normalizationToSpecIso_hom_specMap]

/-- For a ring homomorphism `φ : A →+* B`, the canonical comparison morphism from the relative
normalization of `Spec.map (CommRingCat.ofHom φ)` to `Spec (.of φ.integralClosureRing)` is an
isomorphism. -/
instance isIso_normalizationDesc_specMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    IsIso ((Spec.map (CommRingCat.ofHom φ)).normalizationDesc
      (Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom))
      (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap))
      (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        φ.integralClosureValRingHom_comp_integralClosureAlgebraMap])) := by
  set f := Spec.map (CommRingCat.ofHom φ)
  let q := Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom)
  have hfac : f = q ≫ Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) := by
    dsimp only [f, q]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      φ.integralClosureValRingHom_comp_integralClosureAlgebraMap]
  let d := f.normalizationDesc q
    (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap)) hfac
  change IsIso d
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have hd : IsIso (d.app ⊤) := by
    rw [show (⊤ : (Spec (.of φ.integralClosureRing)).Opens) =
      Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) ⁻¹ᵁ ⊤ from rfl]
    rw [f.isIso_normalizationDesc_app_iff q
      (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap))
      hfac (isAffineOpen_top (Spec (.of A)))]
    have hle : f ⁻¹ᵁ ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    have happLE : q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle =
        (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom ≫
          CommRingCat.ofHom φ.integralClosureValRingHom ≫
          (Scheme.ΓSpecIso (.of B)).inv := by
      have h1 : q.appLE ⊤ (q ⁻¹ᵁ ⊤) le_rfl = q.appTop := Scheme.Hom.appLE_eq_app q
      have h2 : q.appTop = (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom ≫
          CommRingCat.ofHom φ.integralClosureValRingHom ≫
          (Scheme.ΓSpecIso (.of B)).inv := by
        rw [← Iso.cancel_iso_hom_right _ _ (Scheme.ΓSpecIso (.of B)),
          Scheme.ΓSpecIso_naturality, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      exact h1.trans h2
    change Function.Injective (q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle) ∧
      ∀ s : Γ(Spec (.of B), ⊤), (f.app ⊤).hom.IsIntegralElem s →
        s ∈ (q.appLE ⊤ (f ⁻¹ᵁ ⊤) hle).hom.range
    rw [happLE]
    have heC : Function.Bijective (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom
    have heB : Function.Bijective (Scheme.ΓSpecIso (.of B)).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv
    refine ⟨?_, fun s hs ↦ ?_⟩
    · change Function.Injective
        ((Scheme.ΓSpecIso (.of B)).inv.hom ∘ φ.integralClosureValRingHom ∘
          (Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom.hom)
      exact heB.injective.comp (φ.integralClosureValRingHom_injective.comp heC.injective)
    · let b : B := (Scheme.ΓSpecIso (.of B)).hom s
      have hb : φ.IsIntegralElem b := by
        have hmap : ((Scheme.ΓSpecIso (.of B)).hom.hom).comp (f.app ⊤).hom =
            φ.comp (Scheme.ΓSpecIso (.of A)).hom.hom := by
          have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
          exact congrArg CommRingCat.Hom.hom hnat
        have hsb : (((Scheme.ΓSpecIso (.of B)).hom.hom).comp (f.app ⊤).hom).IsIntegralElem b :=
          hs.map (Scheme.ΓSpecIso (.of B)).hom.hom
        rw [hmap] at hsb
        obtain ⟨p, hp, hpe⟩ := hsb
        refine ⟨p.map (Scheme.ΓSpecIso (.of A)).hom.hom, hp.map _, ?_⟩
        rwa [Polynomial.eval₂_map]
      obtain ⟨c, hc⟩ := heC.surjective ⟨b, hb⟩
      refine ⟨c, ?_⟩
      change (Scheme.ΓSpecIso (.of B)).inv (φ.integralClosureValRingHom
        ((Scheme.ΓSpecIso (.of φ.integralClosureRing)).hom c)) = s
      rw [hc, RingHom.integralClosureValRingHom_apply]
      exact (Scheme.ΓSpecIso (.of B)).hom_inv_id_apply s
  have hd_spec : IsIso (Spec.map d.appTop) := by
    change IsIso (Scheme.Spec.map (d.app ⊤).op)
    infer_instance
  have hnat := Scheme.isoSpec_hom_naturality d
  have : IsIso (d ≫ (Spec (.of φ.integralClosureRing)).isoSpec.hom) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right d (Spec (.of φ.integralClosureRing)).isoSpec.hom

/-- For any ring homomorphism `φ : A →+* B`, the relative normalization of
`Spec.map (CommRingCat.ofHom φ) : Spec (.of B) ⟶ Spec (.of A)` is canonically isomorphic to
`Spec (.of φ.integralClosureRing)`. -/
noncomputable def normalizationSpecIso {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (Spec.map (CommRingCat.ofHom φ)).normalization ≅ Spec (.of φ.integralClosureRing) :=
  asIso ((Spec.map (CommRingCat.ofHom φ)).normalizationDesc
    (Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom))
    (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap))
    (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      φ.integralClosureValRingHom_comp_integralClosureAlgebraMap]))

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.normalizationSpecIso`. -/
theorem normalizationSpecIso_def {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    normalizationSpecIso φ =
      asIso ((Spec.map (CommRingCat.ofHom φ)).normalizationDesc
        (Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom))
        (Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap))
        (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          φ.integralClosureValRingHom_comp_integralClosureAlgebraMap])) :=
  rfl

/-- Compatibility of `(normalizationSpecIso φ).hom` with `toNormalization`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationSpecIso_hom {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (Spec.map (CommRingCat.ofHom φ)).toNormalization ≫ (normalizationSpecIso φ).hom =
      Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom) := by
  simp [normalizationSpecIso]

/-- Compatibility of `(normalizationSpecIso φ).inv` with `toNormalization`. -/
@[reassoc (attr := simp)]
theorem specMap_normalizationSpecIso_inv {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    Spec.map (CommRingCat.ofHom φ.integralClosureValRingHom) ≫ (normalizationSpecIso φ).inv =
      (Spec.map (CommRingCat.ofHom φ)).toNormalization := by
  rw [Iso.comp_inv_eq, toNormalization_normalizationSpecIso_hom]

/-- Compatibility of `(normalizationSpecIso φ).hom` with `fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationSpecIso_hom_specMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (normalizationSpecIso φ).hom ≫
      Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) =
      (Spec.map (CommRingCat.ofHom φ)).fromNormalization := by
  simp [normalizationSpecIso]

/-- Compatibility of `(normalizationSpecIso φ).inv` with `fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationSpecIso_inv_fromNormalization {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (normalizationSpecIso φ).inv ≫ (Spec.map (CommRingCat.ofHom φ)).fromNormalization =
      Spec.map (CommRingCat.ofHom φ.integralClosureAlgebraMap) := by
  rw [Iso.inv_comp_eq, normalizationSpecIso_hom_specMap]

/-- If `f : X ⟶ Y` is a dominant quasi-compact quasi-separated morphism of schemes, then the
structural projection `f.fromNormalization : f.normalization ⟶ Y` is dominant. -/
instance isDominant_fromNormalization (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsDominant f] :
    IsDominant f.fromNormalization := by
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [f.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp f.toNormalization f.fromNormalization

/-- If `f : X ⟶ Y` is a dominant quasi-compact quasi-separated morphism of schemes, then the
structural projection `f.fromNormalization : f.normalization ⟶ Y` is surjective (being both
universally closed and dominant). -/
instance surjective_fromNormalization (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsDominant f] :
    Surjective f.fromNormalization :=
  inferInstance

private instance isDominant_spec_algebraMap_int_rat :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) := by
  have hsd : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (FaithfulSMul.algebraMap_injective ℤ ℚ)
  infer_instance

/-- Domain-authentic positive witness: for the generic-point morphism
`Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) : Spec (.of ℚ) ⟶ Spec (.of ℤ)`, the relative
normalization projection `fromNormalization` is surjective onto `Spec (.of ℤ)`. -/
theorem surjective_fromNormalization_spec_rat_int :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).fromNormalization :=
  inferInstance

/-- Because `ℤ` is integrally closed in its fraction field `ℚ`, the relative normalization
projection `(Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).fromNormalization` onto `Spec (.of ℤ)`
is an isomorphism. -/
theorem isIso_fromNormalization_spec_rat_int :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).fromNormalization := by
  have htop : (algebraMap ℤ ℚ).integralClosureRing = ⊥ := by
    ext x
    simp only [RingHom.mem_integralClosureRing_iff, Subring.mem_bot]
    exact ⟨fun hx ↦ IsIntegrallyClosed.isIntegral_iff.mp hx,
      fun ⟨n, hn⟩ ↦ hn ▸ (algebraMap ℤ ℚ).isIntegralElem_map⟩
  have hbij : Function.Bijective (algebraMap ℤ ℚ).integralClosureAlgebraMap := by
    refine ⟨fun a b hab ↦ (FaithfulSMul.algebraMap_injective ℤ ℚ)
      (congrArg Subtype.val hab), fun ⟨x, hx⟩ ↦ ?_⟩
    rw [htop, Subring.mem_bot] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl⟩
  have hiso_map : IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap ℤ ℚ).integralClosureAlgebraMap)) := by
    have : IsIso (CommRingCat.ofHom (algebraMap ℤ ℚ).integralClosureAlgebraMap) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    change IsIso (Scheme.Spec.map (CommRingCat.ofHom
      (algebraMap ℤ ℚ).integralClosureAlgebraMap).op)
    infer_instance
  rw [← normalizationSpecIso_hom_specMap (algebraMap ℤ ℚ)]
  infer_instance

/-- Non-vacuity witness: there exist schemes `X` and `Y` with nontrivial `Y` and a quasi-compact
quasi-separated morphism `f : X ⟶ Y` whose normalization projection `f.fromNormalization` is
surjective. -/
theorem exists_nontrivial_surjective_fromNormalization :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y) (_ : QuasiCompact f) (_ : QuasiSeparated f),
      Nontrivial ↥Y ∧ Surjective f.fromNormalization :=
  ⟨Spec (.of ℚ), Spec (.of ℤ), Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)),
    inferInstance, inferInstance, AlgebraicGeometry.nontrivial_spec_int,
    surjective_fromNormalization_spec_rat_int⟩

/-- Domain-authentic negative witness: for the non-dominant closed immersion
`δ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) : Spec (.of ℚ) ⟶ Spec (.of ℚ[X])`
at `t = 0`, the relative normalization projection `δ.fromNormalization` is not surjective. -/
theorem not_surjective_fromNormalization_spec_evalZero_rat :
    ¬ Surjective
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))).fromNormalization := by
  set φ : ℚ[X] →+* ℚ := Polynomial.evalRingHom 0
  set δ := Spec.map (CommRingCat.ofHom φ)
  have hφ_surj : Function.Surjective φ := fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩
  have : IsIntegralHom δ := IsIntegralHom.SpecMap_iff.mpr (φ.isIntegral_of_surjective hφ_surj)
  intro hsurj
  have : Surjective δ := by
    rw [← δ.toNormalization_fromNormalization]
    infer_instance
  obtain ⟨q, hq⟩ := δ.surjective (⊥ : PrimeSpectrum ℚ[X])
  let q' : PrimeSpectrum ℚ := q
  have hq_map : PrimeSpectrum.comap φ q' = (⊥ : PrimeSpectrum ℚ[X]) :=
    hq
  have hX : Polynomial.X ∈ (PrimeSpectrum.comap φ q').asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    have h0 : φ Polynomial.X = 0 := Polynomial.eval_X
    rw [h0]
    exact q'.asIdeal.zero_mem
  rw [hq_map] at hX
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

/-- Non-tautology witness: there exist schemes `X` and `Y` with nontrivial `Y` and a quasi-compact
quasi-separated morphism `f : X ⟶ Y` whose normalization projection `f.fromNormalization` is not
surjective. -/
theorem exists_nontrivial_not_surjective_fromNormalization :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y) (_ : QuasiCompact f) (_ : QuasiSeparated f),
      Nontrivial ↥Y ∧ ¬ Surjective f.fromNormalization :=
  ⟨Spec (.of ℚ), Spec (.of ℚ[X]),
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))),
    inferInstance, inferInstance, Scheme.nontrivial_spec_polynomial ℚ,
    not_surjective_fromNormalization_spec_evalZero_rat⟩

end AffineAndDominant

end AlgebraicGeometry.Scheme.Hom

