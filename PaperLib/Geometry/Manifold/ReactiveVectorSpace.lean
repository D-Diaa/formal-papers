module

public import PaperLib.Geometry.Manifold.SmoothManifoldCat
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# The Symmetric Monoidal Groupoid of Reactive Vector Spaces

This module constructs `Geometry.ReactiveVectorSpace.{u}`, the symmetric monoidal groupoid of
finite-dimensional real normed spaces `Q` equipped with a smooth (`C^∞`) field of continuous
linear maps `sharp : Q → (StrongDual ℝ Q →L[ℝ] Q)` (compatible with
`TauCeti.CotangentBundle 𝓘(ℝ, Q) Q`) under standard Lean axioms, together with:

- constancy, nondegeneracy, symmetry, and skew-symmetry predicates, the pointwise inverse
  equivalence `flat`, and the induced bilinear pairing `pairing`;
- sharp-equivariant linear homeomorphisms `Hom` forming a `Groupoid`, with equivalence to
  pairing preservation in the nondegenerate case (`sharp_equivariant_iff_pairing`);
- the symmetric monoidal direct-sum structure `(0, ⊕)` and the strong symmetric monoidal
  forgetful functor `forgetToMfd : ReactiveVectorSpace.{u} ⥤ SmoothManifoldCat.{u}`;
- canonical Euclidean (`ofInnerProduct`) and canonical symplectic (`canonicalSymplectic`)
  reactive vector spaces, together with concrete witnesses on `ℝ`.

## Main declarations

* `Geometry.ReactiveVectorSpace`, `Geometry.ReactiveVectorSpace.cotangentSharp`,
  `Geometry.ReactiveVectorSpace.IsConstant`, `Geometry.ReactiveVectorSpace.IsNondegenerate`,
  `Geometry.ReactiveVectorSpace.IsSymmetric`, `Geometry.ReactiveVectorSpace.IsSkewSymmetric`,
  `Geometry.ReactiveVectorSpace.flat`, `Geometry.ReactiveVectorSpace.pairing`.
* `Geometry.ReactiveVectorSpace.Hom`, `Geometry.ReactiveVectorSpace.instGroupoid`,
  `Geometry.ReactiveVectorSpace.sharp_equivariant_iff_pairing`.
* `Geometry.ReactiveVectorSpace.zero`, `Geometry.ReactiveVectorSpace.directSum`,
  `Geometry.ReactiveVectorSpace.directSumMap`, `Geometry.ReactiveVectorSpace.directSumAssoc`,
  `Geometry.ReactiveVectorSpace.zeroDirectSumIso`,
  `Geometry.ReactiveVectorSpace.directSumZeroIso`,
  `Geometry.ReactiveVectorSpace.directSumBraiding`,
  `Geometry.ReactiveVectorSpace.instMonoidalCategory`,
  `Geometry.ReactiveVectorSpace.instBraidedCategory`,
  `Geometry.ReactiveVectorSpace.instSymmetricCategory`.
* `Geometry.ReactiveVectorSpace.forgetToMfd`,
  `Geometry.ReactiveVectorSpace.instForgetToMfdMonoidal`,
  `Geometry.ReactiveVectorSpace.instForgetToMfdBraided`.
* `Geometry.ReactiveVectorSpace.ofInnerProduct`,
  `Geometry.ReactiveVectorSpace.canonicalSymplectic`,
  `Geometry.ReactiveVectorSpace.realEuclidean`, `Geometry.ReactiveVectorSpace.realSymplectic`,
  `Geometry.ReactiveVectorSpace.realNegAut`, `Geometry.ReactiveVectorSpace.realNegAut_ne_id`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped ContDiff Manifold InnerProductSpace

namespace Geometry

universe u

/-- A reactive vector space is a finite-dimensional real normed space `Q` equipped with a smooth
(`C^∞`) field of continuous linear maps `sharp : Q → (Q* →L[ℝ] Q)`. -/
structure ReactiveVectorSpace.{v} : Type (v + 1) where
  /-- The underlying finite-dimensional real normed vector space. -/
  carrier : Type v
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  [instNormedSpace : NormedSpace ℝ carrier]
  [instFiniteDimensional : FiniteDimensional ℝ carrier]
  /-- The smooth sharp map sending each base point `q` to a continuous linear map
  `Q* →L[ℝ] Q`. -/
  sharp : carrier → (StrongDual ℝ carrier →L[ℝ] carrier)
  /-- Smoothness (`C^∞`) of the sharp map. -/
  contDiff_sharp : ContDiff ℝ ∞ sharp

attribute [instance]
  ReactiveVectorSpace.instNormedAddCommGroup
  ReactiveVectorSpace.instNormedSpace
  ReactiveVectorSpace.instFiniteDimensional

namespace ReactiveVectorSpace

/-- Compatibility with `TauCeti.CotangentBundle`: on a normed space `Q`, the cotangent fiber
`TangentSpace 𝓘(ℝ, Q) q →L[ℝ] ℝ` coincides with `StrongDual ℝ Q`, so `Q.sharp` acts directly on
points of `TauCeti.CotangentBundle 𝓘(ℝ, Q) Q`. -/
@[expose] def cotangentSharp (Q : ReactiveVectorSpace.{u})
    (p : TauCeti.CotangentBundle 𝓘(ℝ, Q.carrier) Q.carrier) :
    TangentSpace 𝓘(ℝ, Q.carrier) p.proj :=
  Q.sharp p.proj p.2

@[simp]
theorem cotangentSharp_apply (Q : ReactiveVectorSpace.{u}) (q : Q.carrier)
    (ξ : StrongDual ℝ Q.carrier) :
    Q.cotangentSharp (Bundle.TotalSpace.mk' (Q.carrier →L[ℝ] ℝ) q ξ) = Q.sharp q ξ := rfl

/-- A reactive vector space is constant if `Q.sharp q` does not depend on `q`. -/
@[expose] def IsConstant (Q : ReactiveVectorSpace.{u}) : Prop :=
  ∀ q : Q.carrier, Q.sharp q = Q.sharp 0

theorem isConstant_def (Q : ReactiveVectorSpace.{u}) :
    Q.IsConstant ↔ ∀ q : Q.carrier, Q.sharp q = Q.sharp 0 := Iff.rfl

/-- A reactive vector space is nondegenerate if `Q.sharp q` is bijective at every point `q`. -/
@[expose] def IsNondegenerate (Q : ReactiveVectorSpace.{u}) : Prop :=
  ∀ q : Q.carrier, Function.Bijective (Q.sharp q)

theorem isNondegenerate_def (Q : ReactiveVectorSpace.{u}) :
    Q.IsNondegenerate ↔ ∀ q : Q.carrier, Function.Bijective (Q.sharp q) := Iff.rfl

/-- A reactive vector space is symmetric if `η (Q.sharp q ξ) = ξ (Q.sharp q η)` identically. -/
@[expose] def IsSymmetric (Q : ReactiveVectorSpace.{u}) : Prop :=
  ∀ (q : Q.carrier) (ξ η : StrongDual ℝ Q.carrier), η (Q.sharp q ξ) = ξ (Q.sharp q η)

theorem isSymmetric_def (Q : ReactiveVectorSpace.{u}) :
    Q.IsSymmetric ↔
      ∀ (q : Q.carrier) (ξ η : StrongDual ℝ Q.carrier), η (Q.sharp q ξ) = ξ (Q.sharp q η) :=
  Iff.rfl

/-- A reactive vector space is skew-symmetric if `η (Q.sharp q ξ) = -(ξ (Q.sharp q η))`
identically. -/
@[expose] def IsSkewSymmetric (Q : ReactiveVectorSpace.{u}) : Prop :=
  ∀ (q : Q.carrier) (ξ η : StrongDual ℝ Q.carrier), η (Q.sharp q ξ) = -(ξ (Q.sharp q η))

theorem isSkewSymmetric_def (Q : ReactiveVectorSpace.{u}) :
    Q.IsSkewSymmetric ↔
      ∀ (q : Q.carrier) (ξ η : StrongDual ℝ Q.carrier), η (Q.sharp q ξ) = -(ξ (Q.sharp q η)) :=
  Iff.rfl

/-- A skew-symmetric sharp map annihilates every covector on itself: `ξ (Q.sharp q ξ) = 0`. -/
theorem IsSkewSymmetric.self_apply {Q : ReactiveVectorSpace.{u}} (hQ : Q.IsSkewSymmetric)
    (q : Q.carrier) (ξ : StrongDual ℝ Q.carrier) : ξ (Q.sharp q ξ) = 0 := by
  have h := hQ q ξ ξ
  linarith

/-- For a nondegenerate reactive vector space `Q`, the pointwise inverse continuous linear
equivalence `flat : Q ≃L[ℝ] Q*` of `Q.sharp q`. -/
@[expose] noncomputable def flat (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate)
    (q : Q.carrier) : Q.carrier ≃L[ℝ] StrongDual ℝ Q.carrier :=
  (LinearEquiv.ofBijective (Q.sharp q).toLinearMap (hQ q)).symm.toContinuousLinearEquiv

@[simp]
theorem flat_sharp (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate) (q : Q.carrier)
    (ξ : StrongDual ℝ Q.carrier) : Q.flat hQ q (Q.sharp q ξ) = ξ := by
  exact (LinearEquiv.ofBijective (Q.sharp q).toLinearMap (hQ q)).symm_apply_apply ξ

@[simp]
theorem sharp_flat (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate) (q : Q.carrier)
    (v : Q.carrier) : Q.sharp q (Q.flat hQ q v) = v := by
  exact (LinearEquiv.ofBijective (Q.sharp q).toLinearMap (hQ q)).apply_symm_apply v

@[simp]
theorem flat_symm_apply (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate) (q : Q.carrier)
    (ξ : StrongDual ℝ Q.carrier) : (Q.flat hQ q).symm ξ = Q.sharp q ξ := rfl

/-- The pointwise bilinear pairing `pairing q v v' = (flat q v) v'` induced by a nondegenerate
reactive vector space. -/
@[expose] noncomputable def pairing (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate)
    (q v v' : Q.carrier) : ℝ :=
  (Q.flat hQ q v) v'

theorem pairing_def (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate) :
    Q.pairing hQ = fun q v v' ↦ (Q.flat hQ q v) v' := rfl

theorem pairing_apply (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate)
    (q v v' : Q.carrier) : Q.pairing hQ q v v' = (Q.flat hQ q v) v' := rfl

/-- If `Q` is nondegenerate and symmetric, then its induced pairing is symmetric. -/
theorem pairing_symm_of_isSymmetric (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate)
    (hsym : Q.IsSymmetric) (q v v' : Q.carrier) :
    Q.pairing hQ q v v' = Q.pairing hQ q v' v := by
  have h := hsym q (Q.flat hQ q v') (Q.flat hQ q v)
  simpa only [pairing_apply, sharp_flat] using h

/-- If `Q` is nondegenerate and skew-symmetric, then its induced pairing is skew-symmetric. -/
theorem pairing_skew_of_isSkewSymmetric (Q : ReactiveVectorSpace.{u}) (hQ : Q.IsNondegenerate)
    (hskew : Q.IsSkewSymmetric) (q v v' : Q.carrier) :
    Q.pairing hQ q v v' = -(Q.pairing hQ q v' v) := by
  have h := hskew q (Q.flat hQ q v') (Q.flat hQ q v)
  simpa only [pairing_apply, sharp_flat] using h

/-! #### Morphisms and Groupoid Structure -/

/-- A morphism of reactive vector spaces is a continuous linear equivalence `Q ≃L[ℝ] W` that is
equivariant with respect to the sharp maps. -/
structure Hom (Q W : ReactiveVectorSpace.{u}) : Type u where
  /-- The underlying continuous linear equivalence. -/
  equiv : Q.carrier ≃L[ℝ] W.carrier
  /-- Equivariance of the sharp maps along `equiv`. -/
  sharp_equivariant :
    ∀ (q : Q.carrier) (ξ : StrongDual ℝ W.carrier),
      equiv (Q.sharp q (ξ.comp equiv.toContinuousLinearMap)) = W.sharp (equiv q) ξ

/-- Two morphisms of reactive vector spaces are equal if their underlying equivalences agree
pointwise. -/
@[ext]
theorem Hom.ext {Q W : ReactiveVectorSpace.{u}} {f g : Hom Q W}
    (h : ∀ q : Q.carrier, f.equiv q = g.equiv q) : f = g := by
  rcases f with ⟨e₁, _⟩
  rcases g with ⟨e₂, _⟩
  have he : e₁ = e₂ := ContinuousLinearEquiv.ext (funext h)
  subst he
  rfl

/-- The identity morphism on a reactive vector space. -/
@[expose] def Hom.id (Q : ReactiveVectorSpace.{u}) : Hom Q Q where
  equiv := ContinuousLinearEquiv.refl ℝ Q.carrier
  sharp_equivariant _ _ := rfl

/-- Diagrammatic composition `f ≫ g` of morphisms of reactive vector spaces. -/
@[expose] def Hom.comp {Q W R : ReactiveVectorSpace.{u}} (f : Hom Q W) (g : Hom W R) :
    Hom Q R where
  equiv := f.equiv.trans g.equiv
  sharp_equivariant q ξ := by
    have hcomp :
        ξ.comp (f.equiv.trans g.equiv).toContinuousLinearMap =
          (ξ.comp g.equiv.toContinuousLinearMap).comp f.equiv.toContinuousLinearMap := by
      ext x
      rfl
    change g.equiv (f.equiv (Q.sharp q (ξ.comp (f.equiv.trans g.equiv).toContinuousLinearMap))) =
      R.sharp (g.equiv (f.equiv q)) ξ
    rw [hcomp, f.sharp_equivariant, g.sharp_equivariant]

/-- The inverse of a morphism of reactive vector spaces. -/
@[expose] def Hom.inv {Q W : ReactiveVectorSpace.{u}} (f : Hom Q W) : Hom W Q where
  equiv := f.equiv.symm
  sharp_equivariant w η := by
    apply f.equiv.injective
    have h := f.sharp_equivariant (f.equiv.symm w) (η.comp f.equiv.symm.toContinuousLinearMap)
    have hcomp :
        (η.comp f.equiv.symm.toContinuousLinearMap).comp f.equiv.toContinuousLinearMap = η := by
      ext q
      simp
    rw [hcomp, ContinuousLinearEquiv.apply_symm_apply] at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

@[simp]
theorem Hom.id_equiv (Q : ReactiveVectorSpace.{u}) :
    (Hom.id Q).equiv = ContinuousLinearEquiv.refl ℝ Q.carrier := rfl

@[simp]
theorem Hom.comp_equiv {Q W R : ReactiveVectorSpace.{u}} (f : Hom Q W) (g : Hom W R) :
    (Hom.comp f g).equiv = f.equiv.trans g.equiv := rfl

@[simp]
theorem Hom.inv_equiv {Q W : ReactiveVectorSpace.{u}} (f : Hom Q W) :
    (Hom.inv f).equiv = f.equiv.symm := rfl

/-- The groupoid structure on `ReactiveVectorSpace.{u}`. -/
instance instGroupoid : Groupoid.{u} ReactiveVectorSpace.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext fun _ ↦ rfl
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Hom.ext fun _ ↦ rfl
  inv := Hom.inv
  inv_comp f := Hom.ext fun w ↦ f.equiv.apply_symm_apply w
  comp_inv f := Hom.ext fun q ↦ f.equiv.symm_apply_apply q

/-- Extensionality for morphisms in `ReactiveVectorSpace`. -/
theorem hom_ext {Q W : ReactiveVectorSpace.{u}} {f g : Q ⟶ W}
    (h : ∀ q : Q.carrier, f.equiv q = g.equiv q) : f = g :=
  Hom.ext h

@[simp]
theorem id_equiv (Q : ReactiveVectorSpace.{u}) (q : Q.carrier) :
    (𝟙 Q : Q ⟶ Q).equiv q = q := rfl

@[simp]
theorem comp_equiv {Q W R : ReactiveVectorSpace.{u}} (f : Q ⟶ W) (g : W ⟶ R) (q : Q.carrier) :
    (f ≫ g).equiv q = g.equiv (f.equiv q) := rfl

@[simp]
theorem inv_equiv {Q W : ReactiveVectorSpace.{u}} (f : Q ⟶ W) (w : W.carrier) :
    (CategoryTheory.inv f).equiv w = f.equiv.symm w := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- For nondegenerate reactive vector spaces `Q` and `W`, sharp-equivariance of a continuous
linear equivalence `e : Q ≃L[ℝ] W` is equivalent to preservation of the induced pairing. -/
theorem sharp_equivariant_iff_pairing {Q W : ReactiveVectorSpace.{u}}
    (hQ : Q.IsNondegenerate) (hW : W.IsNondegenerate) (e : Q.carrier ≃L[ℝ] W.carrier) :
    (∀ (q : Q.carrier) (ξ : StrongDual ℝ W.carrier),
      e (Q.sharp q (ξ.comp e.toContinuousLinearMap)) = W.sharp (e q) ξ) ↔
    (∀ (q v v' : Q.carrier), W.pairing hW (e q) (e v) (e v') = Q.pairing hQ q v v') := by
  constructor
  · intro heq q v v'
    let ξ : StrongDual ℝ W.carrier := (Q.flat hQ q v).comp e.symm.toContinuousLinearMap
    have hcomp : ξ.comp e.toContinuousLinearMap = Q.flat hQ q v := by
      ext x
      simp [ξ]
    have hv : e v = W.sharp (e q) ξ := by
      calc
        e v = e (Q.sharp q (Q.flat hQ q v)) := by rw [sharp_flat]
        _ = e (Q.sharp q (ξ.comp e.toContinuousLinearMap)) := by rw [hcomp]
        _ = W.sharp (e q) ξ := heq q ξ
    have hflat : W.flat hW (e q) (e v) = ξ := by
      rw [hv, flat_sharp]
    simp [pairing_apply, hflat, ξ]
  · intro hpair q ξ
    let v : Q.carrier := Q.sharp q (ξ.comp e.toContinuousLinearMap)
    change e v = W.sharp (e q) ξ
    apply (W.flat hW (e q)).injective
    rw [flat_sharp]
    ext w
    have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
    rw [hw]
    have h := hpair q v (e.symm w)
    simpa only [pairing_apply, v, flat_sharp, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using h

/-- Every morphism between nondegenerate reactive vector spaces preserves the induced pairing. -/
theorem Hom.pairing_eq {Q W : ReactiveVectorSpace.{u}} (hQ : Q.IsNondegenerate)
    (hW : W.IsNondegenerate) (f : Q ⟶ W) (q v v' : Q.carrier) :
    W.pairing hW (f.equiv q) (f.equiv v) (f.equiv v') = Q.pairing hQ q v v' :=
  (sharp_equivariant_iff_pairing hQ hW f.equiv).mp f.sharp_equivariant q v v'

/-! #### Symmetric Monoidal Structure `(0, ⊕)` -/

/-- The zero reactive vector space on `PUnit.{u + 1}` with identically zero sharp map. -/
@[expose, reducible] noncomputable def zero : ReactiveVectorSpace.{u} where
  carrier := PUnit.{u + 1}
  sharp := 0
  contDiff_sharp := contDiff_const

@[simp]
theorem zero_carrier : zero.{u}.carrier = PUnit.{u + 1} := rfl

@[simp]
theorem zero_sharp (u : PUnit.{u + 1}) : zero.{u}.sharp u = 0 := rfl

/-- The direct sum `Q ⊕ W` of two reactive vector spaces on `Q.carrier × W.carrier`, with
block-diagonal sharp map `(q, w) ↦ (ξ ↦ (Q.sharp q (ξ ∘ inl), W.sharp w (ξ ∘ inr)))`. -/
@[expose, reducible] noncomputable def directSum (Q W : ReactiveVectorSpace.{u}) :
    ReactiveVectorSpace.{u} where
  carrier := Q.carrier × W.carrier
  sharp := fun p ↦
    (((ContinuousLinearMap.compL ℝ (StrongDual ℝ (Q.carrier × W.carrier))
        Q.carrier (Q.carrier × W.carrier))
        (ContinuousLinearMap.inl ℝ Q.carrier W.carrier)).comp
      ((ContinuousLinearMap.compL ℝ (StrongDual ℝ (Q.carrier × W.carrier))
        (StrongDual ℝ Q.carrier) Q.carrier).flip
        ((ContinuousLinearMap.compL ℝ Q.carrier (Q.carrier × W.carrier) ℝ).flip
          (ContinuousLinearMap.inl ℝ Q.carrier W.carrier)))) (Q.sharp p.1) +
    (((ContinuousLinearMap.compL ℝ (StrongDual ℝ (Q.carrier × W.carrier))
        W.carrier (Q.carrier × W.carrier))
        (ContinuousLinearMap.inr ℝ Q.carrier W.carrier)).comp
      ((ContinuousLinearMap.compL ℝ (StrongDual ℝ (Q.carrier × W.carrier))
        (StrongDual ℝ W.carrier) W.carrier).flip
        ((ContinuousLinearMap.compL ℝ W.carrier (Q.carrier × W.carrier) ℝ).flip
          (ContinuousLinearMap.inr ℝ Q.carrier W.carrier)))) (W.sharp p.2)
  contDiff_sharp :=
    (ContinuousLinearMap.contDiff _ |>.comp (Q.contDiff_sharp.comp contDiff_fst)).add
      (ContinuousLinearMap.contDiff _ |>.comp (W.contDiff_sharp.comp contDiff_snd))

@[simp]
theorem directSum_carrier (Q W : ReactiveVectorSpace.{u}) :
    (Q.directSum W).carrier = (Q.carrier × W.carrier) := rfl

theorem directSum_sharp_apply (Q W : ReactiveVectorSpace.{u}) (q : Q.carrier) (w : W.carrier)
    (ξ : StrongDual ℝ (Q.carrier × W.carrier)) :
    (Q.directSum W).sharp (q, w) ξ =
      (Q.sharp q (ξ.comp (ContinuousLinearMap.inl ℝ Q.carrier W.carrier)),
        W.sharp w (ξ.comp (ContinuousLinearMap.inr ℝ Q.carrier W.carrier))) := by
  refine Prod.ext ?_ ?_ <;> simp [directSum]

/-- Functorial action of the direct sum on morphisms of reactive vector spaces. -/
@[expose] noncomputable def directSumMap {Q₁ W₁ Q₂ W₂ : ReactiveVectorSpace.{u}} (f : Q₁ ⟶ W₁)
    (g : Q₂ ⟶ W₂) : Q₁.directSum Q₂ ⟶ W₁.directSum W₂ where
  equiv := f.equiv.prodCongr g.equiv
  sharp_equivariant p ξ := by
    rcases p with ⟨q₁, q₂⟩
    have h₁ :
        (ξ.comp (f.equiv.prodCongr g.equiv).toContinuousLinearMap).comp
            (ContinuousLinearMap.inl ℝ Q₁.carrier Q₂.carrier) =
          (ξ.comp (ContinuousLinearMap.inl ℝ W₁.carrier W₂.carrier)).comp
            f.equiv.toContinuousLinearMap := by
      ext x
      change ξ (f.equiv x, g.equiv 0) = ξ (f.equiv x, 0)
      rw [map_zero]
    have h₂ :
        (ξ.comp (f.equiv.prodCongr g.equiv).toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ Q₁.carrier Q₂.carrier) =
          (ξ.comp (ContinuousLinearMap.inr ℝ W₁.carrier W₂.carrier)).comp
            g.equiv.toContinuousLinearMap := by
      ext y
      change ξ (f.equiv 0, g.equiv y) = ξ (0, g.equiv y)
      rw [map_zero]
    calc
      (f.equiv.prodCongr g.equiv)
          ((Q₁.directSum Q₂).sharp (q₁, q₂)
            (ξ.comp (f.equiv.prodCongr g.equiv).toContinuousLinearMap))
        = (f.equiv (Q₁.sharp q₁
              ((ξ.comp (f.equiv.prodCongr g.equiv).toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ Q₁.carrier Q₂.carrier))),
            g.equiv (Q₂.sharp q₂
              ((ξ.comp (f.equiv.prodCongr g.equiv).toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ Q₁.carrier Q₂.carrier)))) :=
          congrArg (f.equiv.prodCongr g.equiv) (directSum_sharp_apply Q₁ Q₂ q₁ q₂ _)
      _ = (W₁.sharp (f.equiv q₁) (ξ.comp (ContinuousLinearMap.inl ℝ W₁.carrier W₂.carrier)),
            W₂.sharp (g.equiv q₂) (ξ.comp (ContinuousLinearMap.inr ℝ W₁.carrier W₂.carrier))) := by
          rw [h₁, h₂, f.sharp_equivariant, g.sharp_equivariant]
      _ = (W₁.directSum W₂).sharp ((f.equiv.prodCongr g.equiv) (q₁, q₂)) ξ :=
          (directSum_sharp_apply W₁ W₂ (f.equiv q₁) (g.equiv q₂) ξ).symm

@[simp]
theorem directSumMap_equiv {Q₁ W₁ Q₂ W₂ : ReactiveVectorSpace.{u}} (f : Q₁ ⟶ W₁) (g : Q₂ ⟶ W₂)
    (p : Q₁.carrier × Q₂.carrier) :
    (directSumMap f g).equiv p = (f.equiv p.1, g.equiv p.2) := rfl

/-- Associator isomorphism `(Q ⊕ W) ⊕ R ≅ Q ⊕ (W ⊕ R)` in `ReactiveVectorSpace`. -/
@[expose] noncomputable def directSumAssoc (Q W R : ReactiveVectorSpace.{u}) :
    (Q.directSum W).directSum R ≅ Q.directSum (W.directSum R) where
  hom :=
    let e : ((Q.carrier × W.carrier) × R.carrier) ≃L[ℝ]
        (Q.carrier × (W.carrier × R.carrier)) :=
      { toLinearEquiv := LinearEquiv.prodAssoc ℝ Q.carrier W.carrier R.carrier
        continuous_toFun :=
          (continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        continuous_invFun :=
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd) }
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨⟨q, w⟩, r⟩
        have h₁ :
            ((ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ (Q.carrier × W.carrier) R.carrier)).comp
                (ContinuousLinearMap.inl ℝ Q.carrier W.carrier) =
              ξ.comp (ContinuousLinearMap.inl ℝ Q.carrier (W.carrier × R.carrier)) := by
          ext x
          rfl
        have h₂ :
            ((ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ (Q.carrier × W.carrier) R.carrier)).comp
                (ContinuousLinearMap.inr ℝ Q.carrier W.carrier) =
              (ξ.comp (ContinuousLinearMap.inr ℝ Q.carrier (W.carrier × R.carrier))).comp
                (ContinuousLinearMap.inl ℝ W.carrier R.carrier) := by
          ext y
          rfl
        have h₃ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ (Q.carrier × W.carrier) R.carrier) =
              (ξ.comp (ContinuousLinearMap.inr ℝ Q.carrier (W.carrier × R.carrier))).comp
                (ContinuousLinearMap.inr ℝ W.carrier R.carrier) := by
          ext z
          rfl
        have hs1 := directSum_sharp_apply (Q.directSum W) R (q, w) r
          (ξ.comp e.toContinuousLinearMap)
        have hs2 := directSum_sharp_apply Q W q w
          ((ξ.comp e.toContinuousLinearMap).comp
            (ContinuousLinearMap.inl ℝ (Q.directSum W).carrier R.carrier))
        have ht1 := directSum_sharp_apply Q (W.directSum R) q (w, r) ξ
        have ht2 := directSum_sharp_apply W R w r
          (ξ.comp (ContinuousLinearMap.inr ℝ Q.carrier (W.directSum R).carrier))
        change e (((Q.directSum W).directSum R).sharp ((q, w), r)
            (ξ.comp e.toContinuousLinearMap)) =
          (Q.directSum (W.directSum R)).sharp (q, (w, r)) ξ
        rw [hs1, hs2, ht1, ht2]
        exact Prod.ext (congrArg (Q.sharp q) h₁)
          (Prod.ext (congrArg (W.sharp w) h₂) (congrArg (R.sharp r) h₃)) }
  inv :=
    let e : (Q.carrier × (W.carrier × R.carrier)) ≃L[ℝ]
        ((Q.carrier × W.carrier) × R.carrier) :=
      { toLinearEquiv := (LinearEquiv.prodAssoc ℝ Q.carrier W.carrier R.carrier).symm
        continuous_toFun :=
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)
        continuous_invFun :=
          (continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd) }
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨q, ⟨w, r⟩⟩
        have h₁ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ Q.carrier (W.carrier × R.carrier)) =
              (ξ.comp (ContinuousLinearMap.inl ℝ (Q.carrier × W.carrier) R.carrier)).comp
                (ContinuousLinearMap.inl ℝ Q.carrier W.carrier) := by
          ext x
          rfl
        have h₂ :
            ((ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ Q.carrier (W.carrier × R.carrier))).comp
                (ContinuousLinearMap.inl ℝ W.carrier R.carrier) =
              (ξ.comp (ContinuousLinearMap.inl ℝ (Q.carrier × W.carrier) R.carrier)).comp
                (ContinuousLinearMap.inr ℝ Q.carrier W.carrier) := by
          ext y
          rfl
        have h₃ :
            ((ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ Q.carrier (W.carrier × R.carrier))).comp
                (ContinuousLinearMap.inr ℝ W.carrier R.carrier) =
              ξ.comp (ContinuousLinearMap.inr ℝ (Q.carrier × W.carrier) R.carrier) := by
          ext z
          rfl
        have hs1 := directSum_sharp_apply Q (W.directSum R) q (w, r)
          (ξ.comp e.toContinuousLinearMap)
        have hs2 := directSum_sharp_apply W R w r
          ((ξ.comp e.toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ Q.carrier (W.directSum R).carrier))
        have ht1 := directSum_sharp_apply (Q.directSum W) R (q, w) r ξ
        have ht2 := directSum_sharp_apply Q W q w
          (ξ.comp (ContinuousLinearMap.inl ℝ (Q.directSum W).carrier R.carrier))
        change e ((Q.directSum (W.directSum R)).sharp (q, (w, r))
            (ξ.comp e.toContinuousLinearMap)) =
          ((Q.directSum W).directSum R).sharp ((q, w), r) ξ
        rw [hs1, hs2, ht1, ht2]
        exact Prod.ext
          (Prod.ext (congrArg (Q.sharp q) h₁) (congrArg (W.sharp w) h₂))
          (congrArg (R.sharp r) h₃) }
  hom_inv_id := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  inv_hom_id := hom_ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- Left unitor isomorphism `0 ⊕ Q ≅ Q` in `ReactiveVectorSpace`. -/
@[expose] noncomputable def zeroDirectSumIso (Q : ReactiveVectorSpace.{u}) :
    zero.{u}.directSum Q ≅ Q where
  hom :=
    let e : (PUnit.{u + 1} × Q.carrier) ≃L[ℝ] Q.carrier :=
      { toFun := Prod.snd
        invFun := fun q ↦ (PUnit.unit, q)
        left_inv := fun ⟨u, _⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_snd
        continuous_invFun := continuous_const.prodMk continuous_id }
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨u, q⟩
        have h :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ PUnit.{u + 1} Q.carrier) = ξ := by
          ext x
          rfl
        have hs := congrArg Prod.snd
          (directSum_sharp_apply zero.{u} Q u q (ξ.comp e.toContinuousLinearMap))
        change ((zero.{u}.directSum Q).sharp (u, q) (ξ.comp e.toContinuousLinearMap)).2 =
          Q.sharp q ξ
        rw [hs]
        exact congrArg (Q.sharp q) h }
  inv :=
    let e : Q.carrier ≃L[ℝ] (PUnit.{u + 1} × Q.carrier) :=
      { toFun := fun q ↦ (PUnit.unit, q)
        invFun := Prod.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨u, _⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
    { equiv := e
      sharp_equivariant q ξ := by
        have h :
            ξ.comp e.toContinuousLinearMap =
              ξ.comp (ContinuousLinearMap.inr ℝ PUnit.{u + 1} Q.carrier) := by
          ext x
          rfl
        have ht := directSum_sharp_apply zero.{u} Q PUnit.unit q ξ
        refine Prod.ext ?_ ?_
        · change PUnit.unit = ((zero.{u}.directSum Q).sharp (PUnit.unit, q) ξ).1
          rw [congrArg Prod.fst ht]
        · change Q.sharp q (ξ.comp e.toContinuousLinearMap) =
            ((zero.{u}.directSum Q).sharp (PUnit.unit, q) ξ).2
          rw [congrArg Prod.snd ht]
          exact congrArg (Q.sharp q) h }
  hom_inv_id := hom_ext fun ⟨u, _⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

/-- Right unitor isomorphism `Q ⊕ 0 ≅ Q` in `ReactiveVectorSpace`. -/
@[expose] noncomputable def directSumZeroIso (Q : ReactiveVectorSpace.{u}) :
    Q.directSum zero.{u} ≅ Q where
  hom :=
    let e : (Q.carrier × PUnit.{u + 1}) ≃L[ℝ] Q.carrier :=
      { toFun := Prod.fst
        invFun := fun q ↦ (q, PUnit.unit)
        left_inv := fun ⟨_, u⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk continuous_const }
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨q, u⟩
        have h :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ Q.carrier PUnit.{u + 1}) = ξ := by
          ext x
          rfl
        have hs := congrArg Prod.fst
          (directSum_sharp_apply Q zero.{u} q u (ξ.comp e.toContinuousLinearMap))
        change ((Q.directSum zero.{u}).sharp (q, u) (ξ.comp e.toContinuousLinearMap)).1 =
          Q.sharp q ξ
        rw [hs]
        exact congrArg (Q.sharp q) h }
  inv :=
    let e : Q.carrier ≃L[ℝ] (Q.carrier × PUnit.{u + 1}) :=
      { toFun := fun q ↦ (q, PUnit.unit)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, u⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_id.prodMk continuous_const
        continuous_invFun := continuous_fst }
    { equiv := e
      sharp_equivariant q ξ := by
        have h :
            ξ.comp e.toContinuousLinearMap =
              ξ.comp (ContinuousLinearMap.inl ℝ Q.carrier PUnit.{u + 1}) := by
          ext x
          rfl
        have ht := directSum_sharp_apply Q zero.{u} q PUnit.unit ξ
        refine Prod.ext ?_ ?_
        · change Q.sharp q (ξ.comp e.toContinuousLinearMap) =
            ((Q.directSum zero.{u}).sharp (q, PUnit.unit) ξ).1
          rw [congrArg Prod.fst ht]
          exact congrArg (Q.sharp q) h
        · change PUnit.unit = ((Q.directSum zero.{u}).sharp (q, PUnit.unit) ξ).2
          rw [congrArg Prod.snd ht] }
  hom_inv_id := hom_ext fun ⟨_, u⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

/-- Swap isomorphism `Q ⊕ W ≅ W ⊕ Q` in `ReactiveVectorSpace`. -/
@[expose] noncomputable def directSumBraiding (Q W : ReactiveVectorSpace.{u}) :
    Q.directSum W ≅ W.directSum Q where
  hom :=
    let e : (Q.carrier × W.carrier) ≃L[ℝ] (W.carrier × Q.carrier) :=
      ContinuousLinearEquiv.prodComm ℝ Q.carrier W.carrier
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨q, w⟩
        have h₁ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ Q.carrier W.carrier) =
              ξ.comp (ContinuousLinearMap.inr ℝ W.carrier Q.carrier) := by
          ext x
          rfl
        have h₂ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ Q.carrier W.carrier) =
              ξ.comp (ContinuousLinearMap.inl ℝ W.carrier Q.carrier) := by
          ext y
          rfl
        have hs := directSum_sharp_apply Q W q w (ξ.comp e.toContinuousLinearMap)
        have ht := directSum_sharp_apply W Q w q ξ
        refine Prod.ext ?_ ?_
        · change ((Q.directSum W).sharp (q, w) (ξ.comp e.toContinuousLinearMap)).2 =
            ((W.directSum Q).sharp (w, q) ξ).1
          rw [congrArg Prod.snd hs, congrArg Prod.fst ht]
          exact congrArg (W.sharp w) h₂
        · change ((Q.directSum W).sharp (q, w) (ξ.comp e.toContinuousLinearMap)).1 =
            ((W.directSum Q).sharp (w, q) ξ).2
          rw [congrArg Prod.fst hs, congrArg Prod.snd ht]
          exact congrArg (Q.sharp q) h₁ }
  inv :=
    let e : (W.carrier × Q.carrier) ≃L[ℝ] (Q.carrier × W.carrier) :=
      ContinuousLinearEquiv.prodComm ℝ W.carrier Q.carrier
    { equiv := e
      sharp_equivariant p ξ := by
        rcases p with ⟨w, q⟩
        have h₁ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inl ℝ W.carrier Q.carrier) =
              ξ.comp (ContinuousLinearMap.inr ℝ Q.carrier W.carrier) := by
          ext x
          rfl
        have h₂ :
            (ξ.comp e.toContinuousLinearMap).comp
                (ContinuousLinearMap.inr ℝ W.carrier Q.carrier) =
              ξ.comp (ContinuousLinearMap.inl ℝ Q.carrier W.carrier) := by
          ext y
          rfl
        have hs := directSum_sharp_apply W Q w q (ξ.comp e.toContinuousLinearMap)
        have ht := directSum_sharp_apply Q W q w ξ
        refine Prod.ext ?_ ?_
        · change ((W.directSum Q).sharp (w, q) (ξ.comp e.toContinuousLinearMap)).2 =
            ((Q.directSum W).sharp (q, w) ξ).1
          rw [congrArg Prod.snd hs, congrArg Prod.fst ht]
          exact congrArg (Q.sharp q) h₂
        · change ((W.directSum Q).sharp (w, q) (ξ.comp e.toContinuousLinearMap)).1 =
            ((Q.directSum W).sharp (q, w) ξ).2
          rw [congrArg Prod.fst hs, congrArg Prod.snd ht]
          exact congrArg (W.sharp w) h₁ }
  hom_inv_id := hom_ext fun ⟨_, _⟩ ↦ rfl
  inv_hom_id := hom_ext fun ⟨_, _⟩ ↦ rfl

/-- Reducible monoidal structure data `(0, ⊕)` on `ReactiveVectorSpace.{u}`. -/
@[reducible] noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct ReactiveVectorSpace.{u} where
  tensorObj := directSum
  whiskerLeft Q _ _ g := directSumMap (𝟙 Q) g
  whiskerRight f W := directSumMap f (𝟙 W)
  tensorHom f g := directSumMap f g
  tensorUnit := zero.{u}
  associator := directSumAssoc
  leftUnitor := zeroDirectSumIso
  rightUnitor := directSumZeroIso

/-- The monoidal structure `(0, ⊕)` on `ReactiveVectorSpace.{u}`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory ReactiveVectorSpace.{u} where
  tensorHom_def _ _ := hom_ext fun _ ↦ rfl
  id_tensorHom_id _ _ := hom_ext fun _ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ ↦ rfl
  whiskerLeft_id _ _ := hom_ext fun _ ↦ rfl
  id_whiskerRight _ _ := hom_ext fun _ ↦ rfl
  associator_naturality _ _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  leftUnitor_naturality _ := hom_ext fun ⟨_, _⟩ ↦ rfl
  rightUnitor_naturality _ := hom_ext fun ⟨_, _⟩ ↦ rfl
  pentagon _ _ _ _ := hom_ext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  triangle _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl

theorem tensorObj_eq_directSum (Q W : ReactiveVectorSpace.{u}) : Q ⊗ W = Q.directSum W := rfl

theorem tensorUnit_eq_zero : 𝟙_ ReactiveVectorSpace.{u} = zero.{u} := rfl

@[simp]
theorem tensorHom_equiv {Q₁ W₁ Q₂ W₂ : ReactiveVectorSpace.{u}} (f : Q₁ ⟶ W₁) (g : Q₂ ⟶ W₂)
    (p : Q₁.carrier × Q₂.carrier) : (f ⊗ₘ g).equiv p = (f.equiv p.1, g.equiv p.2) := rfl

@[simp]
theorem whiskerLeft_equiv (Q : ReactiveVectorSpace.{u}) {W₁ W₂ : ReactiveVectorSpace.{u}}
    (g : W₁ ⟶ W₂) (p : Q.carrier × W₁.carrier) : (Q ◁ g).equiv p = (p.1, g.equiv p.2) := rfl

@[simp]
theorem whiskerRight_equiv {Q₁ Q₂ : ReactiveVectorSpace.{u}} (f : Q₁ ⟶ Q₂)
    (W : ReactiveVectorSpace.{u}) (p : Q₁.carrier × W.carrier) :
    (f ▷ W).equiv p = (f.equiv p.1, p.2) := rfl

@[simp]
theorem associator_hom_equiv (Q W R : ReactiveVectorSpace.{u})
    (x : (Q.carrier × W.carrier) × R.carrier) :
    (α_ Q W R).hom.equiv x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp]
theorem associator_inv_equiv (Q W R : ReactiveVectorSpace.{u})
    (x : Q.carrier × (W.carrier × R.carrier)) :
    (α_ Q W R).inv.equiv x = ((x.1, x.2.1), x.2.2) := rfl

@[simp]
theorem leftUnitor_hom_equiv (Q : ReactiveVectorSpace.{u}) (p : PUnit.{u + 1} × Q.carrier) :
    (λ_ Q).hom.equiv p = p.2 := rfl

@[simp]
theorem leftUnitor_inv_equiv (Q : ReactiveVectorSpace.{u}) (q : Q.carrier) :
    (λ_ Q).inv.equiv q = (PUnit.unit, q) := rfl

@[simp]
theorem rightUnitor_hom_equiv (Q : ReactiveVectorSpace.{u}) (p : Q.carrier × PUnit.{u + 1}) :
    (ρ_ Q).hom.equiv p = p.1 := rfl

@[simp]
theorem rightUnitor_inv_equiv (Q : ReactiveVectorSpace.{u}) (q : Q.carrier) :
    (ρ_ Q).inv.equiv q = (q, PUnit.unit) := rfl

/-- The braided monoidal structure on `ReactiveVectorSpace.{u}`. -/
@[reducible] noncomputable instance instBraidedCategory :
    BraidedCategory ReactiveVectorSpace.{u} where
  braiding := directSumBraiding
  braiding_naturality_right := by intros; exact hom_ext fun _ ↦ rfl
  braiding_naturality_left := by intros; exact hom_ext fun _ ↦ rfl
  hexagon_forward _ _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  hexagon_reverse _ _ _ := hom_ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

@[simp]
theorem braiding_hom_equiv (Q W : ReactiveVectorSpace.{u}) (p : Q.carrier × W.carrier) :
    (β_ Q W).hom.equiv p = (p.2, p.1) := rfl

@[simp]
theorem braiding_inv_equiv (Q W : ReactiveVectorSpace.{u}) (p : W.carrier × Q.carrier) :
    (β_ Q W).inv.equiv p = (p.2, p.1) := rfl

/-- The symmetric monoidal structure on `ReactiveVectorSpace.{u}`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory ReactiveVectorSpace.{u} where
  symmetry _ _ := hom_ext fun _ ↦ rfl

/-! #### Strong Symmetric Monoidal Forgetful Functor to `SmoothManifoldCat` -/

/-- The forgetful functor sending a reactive vector space to its underlying smooth manifold. -/
@[expose] noncomputable def forgetToMfd : ReactiveVectorSpace.{u} ⥤ SmoothManifoldCat.{u} where
  obj Q := SmoothManifoldCat.ofNormedSpace Q.carrier
  map f := SmoothManifoldCat.ofContDiff f.equiv f.equiv.contDiff
  map_id _ := SmoothManifoldCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := SmoothManifoldCat.hom_ext fun _ ↦ rfl

@[simp]
theorem forgetToMfd_obj (Q : ReactiveVectorSpace.{u}) :
    forgetToMfd.obj Q = SmoothManifoldCat.ofNormedSpace Q.carrier := rfl

@[simp]
theorem forgetToMfd_map_toFun {Q W : ReactiveVectorSpace.{u}} (f : Q ⟶ W) (q : Q.carrier) :
    (forgetToMfd.map f).toFun q = f.equiv q := rfl

/-- `forgetToMfd` is a strong monoidal functor. -/
noncomputable instance instForgetToMfdMonoidal : forgetToMfd.{u}.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        eqToIso
          (show 𝟙_ SmoothManifoldCat.{u} = forgetToMfd.obj (𝟙_ ReactiveVectorSpace.{u}) from
            SmoothManifoldCat.tensorUnit_eq_unit)
      μIso := fun Q W ↦
        eqToIso (SmoothManifoldCat.tensorObj_eq_prod _ _) ≪≫
          SmoothManifoldCat.prodOfNormedSpaceIso Q.carrier W.carrier
      μIso_hom_natural_left := fun f W ↦ by
        rw [SmoothManifoldCat.whiskerRight_eq_prodMap]
        exact SmoothManifoldCat.hom_ext fun _ ↦ rfl
      μIso_hom_natural_right := fun Q g ↦ by
        rw [SmoothManifoldCat.whiskerLeft_eq_prodMap]
        exact SmoothManifoldCat.hom_ext fun _ ↦ rfl
      associativity := fun Q W R ↦ by
        rw [SmoothManifoldCat.associator_hom_eq, SmoothManifoldCat.whiskerRight_eq_prodMap,
          SmoothManifoldCat.whiskerLeft_eq_prodMap]
        exact SmoothManifoldCat.hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      left_unitality := fun Q ↦ by
        rw [SmoothManifoldCat.leftUnitor_hom_eq, SmoothManifoldCat.whiskerRight_eq_prodMap]
        exact SmoothManifoldCat.hom_ext fun ⟨_, _⟩ ↦ rfl
      right_unitality := fun Q ↦ by
        rw [SmoothManifoldCat.rightUnitor_hom_eq, SmoothManifoldCat.whiskerLeft_eq_prodMap]
        exact SmoothManifoldCat.hom_ext fun ⟨_, _⟩ ↦ rfl }

@[simp]
theorem forgetToMfd_ε_toFun (u : PUnit.{u + 1}) :
    (Functor.LaxMonoidal.ε forgetToMfd.{u}).toFun u = u := rfl

@[simp]
theorem forgetToMfd_η_toFun (u : PUnit.{u + 1}) :
    (Functor.OplaxMonoidal.η forgetToMfd.{u}).toFun u = u := rfl

@[simp]
theorem forgetToMfd_μ_toFun (Q W : ReactiveVectorSpace.{u}) (p : Q.carrier × W.carrier) :
    (Functor.LaxMonoidal.μ forgetToMfd.{u} Q W).toFun p = p := rfl

@[simp]
theorem forgetToMfd_δ_toFun (Q W : ReactiveVectorSpace.{u}) (p : Q.carrier × W.carrier) :
    (Functor.OplaxMonoidal.δ forgetToMfd.{u} Q W).toFun p = p := rfl

/-- `forgetToMfd` is a strong symmetric (braided) monoidal functor. -/
noncomputable instance instForgetToMfdBraided : forgetToMfd.{u}.Braided where
  braided Q W := by
    rw [SmoothManifoldCat.braiding_hom_eq]
    exact SmoothManifoldCat.hom_ext fun _ ↦ rfl

/-! #### Canonical Examples and Witnesses -/

/-- The Euclidean reactive vector space associated to any finite-dimensional real inner product
space, with constant sharp map given by the inverse Riesz representation isomorphism. -/
@[expose, reducible] noncomputable def ofInnerProduct (Q : Type u) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q] : ReactiveVectorSpace.{u} where
  carrier := Q
  sharp _ := (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearMap
  contDiff_sharp := contDiff_const

@[simp]
theorem ofInnerProduct_carrier (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] : (ofInnerProduct Q).carrier = Q := rfl

@[simp]
theorem ofInnerProduct_sharp_apply (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] (q : Q) (ξ : StrongDual ℝ Q) :
    (ofInnerProduct Q).sharp q ξ = (InnerProductSpace.toDual ℝ Q).symm ξ := rfl

theorem ofInnerProduct_isConstant (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] : (ofInnerProduct Q).IsConstant :=
  fun _ ↦ rfl

theorem ofInnerProduct_isNondegenerate (Q : Type u) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q] : (ofInnerProduct Q).IsNondegenerate :=
  fun _ ↦ (InnerProductSpace.toDual ℝ Q).symm.bijective

theorem ofInnerProduct_isSymmetric (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] : (ofInnerProduct Q).IsSymmetric := by
  intro q ξ η
  dsimp only [ofInnerProduct]
  set x := (InnerProductSpace.toDual ℝ Q).symm ξ
  set y := (InnerProductSpace.toDual ℝ Q).symm η
  have hξ : ξ = InnerProductSpace.toDual ℝ Q x :=
    ((InnerProductSpace.toDual ℝ Q).apply_symm_apply ξ).symm
  have hη : η = InnerProductSpace.toDual ℝ Q y :=
    ((InnerProductSpace.toDual ℝ Q).apply_symm_apply η).symm
  calc
    η ((InnerProductSpace.toDual ℝ Q).symm ξ)
      = (InnerProductSpace.toDual ℝ Q y) x := by rw [← hη]
    _ = ⟪y, x⟫_ℝ := InnerProductSpace.toDual_apply_apply
    _ = ⟪x, y⟫_ℝ := real_inner_comm x y
    _ = (InnerProductSpace.toDual ℝ Q x) y := InnerProductSpace.toDual_apply_apply.symm
    _ = ξ ((InnerProductSpace.toDual ℝ Q).symm η) := by rw [← hξ]

@[simp]
theorem ofInnerProduct_flat_apply (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] (q v : Q) :
    (ofInnerProduct Q).flat (ofInnerProduct_isNondegenerate Q) q v =
      InnerProductSpace.toDual ℝ Q v := by
  apply (InnerProductSpace.toDual ℝ Q).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (ofInnerProduct Q).sharp_flat (ofInnerProduct_isNondegenerate Q) q v

@[simp]
theorem ofInnerProduct_pairing (Q : Type u) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] (q v v' : Q) :
    (ofInnerProduct Q).pairing (ofInnerProduct_isNondegenerate Q) q v v' = ⟪v, v'⟫_ℝ := by
  rw [pairing_apply, ofInnerProduct_flat_apply, InnerProductSpace.toDual_apply_apply]

/-- In finite dimensions over `ℝ`, the canonical evaluation map
`Q → StrongDual ℝ (StrongDual ℝ Q)` is a continuous linear equivalence. -/
@[expose] noncomputable def evalDoubleDualEquiv (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] :
    Q ≃L[ℝ] StrongDual ℝ (StrongDual ℝ Q) := by
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ Q).toLinearMap :=
    (NormedSpace.inclusionInDoubleDualLi (E := Q) ℝ).injective
  have hfin₁ :
      Module.finrank ℝ (StrongDual ℝ Q) = Module.finrank ℝ Q := by
    have e : StrongDual ℝ Q ≃ₗ[ℝ] Module.Dual ℝ Q :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    rw [e.finrank_eq, Subspace.dual_finrank_eq]
  have hfin₂ :
      Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ Q)) = Module.finrank ℝ Q := by
    have e : StrongDual ℝ (StrongDual ℝ Q) ≃ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ Q) :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    rw [e.finrank_eq, Subspace.dual_finrank_eq, hfin₁]
  have hbij : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Q).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin₂.symm |>.mp hinj⟩
  exact (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv

@[simp]
theorem evalDoubleDualEquiv_apply (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (q : Q) (ξ : StrongDual ℝ Q) :
    evalDoubleDualEquiv Q q ξ = ξ q := rfl

theorem evalDoubleDualEquiv_symm_eval (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (Φ : StrongDual ℝ (StrongDual ℝ Q))
    (ξ : StrongDual ℝ Q) : ξ ((evalDoubleDualEquiv Q).symm Φ) = Φ ξ := by
  have h := (evalDoubleDualEquiv Q).apply_symm_apply Φ
  exact congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ Q) ↦ Ψ ξ) h

/-- The canonical symplectic reactive vector space on `Q × Q*` with constant sharp map
`λ ↦ (ev₂ λ, -λ ∘ inl)` (equivalently `(ξ, q) ↦ (q, -ξ)` under `(Q × Q*)* ≃ Q* × Q`). -/
@[expose, reducible] noncomputable def canonicalSymplectic (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] : ReactiveVectorSpace.{u} where
  carrier := Q × StrongDual ℝ Q
  sharp _ :=
    ((evalDoubleDualEquiv Q).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (StrongDual ℝ Q) (Q × StrongDual ℝ Q) ℝ).flip
        (ContinuousLinearMap.inr ℝ Q (StrongDual ℝ Q)))).prod
      (-((ContinuousLinearMap.compL ℝ Q (Q × StrongDual ℝ Q) ℝ).flip
        (ContinuousLinearMap.inl ℝ Q (StrongDual ℝ Q))))
  contDiff_sharp := contDiff_const

@[simp]
theorem canonicalSymplectic_carrier (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] : (canonicalSymplectic Q).carrier = (Q × StrongDual ℝ Q) := rfl

theorem canonicalSymplectic_sharp_snd_apply (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q)
    (lam : StrongDual ℝ (Q × StrongDual ℝ Q)) (q' : Q) :
    ((canonicalSymplectic Q).sharp p lam).2 q' = -lam (q', 0) := rfl

theorem canonicalSymplectic_sharp_fst_eval (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q)
    (lam : StrongDual ℝ (Q × StrongDual ℝ Q)) (ξ : StrongDual ℝ Q) :
    ξ ((canonicalSymplectic Q).sharp p lam).1 = lam (0, ξ) :=
  evalDoubleDualEquiv_symm_eval Q _ _

theorem canonicalSymplectic_isConstant (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] : (canonicalSymplectic Q).IsConstant :=
  fun _ ↦ rfl

/-- Explicit inverse of `(canonicalSymplectic Q).sharp p`: sends `(q, ξ)` to
`(q', ξ') ↦ ξ' q - ξ q'`. -/
private noncomputable def canonicalSymplecticFlatCLM (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (q : Q) (ξ : StrongDual ℝ Q) :
    StrongDual ℝ (Q × StrongDual ℝ Q) :=
  (NormedSpace.inclusionInDoubleDual ℝ Q q).comp (ContinuousLinearMap.snd ℝ Q (StrongDual ℝ Q)) -
    ξ.comp (ContinuousLinearMap.fst ℝ Q (StrongDual ℝ Q))

private theorem canonicalSymplecticFlatCLM_apply (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (q q' : Q) (ξ ξ' : StrongDual ℝ Q) :
    canonicalSymplecticFlatCLM Q q ξ (q', ξ') = ξ' q - ξ q' := by
  simp [canonicalSymplecticFlatCLM, NormedSpace.dual_def]

private theorem canonicalSymplectic_sharp_flatCLM (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q) (q : Q)
    (ξ : StrongDual ℝ Q) :
    (canonicalSymplectic Q).sharp p (canonicalSymplecticFlatCLM Q q ξ) = (q, ξ) := by
  refine Prod.ext ?_ ?_
  · apply (evalDoubleDualEquiv Q).injective
    refine ContinuousLinearMap.ext fun η ↦ ?_
    rw [evalDoubleDualEquiv_apply, evalDoubleDualEquiv_apply,
      canonicalSymplectic_sharp_fst_eval, canonicalSymplecticFlatCLM_apply]
    simp
  · refine ContinuousLinearMap.ext fun q' ↦ ?_
    rw [canonicalSymplectic_sharp_snd_apply, canonicalSymplecticFlatCLM_apply]
    simp

private theorem canonicalSymplectic_flatCLM_sharp (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q)
    (lam : StrongDual ℝ (Q × StrongDual ℝ Q)) :
    canonicalSymplecticFlatCLM Q ((canonicalSymplectic Q).sharp p lam).1
      ((canonicalSymplectic Q).sharp p lam).2 = lam := by
  refine ContinuousLinearMap.ext fun ⟨q', ξ'⟩ ↦ ?_
  rw [canonicalSymplecticFlatCLM_apply, canonicalSymplectic_sharp_fst_eval,
    canonicalSymplectic_sharp_snd_apply, sub_neg_eq_add]
  have hsplit : (q', ξ') = (q', (0 : StrongDual ℝ Q)) + ((0 : Q), ξ') := by
    ext <;> simp
  conv_rhs => rw [hsplit, map_add]
  ring

theorem canonicalSymplectic_isNondegenerate (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] : (canonicalSymplectic Q).IsNondegenerate := by
  intro p
  constructor
  · intro lam₁ lam₂ h
    have h₁ := canonicalSymplectic_flatCLM_sharp Q p lam₁
    have h₂ := canonicalSymplectic_flatCLM_sharp Q p lam₂
    rw [h] at h₁
    exact h₁.symm.trans h₂
  · intro ⟨q, ξ⟩
    exact ⟨canonicalSymplecticFlatCLM Q q ξ, canonicalSymplectic_sharp_flatCLM Q p q ξ⟩

theorem canonicalSymplectic_isSkewSymmetric (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] : (canonicalSymplectic Q).IsSkewSymmetric := by
  intro p lam mu
  set v : Q × StrongDual ℝ Q := (canonicalSymplectic Q).sharp p lam
  set w : Q × StrongDual ℝ Q := (canonicalSymplectic Q).sharp p mu
  have hsplit_v : v = (v.1, (0 : StrongDual ℝ Q)) + ((0 : Q), v.2) := by
    ext <;> simp
  have hsplit_w : w = (w.1, (0 : StrongDual ℝ Q)) + ((0 : Q), w.2) := by
    ext <;> simp
  have hmu : mu v = mu (v.1, 0) + mu (0, v.2) := by
    conv_lhs => rw [hsplit_v, map_add]
  have hlam : lam w = lam (w.1, 0) + lam (0, w.2) := by
    conv_lhs => rw [hsplit_w, map_add]
  have hv2 : mu (0, v.2) = -lam (w.1, 0) := by
    rw [← canonicalSymplectic_sharp_fst_eval Q p mu v.2,
      canonicalSymplectic_sharp_snd_apply Q p lam w.1]
  have hw2 : lam (0, w.2) = -mu (v.1, 0) := by
    rw [← canonicalSymplectic_sharp_fst_eval Q p lam w.2,
      canonicalSymplectic_sharp_snd_apply Q p mu v.1]
  rw [hmu, hlam, hv2, hw2]
  ring

/-- The canonical symplectic sharp operator annihilates every covector on itself. -/
theorem canonicalSymplectic_self_annihilate (Q : Type u) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q)
    (lam : StrongDual ℝ (Q × StrongDual ℝ Q)) :
    lam ((canonicalSymplectic Q).sharp p lam) = 0 :=
  (canonicalSymplectic_isSkewSymmetric Q).self_apply p lam

@[simp]
theorem canonicalSymplectic_flat_apply (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q) (q q' : Q) (ξ ξ' : StrongDual ℝ Q) :
    ((canonicalSymplectic Q).flat (canonicalSymplectic_isNondegenerate Q) p (q, ξ)) (q', ξ') =
      ξ' q - ξ q' := by
  have h :
      (canonicalSymplectic Q).flat (canonicalSymplectic_isNondegenerate Q) p (q, ξ) =
        canonicalSymplecticFlatCLM Q q ξ := by
    have hsharp := canonicalSymplectic_sharp_flatCLM Q p q ξ
    have hflat :=
      congrArg
        ((canonicalSymplectic Q).flat (canonicalSymplectic_isNondegenerate Q) p) hsharp.symm
    rw [flat_sharp] at hflat
    exact hflat
  rw [h, canonicalSymplecticFlatCLM_apply]

@[simp]
theorem canonicalSymplectic_pairing (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (p : Q × StrongDual ℝ Q) (q q' : Q) (ξ ξ' : StrongDual ℝ Q) :
    (canonicalSymplectic Q).pairing (canonicalSymplectic_isNondegenerate Q) p (q, ξ) (q', ξ') =
      ξ' q - ξ q' := by
  rw [pairing_apply, canonicalSymplectic_flat_apply]

/-! #### Concrete Non-Vacuity Witnesses on `ℝ` -/

/-- The canonical Euclidean reactive vector space on `ℝ`. -/
@[expose, reducible] noncomputable def realEuclidean : ReactiveVectorSpace.{0} :=
  ofInnerProduct ℝ

/-- The canonical symplectic reactive vector space on `ℝ × ℝ*`. -/
@[expose, reducible] noncomputable def realSymplectic : ReactiveVectorSpace.{0} :=
  canonicalSymplectic ℝ

/-- The negation automorphism `x ↦ -x` of the Euclidean reactive vector space `ℝ`. -/
@[expose] noncomputable def realNegAut : realEuclidean ⟶ realEuclidean where
  equiv := ContinuousLinearEquiv.neg ℝ
  sharp_equivariant q ξ := by
    apply (InnerProductSpace.toDual ℝ ℝ).injective
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
    change
      ⟪-((InnerProductSpace.toDual ℝ ℝ).symm
          (ξ.comp (ContinuousLinearEquiv.neg ℝ).toContinuousLinearMap)), x⟫_ℝ =
        ⟪(InnerProductSpace.toDual ℝ ℝ).symm ξ, x⟫_ℝ
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp

/-- The negation automorphism on `realEuclidean` is a nontrivial reactive automorphism. -/
theorem realNegAut_ne_id : realNegAut ≠ 𝟙 realEuclidean := by
  intro h
  have h1 :
      realNegAut.equiv (1 : ℝ) =
        (𝟙 realEuclidean : realEuclidean ⟶ realEuclidean).equiv (1 : ℝ) :=
    congrArg (fun f : realEuclidean ⟶ realEuclidean ↦ f.equiv (1 : ℝ)) h
  rw [id_equiv] at h1
  change -(1 : ℝ) = (1 : ℝ) at h1
  norm_num at h1

end ReactiveVectorSpace

end Geometry
