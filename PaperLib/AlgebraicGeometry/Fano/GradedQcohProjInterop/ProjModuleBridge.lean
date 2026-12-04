module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.GradedModuleSheaf
public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Affine
public import TauCeti.AlgebraicGeometry.RelativeSpec.Affine

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Ring.Rat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Graded Quasi-Coherent Algebra and Projective-Spectrum Module Sheaf Bridges

Interoperability bridges between graded quasi-coherent `𝒪_X`-algebras, relative `Proj`, and
associated sheaves of `ℤ`-graded modules on `Proj`:
1. **Degree-zero subalgebra and transported grading**: canonical `Γ(X, U)`-algebra equivalence
   `gradedQuasicoherentDegreeZeroSubalgebra A U`, compatible with `gradedSectionsEquiv`,
   `ιTotal`, open restrictions, and graded algebra morphisms, plus `transportGrading` and
   `projTransportGradingIso`.
2. **Affine relative `Proj` compatibility**: over `[IsAffine X]`, compatibility of
   `gradedSectionsEquiv`, `relativeProjIsoProj`, `Proj.toSpecZero`,
   `relativeSpecIsoSpec`, `relativeSpecToBase`, and basic-open restriction.
3. **Exactness of `Proj.gradedModuleSheaf.map`**: stalkwise and sheaf-level exactness and short
   exactness of `M ↦ M~` on degree-preserving `A`-linear maps.
4. **Pullback and functoriality**: section pullback, pushforward comparison, adjoint pullback
   `(Proj.map f hf)^* M~ ⟶ N~` on `const m s`, identity/composition laws, and witnesses over
   `Spec ℚ` and `ℙ¹_ℚ`.

## Main declarations

* `gradedQuasicoherentDegreeZeroSubalgebra`, `gradedQuasicoherentDegreeZeroToTotalAlgHom`,
  `transportGrading`, `projTransportGradingIso`.
* `gradedSectionsEquiv_affineProj_compat`, `gradedSectionsEquiv_affineProj_toSpecCoeff`,
  `gradedSectionsEquiv_affineProj_relativeSpec_compat`,
  `gradedSectionsEquiv_affineProj_basicOpen_restrict`.
* `projGradedModuleSheaf_map_exact_stalk_fun`, `projGradedModuleSheaf_map_exact_stalk`,
  `projGradedModuleSheaf_map_shortExact_stalk`, `projGradedModuleSheaf_map_exact`,
  `projGradedModuleSheaf_map_shortExact`.
* `gradedModuleSheafComap`, `gradedModuleSheafPushforwardMap`,
  `projGradedModuleSheafPullbackMap`, `projGradedModuleSheaf_const_pullback`,
  `projGradedModuleSheaf_pullback_id`, `projGradedModuleSheaf_pullback_comp`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicGeometry.GradedQcohProjInterop

open _root_.AlgebraicGeometry
open CategoryTheory Limits Opposite TopologicalSpace DirectSum HomogeneousIdeal
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open _root_.AlgebraicGeometry.ProjectiveSpectrum

universe u

/-! ### Section 1: Degree-Zero Subalgebra and Transported Grading -/

section TransportGrading

variable {R S T : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- Transport an internal `ℕ`-grading `𝒜` on `S` along `e : S ≃ₐ[R] T`. -/
@[expose]
def transportGrading (𝒜 : ℕ → Submodule R S) (e : S ≃ₐ[R] T) : ℕ → Submodule R T :=
  fun n ↦ (𝒜 n).map e.toLinearMap

/-- Membership characterization for `transportGrading`. -/
theorem mem_transportGrading_iff (𝒜 : ℕ → Submodule R S) (e : S ≃ₐ[R] T) (n : ℕ) (z : T) :
    z ∈ transportGrading 𝒜 e n ↔ e.symm z ∈ 𝒜 n :=
  ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h, AlgEquiv.toLinearMap_apply, e.symm_apply_apply]; exact hw,
   fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩

/-- Transporting a grading preserves `SetLike.GradedOne`. -/
instance instGradedOneTransportGrading (𝒜 : ℕ → Submodule R S) [SetLike.GradedOne 𝒜]
    (e : S ≃ₐ[R] T) : SetLike.GradedOne (transportGrading 𝒜 e) where
  one_mem := by rw [mem_transportGrading_iff, map_one]; exact SetLike.GradedOne.one_mem

/-- Transporting a grading preserves `SetLike.GradedMul`. -/
instance instGradedMulTransportGrading (𝒜 : ℕ → Submodule R S) [SetLike.GradedMul 𝒜]
    (e : S ≃ₐ[R] T) : SetLike.GradedMul (transportGrading 𝒜 e) where
  mul_mem {i j a b} ha hb := by
    rw [mem_transportGrading_iff] at ha hb ⊢; rw [map_mul]; exact SetLike.GradedMul.mul_mem ha hb

/-- Transporting a `DirectSum.Decomposition` along `e : S ≃ₐ[R] T`. -/
instance instDecompositionTransportGrading (𝒜 : ℕ → Submodule R S) [DirectSum.Decomposition 𝒜]
    (e : S ≃ₐ[R] T) : DirectSum.Decomposition (transportGrading 𝒜 e) :=
  let piece (n : ℕ) : 𝒜 n →+ transportGrading 𝒜 e n :=
    { toFun y := ⟨e y.1,
        (mem_transportGrading_iff 𝒜 e n _).2 (by rw [e.symm_apply_apply]; exact y.2)⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' _ _ := Subtype.ext (map_add e _ _) }
  { decompose' z := DirectSum.map piece (DirectSum.decompose 𝒜 (e.symm z))
    left_inv z := by
      have hsum : ∀ d : ⨁ n, 𝒜 n, DirectSum.coeAddMonoidHom (transportGrading 𝒜 e)
          (DirectSum.map piece d) = e (DirectSum.coeAddMonoidHom 𝒜 d) := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of n y =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
        | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      have hleft : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 (e.symm z)) = e.symm z :=
        (DirectSum.decompose 𝒜).symm_apply_apply (e.symm z)
      rw [hsum, hleft, e.apply_symm_apply]
    right_inv d := by
      induction d using DirectSum.induction_on with
      | zero => dsimp only; simp
      | of n z =>
        dsimp only
        rw [DirectSum.coeAddMonoidHom_of,
          DirectSum.decompose_of_mem 𝒜 ((mem_transportGrading_iff 𝒜 e n z.1).1 z.2),
          DirectSum.map_of]
        exact congrArg (DirectSum.of _ n) (Subtype.ext (e.apply_symm_apply z.1))
      | add _ _ h₁ h₂ =>
        dsimp only at h₁ h₂ ⊢
        rw [map_add, map_add, DirectSum.decompose_add, map_add, h₁, h₂] }

/-- Transporting an internally graded algebra yields a `GradedRing`. -/
instance instGradedRingTransportGrading (𝒜 : ℕ → Submodule R S) [GradedRing 𝒜] (e : S ≃ₐ[R] T) :
    GradedRing (transportGrading 𝒜 e) where

/-- Forward graded ring homomorphism `𝒜 →+*ᵍ transportGrading 𝒜 e` induced by `e`. -/
@[expose]
def transportGradingHom (𝒜 : ℕ → Submodule R S) (e : S ≃ₐ[R] T) : 𝒜 →+*ᵍ transportGrading 𝒜 e where
  __ := e.toRingHom
  map_mem {n x} hx := (mem_transportGrading_iff 𝒜 e n _).2
    (by change e.symm (e x) ∈ 𝒜 n; rw [e.symm_apply_apply]; exact hx)

/-- Inverse graded ring homomorphism `transportGrading 𝒜 e →+*ᵍ 𝒜` induced by `e.symm`. -/
@[expose]
def transportGradingInv (𝒜 : ℕ → Submodule R S) (e : S ≃ₐ[R] T) : transportGrading 𝒜 e →+*ᵍ 𝒜 where
  __ := e.symm.toRingHom
  map_mem {n z} hz := (mem_transportGrading_iff 𝒜 e n z).1 hz

/-- An `R`-algebra equivalence `e : S ≃ₐ[R] T` induces `Proj (transportGrading 𝒜 e) ≅ Proj 𝒜`. -/
@[expose]
def projTransportGradingIso (𝒜 : ℕ → Submodule R S) [GradedRing 𝒜] (e : S ≃ₐ[R] T) :
    Proj (transportGrading 𝒜 e) ≅ Proj 𝒜 :=
  Proj.mapIso (transportGradingHom 𝒜 e) (transportGradingInv 𝒜 e)
    e.apply_symm_apply e.symm_apply_apply

/-- `projTransportGradingIso` commutes with the coefficient projections `Proj.toSpecCoeff`. -/
theorem projTransportGradingIso_hom_toSpecCoeff (𝒜 : ℕ → Submodule R S) [GradedRing 𝒜]
    (e : S ≃ₐ[R] T) :
    (projTransportGradingIso 𝒜 e).hom ≫ Proj.toSpecCoeff 𝒜 =
      Proj.toSpecCoeff (transportGrading 𝒜 e) := by
  refine (congrArg (· ≫ Proj.toSpecCoeff 𝒜) (Proj.mapIso_hom _ _ _ _)).trans ?_
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext (e.commutes r)

end TransportGrading

section DegreeZeroSubalgebra

variable {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) (U : X.Opens)

/-- Canonical `Γ(X, U)`-algebra equivalence identifying the sections `Γ(A₀, U)` of the degree-zero
algebra of a graded quasi-coherent `𝒪_X`-algebra `A` with the degree-zero subalgebra
`SetLike.GradeZero.subalgebra (A.obj.gradedSectionsGrading U)` of `⨁ n, Γ(Aₙ, U)`. -/
@[expose]
def gradedQuasicoherentDegreeZeroSubalgebra :
    Γ(A.obj.degreeZeroAlgebra.X, U) ≃ₐ[Γ(X, U)]
      SetLike.GradeZero.subalgebra (A.obj.gradedSectionsGrading U) :=
  AlgEquiv.ofLinearEquiv
    { toFun x := ⟨DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) 0 x,
        A.obj.of_mem_gradedSectionsGrading 0 x⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' r x := Subtype.ext (DirectSum.of_smul (R := (Γ(X, U) : Type u))
        (M := fun n ↦ Γ(A.obj.X n, U)) 0 r x)
      invFun y := y.1 0
      left_inv x := (A.obj.degreeZeroSectionsAlgEquiv U).left_inv x
      right_inv y := Subtype.ext (congrArg Subtype.val
        ((A.obj.degreeZeroSectionsAlgEquiv U).right_inv ⟨y.1, y.2⟩)) }
    (Subtype.ext (congrArg Subtype.val (map_one (A.obj.degreeZeroSectionsAlgEquiv U))))
    (fun x y ↦ Subtype.ext (congrArg Subtype.val
      (map_mul (A.obj.degreeZeroSectionsAlgEquiv U) x y)))

/-- Forward evaluation of `gradedQuasicoherentDegreeZeroSubalgebra`. -/
@[simp]
theorem gradedQuasicoherentDegreeZeroSubalgebra_apply (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) =
      DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) 0 x := rfl

/-- Inverse evaluation of `gradedQuasicoherentDegreeZeroSubalgebra`. -/
@[simp]
theorem gradedQuasicoherentDegreeZeroSubalgebra_symm_apply
    (y : SetLike.GradeZero.subalgebra (A.obj.gradedSectionsGrading U)) :
    (gradedQuasicoherentDegreeZeroSubalgebra A U).symm y = y.1 0 := rfl

/-- `gradedSectionsHom` on the degree-zero subalgebra image recovers `(ιTotal A 0).app U x`. -/
theorem gradedQuasicoherentDegreeZeroSubalgebra_gradedSectionsHom
    (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    gradedSectionsHom A U
        (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) =
      (ιTotal A 0).app U x := gradedSectionsHom_of A U 0 x

/-- Over an affine open `U`, `(gradedSectionsEquiv A U hU).symm` sends `(ιTotal A 0).app U x`
to `gradedQuasicoherentDegreeZeroSubalgebra A U x`. -/
theorem gradedQuasicoherentDegreeZeroSubalgebra_ιTotal_app (hU : IsAffineOpen U)
    (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    (gradedSectionsEquiv A U hU).symm ((ιTotal A 0).app U x) =
      (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) :=
  gradedSectionsEquiv_symm_ιTotal_app A U hU 0 x

/-- Canonical `Γ(X, U)`-algebra homomorphism `Γ(A₀, U) →ₐ Γ(⨁ₙ Aₙ, U)`. -/
@[expose]
def gradedQuasicoherentDegreeZeroToTotalAlgHom :
    Γ(A.obj.degreeZeroAlgebra.X, U) →ₐ[Γ(X, U)] Γ((toQuasicoherentAlgebra.obj A).obj.X, U) :=
  (gradedSectionsHom A U).comp
    ((SetLike.GradeZero.subalgebra (A.obj.gradedSectionsGrading U)).val.comp
      (gradedQuasicoherentDegreeZeroSubalgebra A U).toAlgHom)

/-- On elements, `gradedQuasicoherentDegreeZeroToTotalAlgHom` is `(ιTotal A 0).app U`. -/
@[simp]
theorem gradedQuasicoherentDegreeZeroToTotalAlgHom_apply (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    gradedQuasicoherentDegreeZeroToTotalAlgHom A U x = (ιTotal A 0).app U x :=
  gradedSectionsHom_of A U 0 x

/-- Over an affine open `U`, `gradedQuasicoherentDegreeZeroToTotalAlgHom` is injective. -/
theorem gradedQuasicoherentDegreeZeroToTotalAlgHom_injective (hU : IsAffineOpen U) :
    Function.Injective (gradedQuasicoherentDegreeZeroToTotalAlgHom A U) :=
  (gradedSectionsHom_bijective A U hU).injective.comp
    (Subtype.val_injective.comp (gradedQuasicoherentDegreeZeroSubalgebra A U).injective)

/-- `gradedQuasicoherentDegreeZeroSubalgebra` commutes with open restrictions. -/
theorem gradedQuasicoherentDegreeZeroSubalgebra_restrict {U V : X.Opens} (i : V ⟶ U)
    (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    (gradedQuasicoherentDegreeZeroSubalgebra A V
        (A.obj.degreeZeroAlgebra.restrictSections i x) : ⨁ n, Γ(A.obj.X n, V)) =
      A.obj.restrictGradedSections i
        (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) := by
  have h := congrArg Subtype.val (A.obj.degreeZeroSectionsAlgEquiv_restrictSections i x)
  rw [GradedRingHom.gradedZeroRingHom_apply_coe, CommMon.restrictGradedSectionsGradedHom_apply] at h
  exact h

/-- `gradedQuasicoherentDegreeZeroSubalgebra` is natural in morphisms `f : A ⟶ B`. -/
theorem gradedQuasicoherentDegreeZeroSubalgebra_map {B : GradedQuasicoherentAlgebra X}
    (f : A ⟶ B) (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    (gradedQuasicoherentDegreeZeroSubalgebra B U
        (CommMon.sectionsAlgHom (CommMon.degreeZeroAlgebraFunctor.map f.hom) U x) :
          ⨁ n, Γ(B.obj.X n, U)) =
      CommMon.gradedSectionsMap f.hom U
        (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) := by
  have h := congrArg Subtype.val (CommMon.degreeZeroSectionsAlgEquiv_sectionsAlgHom f.hom U x)
  rw [GradedRingHom.gradedZeroRingHom_apply_coe, CommMon.gradedSectionsGradedHom_apply] at h
  exact h

/-- `gradedQuasicoherentDegreeZeroSubalgebra` agrees with `CommMon.degreeZeroSectionsAlgEquiv`. -/
theorem gradedQuasicoherentDegreeZeroSubalgebra_eq_degreeZeroSectionsAlgEquiv
    (x : Γ(A.obj.degreeZeroAlgebra.X, U)) :
    (gradedQuasicoherentDegreeZeroSubalgebra A U x : ⨁ n, Γ(A.obj.X n, U)) =
      (A.obj.degreeZeroSectionsAlgEquiv U x : ⨁ n, Γ(A.obj.X n, U)) := rfl

end DegreeZeroSubalgebra

/-! ### Section 2: Affine Relative `Proj` Compatibility -/

section AffineProjCompat

variable {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)

/-- **Coefficient-projection compatibility on an affine base**: factoring `A.obj.relativeProjToBase`
through `A.obj.relativeProjIsoProj`, `Proj.toSpecZero`, `A.obj.degreeZeroSectionsAlgEquiv`,
and `X.isoSpec.inv`. -/
theorem gradedSectionsEquiv_affineProj_toSpecCoeff [IsAffine X] :
    A.obj.relativeProjIsoProj.hom ≫ Proj.toSpecZero (A.obj.gradedSectionsGrading ⊤) ≫
        Spec.map (CommRingCat.ofHom (A.obj.degreeZeroSectionsAlgEquiv ⊤).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(A.obj.degreeZeroAlgebra.X, ⊤))) ≫
        X.isoSpec.inv =
      A.obj.relativeProjToBase := by
  have hcomm : CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(A.obj.degreeZeroAlgebra.X, ⊤)) ≫
      CommRingCat.ofHom (A.obj.degreeZeroSectionsAlgEquiv ⊤).toRingHom =
      CommRingCat.ofHom (algebraMap Γ(X, ⊤) (A.obj.gradedSectionsGrading ⊤ 0)) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦
      (A.obj.degreeZeroSectionsAlgEquiv ⊤).commutes r
  have hspec : Proj.toSpecZero (A.obj.gradedSectionsGrading ⊤) ≫
      Spec.map (CommRingCat.ofHom (A.obj.degreeZeroSectionsAlgEquiv ⊤).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(A.obj.degreeZeroAlgebra.X, ⊤))) =
      Proj.toSpecCoeff (A.obj.gradedSectionsGrading ⊤) := by
    rw [← Spec.map_comp, hcomm, Proj.toSpecCoeff_def]
  rw [← Category.assoc _ (Spec.map (CommRingCat.ofHom (algebraMap _ _))),
    ← Category.assoc (Proj.toSpecZero _), hspec]
  exact A.obj.relativeProjIsoProj_hom_toBase

/-- **Affine relative `Proj` compatibility with `gradedSectionsEquiv` and degree-zero
factorization**: over an affine base `X`,
1. `A.obj.relativeProjIsoProj` factors `A.obj.relativeProjToBase` through `Proj.toSpecZero`,
   `Spec` of `A.obj.degreeZeroSectionsAlgEquiv ⊤`, `A.obj.degreeZeroAlgebra.relativeSpecIsoSpec`,
   and `A.obj.degreeZeroAlgebra.relativeSpecToBase`; and
2. on the direct-sum algebra of global sections, `Spec.map` of `(gradedSectionsEquiv A ⊤ _).symm`
   intertwines `gradedQuasicoherentDegreeZeroToTotalAlgHom` with
   `gradedQuasicoherentDegreeZeroSubalgebra`. -/
theorem gradedSectionsEquiv_affineProj_compat [IsAffine X] :
    (A.obj.relativeProjIsoProj.hom ≫ Proj.toSpecZero (A.obj.gradedSectionsGrading ⊤) ≫
        Spec.map (CommRingCat.ofHom (A.obj.degreeZeroSectionsAlgEquiv ⊤).toRingHom) ≫
        A.obj.degreeZeroAlgebra.relativeSpecIsoSpec.inv ≫
        A.obj.degreeZeroAlgebra.relativeSpecToBase =
      A.obj.relativeProjToBase) ∧
    (Spec.map (CommRingCat.ofHom (gradedSectionsEquiv A ⊤ (isAffineOpen_top X)).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (gradedQuasicoherentDegreeZeroToTotalAlgHom A ⊤).toRingHom) =
      Spec.map (CommRingCat.ofHom
          (SetLike.GradeZero.subalgebra (A.obj.gradedSectionsGrading ⊤)).val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (gradedQuasicoherentDegreeZeroSubalgebra A ⊤).toRingHom)) := by
  constructor
  · rw [A.obj.degreeZeroAlgebra.relativeSpecIsoSpec_inv_relativeSpecToBase,
      A.obj.degreeZeroAlgebra.toSectionsPresheaf_app (op ⊤)]
    exact gradedSectionsEquiv_affineProj_toSpecCoeff A
  · refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
    refine CommRingCat.hom_ext <| RingHom.ext fun x ↦ ?_
    change (gradedSectionsEquiv A ⊤ (isAffineOpen_top X)).symm
      (gradedQuasicoherentDegreeZeroToTotalAlgHom A ⊤ x) = DirectSum.of _ 0 x
    rw [gradedQuasicoherentDegreeZeroToTotalAlgHom_apply]
    exact gradedSectionsEquiv_symm_ιTotal_app A ⊤ (isAffineOpen_top X) 0 x

/-- **Relative spectrum compatibility with `gradedSectionsEquiv`**: over an affine base `X`,
identifying `(toQuasicoherentAlgebra.obj A).obj.relativeSpec` with
`Spec (.of (⨁ n, Γ(A.obj.X n, ⊤)))` via `relativeSpecIsoSpec` and `gradedSectionsEquiv` respects
the structure morphism to `X`. -/
theorem gradedSectionsEquiv_affineProj_relativeSpec_compat [IsAffine X] :
    (toQuasicoherentAlgebra.obj A).obj.relativeSpecIsoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (gradedSectionsEquiv A ⊤ (isAffineOpen_top X)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (⨁ n, Γ(A.obj.X n, ⊤)))) ≫
        X.isoSpec.inv =
      (toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase := by
  have hcomm : CommRingCat.ofHom (algebraMap Γ(X, ⊤) (⨁ n, Γ(A.obj.X n, ⊤))) ≫
      CommRingCat.ofHom (gradedSectionsEquiv A ⊤ (isAffineOpen_top X)).toRingHom =
      CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ((toQuasicoherentAlgebra.obj A).obj.X, ⊤)) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦
      (gradedSectionsEquiv A ⊤ (isAffineOpen_top X)).commutes r
  rw [← Category.assoc _ (Spec.map (CommRingCat.ofHom (algebraMap _ _))), ← Spec.map_comp, hcomm]
  exact (toQuasicoherentAlgebra.obj A).obj.relativeSpecIsoSpec_hom_toBase

/-- **Basic-open restriction compatibility**: for an affine open `U` of `X` and `f : Γ(X, U)`,
1. `Proj.map` along `restrictGradedSectionsGradedHom` commutes with `Proj.toSpecCoeff`, and
2. `gradedSectionsEquiv` intertwines `restrictSections` on `toQuasicoherentAlgebra.obj A` with
   `restrictGradedSections`. -/
theorem gradedSectionsEquiv_affineProj_basicOpen_restrict (U : X.Opens) (hU : IsAffineOpen U)
    (f : Γ(X, U)) :
    (Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE (X.basicOpen_le f)))
          (A.obj.irrelevant_le_map_restrictGradedSectionsGradedHom f hU _) ≫
        Proj.toSpecCoeff (A.obj.gradedSectionsGrading U) =
      Proj.toSpecCoeff (A.obj.gradedSectionsGrading (X.basicOpen f)) ≫
        Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)) ∧
    ∀ x : ⨁ n, Γ(A.obj.X n, U),
      (toQuasicoherentAlgebra.obj A).obj.restrictSections (homOfLE (X.basicOpen_le f))
          (gradedSectionsEquiv A U hU x) =
        gradedSectionsEquiv A (X.basicOpen f) (hU.basicOpen f)
          (A.obj.restrictGradedSections (homOfLE (X.basicOpen_le f)) x) :=
  ⟨(A.obj.isPullback_proj_restrictGradedSections f hU (homOfLE (X.basicOpen_le f))).w,
    fun x ↦ by
      rw [gradedSectionsEquiv_apply, gradedSectionsEquiv_apply]
      exact restrictSections_gradedSectionsHom A U (homOfLE (X.basicOpen_le f)) x⟩

end AffineProjCompat

/-! ### Section 3: Stalkwise and Sheaf-Level Exactness of `Proj.gradedModuleSheaf.map` -/

section Exactness

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A degree-preserving `A`-linear map commutes with homogeneous decomposition in every degree. -/
theorem coe_decompose_map_of_mem_graded {M₁ M₂ : Type*} {τ₁ τ₂ : Type*}
    [AddCommGroup M₁] [Module A M₁] [SetLike τ₁ M₁] [AddSubgroupClass τ₁ M₁]
    (ℳ₁ : ℤ → τ₁) [DirectSum.Decomposition ℳ₁]
    [AddCommGroup M₂] [Module A M₂] [SetLike τ₂ M₂] [AddSubgroupClass τ₂ M₂]
    (ℳ₂ : ℤ → τ₂) [DirectSum.Decomposition ℳ₂]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (m : M₁) (d : ℤ) :
    (DirectSum.decompose ℳ₂ (φ m) d : M₂) = φ (DirectSum.decompose ℳ₁ m d : M₁) := by
  classical
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose ℳ₁ m, map_sum, DirectSum.decompose_sum,
      DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single d]
  · by_cases hd : d ∈ (DirectSum.decompose ℳ₁ m).support
    · exact DirectSum.decompose_of_mem_same ℳ₂ (hφ (SetLike.coe_mem _))
    · rw [DFinsupp.notMem_support_iff.1 hd]; simp
  · exact fun _ _ hld ↦ DirectSum.decompose_of_mem_ne ℳ₂ (hφ (SetLike.coe_mem _)) hld
  · intro hd; rw [DFinsupp.notMem_support_iff.1 hd]; simp

/-- Homogeneous decomposition of `a • m` when `m` is homogeneous of degree `k`. -/
private theorem coe_decompose_smul_add_right {M : Type*} {τ : Type*}
    [AddCommGroup M] [Module A M] [SetLike τ M] [AddSubgroupClass τ M]
    (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [GradedModuleAction 𝒜 ℳ]
    {a : A} {i : ℕ} {k : ℤ} {m : M} (hm : m ∈ ℳ k) :
    (DirectSum.decompose ℳ (a • m) ((i : ℤ) + k) : M) = (DirectSum.decompose 𝒜 a i : A) • m := by
  classical
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul, DirectSum.decompose_sum,
      DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ (DirectSum.decompose 𝒜 a).support
    · exact DirectSum.decompose_of_mem_same ℳ (GradedModuleAction.smul_mem (SetLike.coe_mem _) hm)
    · rw [DFinsupp.notMem_support_iff.1 hi]; simp
  · exact fun _ _ hji ↦ DirectSum.decompose_of_mem_ne ℳ
      (GradedModuleAction.smul_mem (SetLike.coe_mem _) hm) (by omega)
  · intro hi; rw [DFinsupp.notMem_support_iff.1 hi]; simp

variable {M₁ M₂ M₃ : Type u} {τ₁ τ₂ τ₃ : Type*}
  [AddCommGroup M₁] [Module A M₁] [SetLike τ₁ M₁] [AddSubgroupClass τ₁ M₁]
  (ℳ₁ : ℤ → τ₁) [GradedModuleAction 𝒜 ℳ₁]
  [AddCommGroup M₂] [Module A M₂] [SetLike τ₂ M₂] [AddSubgroupClass τ₂ M₂]
  (ℳ₂ : ℤ → τ₂) [GradedModuleAction 𝒜 ℳ₂]
  [AddCommGroup M₃] [Module A M₃] [SetLike τ₃ M₃] [AddSubgroupClass τ₃ M₃]
  (ℳ₃ : ℤ → τ₃) [GradedModuleAction 𝒜 ℳ₃]

/-- If `Function.Exact φ ψ`, then the induced morphisms of associated sheaves compose to zero. -/
theorem projGradedModuleSheaf_map_comp_eq_zero
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) :
    Proj.gradedModuleSheaf.map 𝒜 ℳ₁ ℳ₂ φ hφ ≫ Proj.gradedModuleSheaf.map 𝒜 ℳ₂ ℳ₃ ψ hψ = 0 := by
  rw [← Proj.gradedModuleSheaf.map_comp]
  ext U s : 3
  refine Proj.gradedModuleSheaf.ext fun x ↦ ?_
  let p : _root_.ProjectiveSpectrum 𝒜 := x.1
  change Proj.gradedModuleSheaf.localizedMap p (ψ.comp φ) (s.1 x) = 0
  induction s.1 x using LocalizedModule.induction_on with
  | h m t =>
    rw [Proj.gradedModuleSheaf.localizedMap_mk, LinearMap.comp_apply, hex.apply_apply_eq_zero m,
      LocalizedModule.zero_mk]

/-- The short complex `M₁~ ⟶ M₂~ ⟶ M₃~` in `(Proj 𝒜).Modules`. -/
@[expose]
def projGradedModuleSheafShortComplex
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) : ShortComplex (Proj 𝒜).Modules :=
  ShortComplex.mk (Proj.gradedModuleSheaf.map 𝒜 ℳ₁ ℳ₂ φ hφ)
    (Proj.gradedModuleSheaf.map 𝒜 ℳ₂ ℳ₃ ψ hψ)
    (projGradedModuleSheaf_map_comp_eq_zero 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex)

/-- The stalk short complex `(M₁~)_x ⟶ (M₂~)_x ⟶ (M₃~)_x` in `AddCommGrpCat` at `x : Proj 𝒜`. -/
@[expose]
def projGradedModuleSheafStalkShortComplex
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) (x : Proj 𝒜) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf (Proj 𝒜)).map (Proj.gradedModuleSheaf.map 𝒜 ℳ₁ ℳ₂ φ hφ)))
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf (Proj 𝒜)).map (Proj.gradedModuleSheaf.map 𝒜 ℳ₂ ℳ₃ ψ hψ)))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp,
        projGradedModuleSheaf_map_comp_eq_zero 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex,
        Functor.map_zero, Functor.map_zero])

/-- Helper: if a fraction section `const m s` has vanishing germ at `x`, then some homogeneous
element `u ∉ x` annihilates `m`. -/
private theorem exists_homogeneous_annihilator_of_germ_const_eq_zero
    {M : Type u} {τ : Type*} [AddCommGroup M] [Module A M] [SetLike τ M] [AddSubgroupClass τ M]
    (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [GradedModuleAction 𝒜 ℳ]
    {V : (Proj 𝒜).Opens} {x : Proj 𝒜} (hxV : x ∈ V) {i : ℕ} {m : M} {s : A}
    (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (hV : V ≤ Proj.basicOpen 𝒜 s)
    (h0 : (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ V x hxV
      (Proj.gradedModuleSheaf.const m s hm hs V hV) = 0) :
    ∃ (k : ℕ) (u : A), u ∈ 𝒜 k ∧ u ∉ x.asHomogeneousIdeal ∧ u • m = 0 := by
  have h0' : (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ V x hxV
      (Proj.gradedModuleSheaf.const m s hm hs V hV) =
      (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ V x hxV 0 := by rw [map_zero]; exact h0
  obtain ⟨W, hxW, iWV, _, hWzero⟩ := (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ_eq x hxV hxV _ _ h0'
  rw [map_zero] at hWzero
  have hloc : LocalizedModule.mk m ⟨s, hV (iWV.le hxW)⟩ =
      (0 : GradedModuleSheaf.Localizations 𝒜 M x) := by
    have h1 := Proj.gradedModuleSheaf.res_const (𝒜 := 𝒜) (ℳ := ℳ) m s hm hs hV iWV
    exact (Proj.gradedModuleSheaf.const_apply m s hm hs _ ⟨x, hxW⟩).symm.trans
      ((congrArg (fun t ↦ t.1 ⟨x, hxW⟩) (h1.symm.trans hWzero)).trans
        (Proj.gradedModuleSheaf.zero_apply ⟨x, hxW⟩))
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hloc
  obtain ⟨⟨u, hu⟩, hum⟩ := hloc
  have hum' : u • m = 0 := by simpa [Submonoid.smul_def] using hum
  obtain ⟨k, hk⟩ : ∃ k, (DirectSum.decompose 𝒜 u k : A) ∉ x.asHomogeneousIdeal := by
    by_contra! H; exact hu ((x.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).2 H)
  refine ⟨k, (DirectSum.decompose 𝒜 u k : A), SetLike.coe_mem _, hk, ?_⟩
  simpa [hum'] using (coe_decompose_smul_add_right 𝒜 ℳ (a := u) (i := k) hm).symm

/-- Helper: every germ at `x` in `M~` is the germ of a fraction section `const m s`. -/
private theorem exists_germ_const {M : Type u} {τ : Type*} [AddCommGroup M] [Module A M]
    [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ) [GradedModuleAction 𝒜 ℳ]
    (x : Proj 𝒜) (z : (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.stalk x) :
    ∃ (V : (Proj 𝒜).Opens) (hxV : x ∈ V) (i : ℕ) (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ))
      (hs : s ∈ 𝒜 i) (hV : V ≤ Proj.basicOpen 𝒜 s),
      z = (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ V x hxV
        (Proj.gradedModuleSheaf.const m s hm hs V hV) := by
  obtain ⟨U, hxU, s₀, rfl⟩ := (Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.exists_germ_eq z
  obtain ⟨V, hxV, _, i, m, s, hm, hs, hV, hs₀⟩ := Proj.gradedModuleSheaf.exists_const s₀ x hxU
  exact ⟨V, hxV, i, m, s, hm, hs, hV, by rw [← hs₀, TopCat.Presheaf.germ_res_apply]⟩

private theorem stalk_map_germ_const {M N : Type u} {τM τN : Type*}
    [AddCommGroup M] [Module A M] [SetLike τM M] [AddSubgroupClass τM M]
    [AddCommGroup N] [Module A N] [SetLike τN N] [AddSubgroupClass τN N]
    (ℳ : ℤ → τM) [GradedModuleAction 𝒜 ℳ] (𝒩 : ℤ → τN) [GradedModuleAction 𝒜 𝒩]
    (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    {V : (Proj 𝒜).Opens} {x : Proj 𝒜} (hxV : x ∈ V) {i : ℕ} (m : M) (s : A)
    (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (hV : V ≤ Proj.basicOpen 𝒜 s) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf (Proj 𝒜)).map (Proj.gradedModuleSheaf.map 𝒜 ℳ 𝒩 φ hφ)))
      ((Proj.gradedModuleSheaf 𝒜 ℳ).presheaf.germ V x hxV
        (Proj.gradedModuleSheaf.const m s hm hs V hV)) =
      (Proj.gradedModuleSheaf 𝒜 𝒩).presheaf.germ V x hxV
        (Proj.gradedModuleSheaf.const (φ m) s (hφ hm) hs V hV) :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV _ _).trans
    (congrArg _ (Proj.gradedModuleSheaf.map_const φ hφ m s hm hs V hV))

/-- **Stalkwise exactness (elementwise form)**: if `Function.Exact φ ψ` for degree-preserving
`A`-linear maps between decomposed `ℤ`-graded `A`-modules, then the induced stalk maps at every
`x : Proj 𝒜` form an exact sequence of abelian groups. -/
theorem projGradedModuleSheaf_map_exact_stalk_fun
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) (x : Proj 𝒜) :
    Function.Exact
      (projGradedModuleSheafStalkShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x).f.hom
      (projGradedModuleSheafStalkShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x).g.hom := by
  intro z₂
  constructor
  · intro hz₂
    obtain ⟨V, hxV, i, m₂, s, hm₂, hs, hV, rfl⟩ := exists_germ_const 𝒜 ℳ₂ x z₂
    have hgerm_zero := (stalk_map_germ_const 𝒜 ℳ₂ ℳ₃ ψ hψ hxV m₂ s hm₂ hs hV).symm.trans hz₂
    obtain ⟨k, u_k, huk_mem, hk, huk_kill⟩ :=
      exists_homogeneous_annihilator_of_germ_const_eq_zero 𝒜 ℳ₃ hxV (hψ hm₂) hs hV hgerm_zero
    obtain ⟨m₁, hm₁_eq⟩ := (hex (u_k • m₂)).mp (by rw [map_smul, huk_kill])
    let m₁' : M₁ := (DirectSum.decompose ℳ₁ m₁ ((k + i : ℕ) : ℤ) : M₁)
    have hm₁'_mem : m₁' ∈ ℳ₁ ((k + i : ℕ) : ℤ) := SetLike.coe_mem _
    have hφ_m₁' : φ m₁' = u_k • m₂ := by
      have huk_m₂ : u_k • m₂ ∈ ℳ₂ ((k + i : ℕ) : ℤ) := by
        simpa [Nat.cast_add] using GradedModuleAction.smul_mem huk_mem hm₂
      exact (coe_decompose_map_of_mem_graded ℳ₁ ℳ₂ φ hφ m₁ ((k + i : ℕ) : ℤ)).symm.trans
        (by rw [hm₁_eq, DirectSum.decompose_of_mem_same ℳ₂ huk_m₂])
    let W' : (Proj 𝒜).Opens := V ⊓ Proj.basicOpen 𝒜 u_k
    have hxW' : x ∈ W' := ⟨hxV, hk⟩
    have hW'le : W' ≤ Proj.basicOpen 𝒜 (u_k * s) := fun y hy ↦ by
      simpa [Proj.basicOpen_mul] using And.intro hy.2 (hV hy.1)
    have huks : u_k * s ∈ 𝒜 (k + i) := SetLike.mul_mem_graded huk_mem hs
    refine ⟨(Proj.gradedModuleSheaf 𝒜 ℳ₁).presheaf.germ W' x hxW'
      (Proj.gradedModuleSheaf.const m₁' (u_k * s) hm₁'_mem huks W' hW'le), ?_⟩
    refine (stalk_map_germ_const 𝒜 ℳ₁ ℳ₂ φ hφ hxW' m₁' (u_k * s) hm₁'_mem huks hW'le).trans ?_
    rw [Proj.gradedModuleSheaf.const_ext (hφ hm₁'_mem) huks hm₂ hs hW'le (inf_le_left.trans hV)
      (by rw [hφ_m₁', ← mul_smul, mul_comm s u_k])]
    exact TopCat.Presheaf.germ_res_apply (Proj.gradedModuleSheaf 𝒜 ℳ₂).presheaf
      (homOfLE (inf_le_left : W' ≤ V)) x hxW' (Proj.gradedModuleSheaf.const m₂ s hm₂ hs V hV)
  · rintro ⟨z₁, rfl⟩
    exact ConcreteCategory.congr_hom
      (projGradedModuleSheafStalkShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x).zero z₁

/-- **Stalkwise injectivity**: if `φ : M₁ →ₗ[A] M₂` is injective and degree-preserving, then the
induced stalk map on `Proj.gradedModuleSheaf` is injective at every point `x : Proj 𝒜`. -/
theorem projGradedModuleSheaf_map_injective_stalk_fun
    [DirectSum.Decomposition ℳ₂]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (hinj : Function.Injective φ) (x : Proj 𝒜) :
    Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf (Proj 𝒜)).map
          (Proj.gradedModuleSheaf.map 𝒜 ℳ₁ ℳ₂ φ hφ))).hom := by
  rw [injective_iff_map_eq_zero]
  intro z₁ hz₁
  obtain ⟨V, hxV, i, m₁, s, hm₁, hs, hV, rfl⟩ := exists_germ_const 𝒜 ℳ₁ x z₁
  have hgerm_zero := (stalk_map_germ_const 𝒜 ℳ₁ ℳ₂ φ hφ hxV m₁ s hm₁ hs hV).symm.trans hz₁
  obtain ⟨_, u_k, _, hk, huk_kill⟩ :=
    exists_homogeneous_annihilator_of_germ_const_eq_zero 𝒜 ℳ₂ hxV (hφ hm₁) hs hV hgerm_zero
  have hm₁_kill : u_k • m₁ = 0 := hinj (by rw [map_smul, huk_kill, map_zero])
  let W' : (Proj 𝒜).Opens := V ⊓ Proj.basicOpen 𝒜 u_k
  have hWzero : (Proj.gradedModuleSheaf 𝒜 ℳ₁).presheaf.map (homOfLE (inf_le_left : W' ≤ V)).op
      (Proj.gradedModuleSheaf.const m₁ s hm₁ hs V hV) = 0 := by
    refine Proj.gradedModuleSheaf.ext fun y ↦ ?_
    change LocalizedModule.mk m₁ ⟨s, hV y.2.1⟩ = 0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨⟨u_k, y.2.2⟩, by simp [Submonoid.smul_def, hm₁_kill]⟩
  rw [← TopCat.Presheaf.germ_res_apply (Proj.gradedModuleSheaf 𝒜 ℳ₁).presheaf
    (homOfLE (inf_le_left : W' ≤ V)) x ⟨hxV, hk⟩, hWzero, map_zero]; rfl

/-- **Stalkwise surjectivity**: if `ψ : M₂ →ₗ[A] M₃` is surjective and degree-preserving between
decomposed `ℤ`-graded `A`-modules, then the induced stalk map on `Proj.gradedModuleSheaf` is
surjective at every point `x : Proj 𝒜`. -/
theorem projGradedModuleSheaf_map_surjective_stalk_fun
    [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hsurj : Function.Surjective ψ) (x : Proj 𝒜) :
    Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf (Proj 𝒜)).map
          (Proj.gradedModuleSheaf.map 𝒜 ℳ₂ ℳ₃ ψ hψ))).hom := by
  intro z₃
  obtain ⟨V, hxV, i, m₃, s, hm₃, hs, hV, rfl⟩ := exists_germ_const 𝒜 ℳ₃ x z₃
  obtain ⟨m₂, hm₂⟩ := hsurj m₃
  let m₂' : M₂ := (DirectSum.decompose ℳ₂ m₂ (i : ℤ) : M₂)
  have hm₂'_mem : m₂' ∈ ℳ₂ (i : ℤ) := SetLike.coe_mem _
  have hψ_m₂' : ψ m₂' = m₃ :=
    (coe_decompose_map_of_mem_graded ℳ₂ ℳ₃ ψ hψ m₂ (i : ℤ)).symm.trans
      (by rw [hm₂, DirectSum.decompose_of_mem_same ℳ₃ hm₃])
  refine ⟨(Proj.gradedModuleSheaf 𝒜 ℳ₂).presheaf.germ V x hxV
    (Proj.gradedModuleSheaf.const m₂' s hm₂'_mem hs V hV), ?_⟩
  refine (stalk_map_germ_const 𝒜 ℳ₂ ℳ₃ ψ hψ hxV m₂' s hm₂'_mem hs hV).trans ?_
  rw [Proj.gradedModuleSheaf.const_ext (hψ hm₂'_mem) hs hm₃ hs hV hV (by rw [hψ_m₂'])]

/-- **Stalkwise exactness of `Proj.gradedModuleSheaf.map`**: the stalk short complex
`(M₁~)_x ⟶ (M₂~)_x ⟶ (M₃~)_x` in `AddCommGrpCat` is exact at every `x : Proj 𝒜`. -/
theorem projGradedModuleSheaf_map_exact_stalk
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) (x : Proj 𝒜) :
    (projGradedModuleSheafStalkShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x).Exact :=
  (ShortComplex.ab_exact_iff_function_exact _).2
    (projGradedModuleSheaf_map_exact_stalk_fun 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x)

/-- **Stalkwise short exactness of `Proj.gradedModuleSheaf.map`**: if `0 → M₁ → M₂ → M₃ → 0` is a
short exact sequence of decomposed `ℤ`-graded `A`-modules, then the stalk complex at every
`x : Proj 𝒜` is `ShortComplex.ShortExact`. -/
theorem projGradedModuleSheaf_map_shortExact_stalk
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) (hinj : Function.Injective φ) (hsurj : Function.Surjective ψ)
    (x : Proj 𝒜) :
    (projGradedModuleSheafStalkShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x).ShortExact where
  exact := projGradedModuleSheaf_map_exact_stalk 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x
  mono_f := (AddCommGrpCat.mono_iff_injective _).2
    (projGradedModuleSheaf_map_injective_stalk_fun 𝒜 ℳ₁ ℳ₂ φ hφ hinj x)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).2
    (projGradedModuleSheaf_map_surjective_stalk_fun 𝒜 ℳ₂ ℳ₃ ψ hψ hsurj x)

/-- **Sheaf-level exactness of `Proj.gradedModuleSheaf.map`**: the associated short complex
`M₁~ ⟶ M₂~ ⟶ M₃~` is exact in `(Proj 𝒜).Modules`. -/
theorem projGradedModuleSheaf_map_exact
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) :
    (projGradedModuleSheafShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex).Exact := by
  let S := projGradedModuleSheafShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex
  let F := Scheme.Modules.toSheaf (Proj 𝒜)
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  have hSF : (S.map F).Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u})
      (X := (Proj 𝒜).toTopCat) (S.map F)).2 fun x ↦
        projGradedModuleSheaf_map_exact_stalk 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex x
  have hzero : IsZero (F.obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).1 hSF).of_iso (ShortComplex.mapHomologyIso S F).symm
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact F.map_injective (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]; exact hzero.eq_of_src _ _)

/-- **Sheaf-level short exactness of `Proj.gradedModuleSheaf.map`**: a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of decomposed `ℤ`-graded `A`-modules induces a short exact sequence
`0 → M₁~ → M₂~ → M₃~ → 0` in `(Proj 𝒜).Modules`. -/
theorem projGradedModuleSheaf_map_shortExact
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    (φ : M₁ →ₗ[A] M₂) (hφ : ∀ ⦃k : ℤ⦄ {m : M₁}, m ∈ ℳ₁ k → φ m ∈ ℳ₂ k)
    (ψ : M₂ →ₗ[A] M₃) (hψ : ∀ ⦃k : ℤ⦄ {m : M₂}, m ∈ ℳ₂ k → ψ m ∈ ℳ₃ k)
    (hex : Function.Exact φ ψ) (hinj : Function.Injective φ) (hsurj : Function.Surjective ψ) :
    (projGradedModuleSheafShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex).ShortExact := by
  let S := projGradedModuleSheafShortComplex 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex
  let F := Scheme.Modules.toSheaf (Proj 𝒜)
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} (Proj 𝒜)
  have hmono : Mono S.f := F.mono_of_mono_map <|
    Abelian.mono_of_kernel_ι_eq_zero _ <|
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (kernel (F.map S.f))).2 fun x ↦
        have : Mono ((G ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (F.map S.f)) :=
          (AddCommGrpCat.mono_iff_injective _).2
            (projGradedModuleSheaf_map_injective_stalk_fun 𝒜 ℳ₁ ℳ₂ φ hφ hinj x)
        (Limits.isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ _)).eq_of_src _ _
  have hepi : Epi S.g := F.epi_of_epi_map <|
    Abelian.epi_of_cokernel_π_eq_zero _ <|
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (cokernel (F.map S.g))).2 fun x ↦
        have : Epi ((G ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (F.map S.g)) :=
          (AddCommGrpCat.epi_iff_surjective _).2
            (projGradedModuleSheaf_map_surjective_stalk_fun 𝒜 ℳ₂ ℳ₃ ψ hψ hsurj x)
        (Limits.isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso _ _)).eq_of_tgt _ _
  exact ⟨projGradedModuleSheaf_map_exact 𝒜 ℳ₁ ℳ₂ ℳ₃ φ hφ ψ hψ hex⟩

end Exactness

/-! ### Section 4: Pullback and Functoriality of `Proj.gradedModuleSheaf` -/

section Pullback

variable {A B C σ τ ψ : Type u}
  [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  [CommRing C] [SetLike ψ C] [AddSubgroupClass ψ C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ψ}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)
  {M N P : Type u} {τM τN τP : Type*}
  [AddCommGroup M] [Module A M] [SetLike τM M] [AddSubgroupClass τM M]
  [AddCommGroup N] [Module B N] [SetLike τN N] [AddSubgroupClass τN N]
  [AddCommGroup P] [Module C P] [SetLike τP P] [AddSubgroupClass τP P]

/-- Additive localization map `M_{f⁻¹ y} →+ N_y` induced by a graded ring homomorphism `f` and an
`f`-semilinear map `g : M →ₛₗ[f.toRingHom] N` at a point `y : ProjectiveSpectrum ℬ`. -/
@[expose]
def gradedModuleSheafLocalizedComap (g : M →ₛₗ[f.toRingHom] N)
    (y : _root_.ProjectiveSpectrum ℬ) :
    GradedModuleSheaf.Localizations 𝒜 M (ProjectiveSpectrum.comap f hf y) →+
      GradedModuleSheaf.Localizations ℬ N y where
  toFun z := z.liftOn (fun p ↦ LocalizedModule.mk (g p.1)
      (⟨f p.2.1, p.2.2⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl)) fun p q hpq ↦ by
    obtain ⟨u, hu⟩ := hpq
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨f u.1, u.2⟩, ?_⟩
    have hgu := congrArg g hu
    simpa [Submonoid.smul_def, map_smulₛₗ] using hgu
  map_zero' := by
    rw [← LocalizedModule.zero_mk
        (1 : (ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal.primeCompl),
      LocalizedModule.liftOn_mk, map_zero, LocalizedModule.zero_mk]
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h m₁ s₁ =>
      induction z₂ using LocalizedModule.induction_on with
      | h m₂ s₂ =>
        rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
          LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk, map_add,
          Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
          g.map_smulₛₗ, g.map_smulₛₗ]
        congr 1
        exact Subtype.ext (map_mul f s₁.1 s₂.1)

/-- `gradedModuleSheafLocalizedComap` sends `m / s` to `g m / f s`. -/
@[simp]
theorem gradedModuleSheafLocalizedComap_mk (g : M →ₛₗ[f.toRingHom] N)
    (y : _root_.ProjectiveSpectrum ℬ) (m : M)
    (s : (ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal.primeCompl) :
    gradedModuleSheafLocalizedComap f hf g y (LocalizedModule.mk m s) =
      LocalizedModule.mk (g m) (⟨f s.1, s.2⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl) := rfl

/-- `gradedModuleSheafLocalizedComap` is semilinear over `A_{f⁻¹ y} →+* B_y`. -/
theorem gradedModuleSheafLocalizedComap_smul (g : M →ₛₗ[f.toRingHom] N)
    (y : _root_.ProjectiveSpectrum ℬ)
    (r : Localization.AtPrime (ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal)
    (z : GradedModuleSheaf.Localizations 𝒜 M (ProjectiveSpectrum.comap f hf y)) :
    gradedModuleSheafLocalizedComap f hf g y (r • z) =
      Localization.localRingHom (ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal
        y.asHomogeneousIdeal.toIdeal f rfl r • gradedModuleSheafLocalizedComap f hf g y z := by
  induction r using Localization.induction_on with
  | H a =>
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [LocalizedModule.mk_smul_mk, gradedModuleSheafLocalizedComap_mk,
        gradedModuleSheafLocalizedComap_mk,
        Localization.localRingHom_mk
          (I := (ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal)
          y.asHomogeneousIdeal.toIdeal f rfl a.1 a.2,
        LocalizedModule.mk_smul_mk, g.map_smulₛₗ]
      exact congrArg (LocalizedModule.mk _) (Subtype.ext (map_mul f a.2.1 s.1))

/-- Dependent-function pullback of sections of `M~` along `Proj.map f hf`. -/
@[expose]
def gradedModuleSheafComapFun (g : M →ₛₗ[f.toRingHom] N)
    {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)} {V : Opens (_root_.ProjectiveSpectrum.top ℬ)}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : ∀ x : U, GradedModuleSheaf.Localizations 𝒜 M x.1) (y : V) :
    GradedModuleSheaf.Localizations ℬ N y.1 :=
  gradedModuleSheafLocalizedComap f hf g y.1 (s ⟨ProjectiveSpectrum.comap f hf y.1, hUV y.2⟩)

omit [AddSubgroupClass τM M] [AddSubgroupClass τN N] in
/-- Pulling back a local fraction of `ℳ` along `(f, g)` yields a local fraction of `𝒩`. -/
theorem isLocallyFraction_gradedModuleSheafComapFun (ℳ : ℤ → τM) (𝒩 : ℤ → τN)
    (g : M →ₛₗ[f.toRingHom] N) (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)} {V : Opens (_root_.ProjectiveSpectrum.top ℬ)}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    {s : ∀ x : U, GradedModuleSheaf.Localizations 𝒜 M x.1}
    (hs : (GradedModuleSheaf.isLocallyFraction 𝒜 ℳ).pred s) :
    (GradedModuleSheaf.isLocallyFraction ℬ 𝒩).pred (gradedModuleSheafComapFun f hf g hUV s) := by
  rintro ⟨y, hyV⟩
  obtain ⟨W, hyW, _, i, m, t, ht, w⟩ := hs ⟨ProjectiveSpectrum.comap f hf y, hUV hyV⟩
  refine ⟨W.comap (ProjectiveSpectrum.comap f hf) ⊓ V, ⟨hyW, hyV⟩, homOfLE inf_le_right, i,
    ⟨g m.1, hg m.2⟩, ⟨f t.1, Graded.map_mem f t.2⟩,
    fun z ↦ ht ⟨ProjectiveSpectrum.comap f hf z.1, z.2.1⟩, fun z ↦
      (congrArg (gradedModuleSheafLocalizedComap f hf g z.1) (w ⟨_, z.2.1⟩)).trans
        (gradedModuleSheafLocalizedComap_mk f hf g z.1 m.1 _)⟩

variable (ℳ : ℤ → τM) [GradedModuleAction 𝒜 ℳ] (𝒩 : ℤ → τN) [GradedModuleAction ℬ 𝒩]

/-- Additive pullback map on sections `Γ(M~, U) →+ Γ(N~, V)` for `V ⊆ (Proj.map f hf)⁻¹ U`. -/
@[expose]
def gradedModuleSheafComap (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1) :
    Γ(Proj.gradedModuleSheaf 𝒜 ℳ, U) →+ Γ(Proj.gradedModuleSheaf ℬ 𝒩, V) where
  toFun s := ⟨gradedModuleSheafComapFun f hf g hUV s.1,
    isLocallyFraction_gradedModuleSheafComapFun f hf ℳ 𝒩 g hg hUV s.2⟩
  map_zero' := Proj.gradedModuleSheaf.ext fun _ ↦ map_zero _
  map_add' _ _ := Proj.gradedModuleSheaf.ext fun _ ↦ map_add _ _ _

/-- Pointwise evaluation of `gradedModuleSheafComap`. -/
@[simp]
theorem gradedModuleSheafComap_apply (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : Γ(Proj.gradedModuleSheaf 𝒜 ℳ, U)) (y : V) :
    (gradedModuleSheafComap f hf ℳ 𝒩 g hg hUV s).1 y =
      gradedModuleSheafLocalizedComap f hf g y.1
        (s.1 (⟨ProjectiveSpectrum.comap f hf y.1, hUV y.2⟩ : U)) := rfl

/-- `gradedModuleSheafComap` is semilinear over `(Proj.map f hf).appLE U V hUV`. -/
theorem gradedModuleSheafComap_smul (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (a : Γ(Proj 𝒜, U)) (s : Γ(Proj.gradedModuleSheaf 𝒜 ℳ, U)) :
    gradedModuleSheafComap f hf ℳ 𝒩 g hg hUV (a • s) =
      (Proj.map f hf).appLE U V hUV a • gradedModuleSheafComap f hf ℳ 𝒩 g hg hUV s := by
  refine Proj.gradedModuleSheaf.ext fun y ↦ ?_
  let q : _root_.ProjectiveSpectrum ℬ := y.1
  have hsmul := gradedModuleSheafLocalizedComap_smul f hf g q
    (a.1 ⟨ProjectiveSpectrum.comap f hf q, hUV y.2⟩).val
    (s.1 ⟨ProjectiveSpectrum.comap f hf q, hUV y.2⟩)
  exact hsmul.trans (congrArg (· • _)
    (HomogeneousLocalization.val_localRingHom
      (a.1 ⟨ProjectiveSpectrum.comap f hf q, hUV y.2⟩)).symm)

/-- `gradedModuleSheafComap` sends `const m s` to `const (g m) (f s)`. -/
@[simp]
theorem gradedModuleSheafComap_const (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ Proj.basicOpen 𝒜 s) :
    gradedModuleSheafComap f hf ℳ 𝒩 g hg hUV (Proj.gradedModuleSheaf.const m s hm hs U hU) =
      Proj.gradedModuleSheaf.const (g m) (f s) (hg hm) (Graded.map_mem f hs) V
        (hUV.trans fun _ hy ↦ hU hy) :=
  Proj.gradedModuleSheaf.ext fun y ↦ gradedModuleSheafLocalizedComap_mk f hf g y.1 m _

/-- Pushforward comparison morphism `M~ ⟶ (Proj.map f hf)_* N~` in `(Proj 𝒜).Modules`. -/
@[expose]
def gradedModuleSheafPushforwardMap (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k) :
    Proj.gradedModuleSheaf 𝒜 ℳ ⟶
      (Scheme.Modules.pushforward (Proj.map f hf)).obj (Proj.gradedModuleSheaf ℬ 𝒩) where
  val :=
    { app U := ModuleCat.ofHom
        (X := (Proj.gradedModuleSheaf 𝒜 ℳ).val.obj U)
        (Y := ((Scheme.Modules.pushforward (Proj.map f hf)).obj
          (Proj.gradedModuleSheaf ℬ 𝒩)).val.obj U)
        { toFun := gradedModuleSheafComap f hf ℳ 𝒩 g hg (U := U.unop) Set.Subset.rfl
          map_add' := map_add _
          map_smul' := gradedModuleSheafComap_smul f hf ℳ 𝒩 g hg Set.Subset.rfl }
      naturality _ := rfl }

/-- On sections over `U`, `gradedModuleSheafPushforwardMap` acts via `gradedModuleSheafComap`. -/
@[simp]
theorem gradedModuleSheafPushforwardMap_app (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k) (U : (Proj 𝒜).Opens) :
    Scheme.Modules.Hom.app (gradedModuleSheafPushforwardMap f hf ℳ 𝒩 g hg) U =
      AddCommGrpCat.ofHom (gradedModuleSheafComap f hf ℳ 𝒩 g hg (U := U) Set.Subset.rfl) := rfl

/-- **Pullback comparison morphism** `(Proj.map f hf)^* M~ ⟶ N~` adjoint to
`gradedModuleSheafPushforwardMap`. -/
@[expose]
def projGradedModuleSheafPullbackMap (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k) :
    (Scheme.Modules.pullback (Proj.map f hf)).obj (Proj.gradedModuleSheaf 𝒜 ℳ) ⟶
      Proj.gradedModuleSheaf ℬ 𝒩 :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map f hf)).homEquiv _ _).symm
    (gradedModuleSheafPushforwardMap f hf ℳ 𝒩 g hg)

/-- Evaluating `projGradedModuleSheafPullbackMap` on a pulled-back section `pullbackSections`
recovers `gradedModuleSheafComap`. -/
@[simp]
theorem projGradedModuleSheafPullbackMap_app_pullbackSections (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.gradedModuleSheaf 𝒜 ℳ, U)) :
    (projGradedModuleSheafPullbackMap f hf ℳ 𝒩 g hg).app (Proj.map f hf ⁻¹ᵁ U)
        ((Proj.map f hf).pullbackSections (Proj.gradedModuleSheaf 𝒜 ℳ) U s) =
      gradedModuleSheafComap f hf ℳ 𝒩 g hg (U := U) Set.Subset.rfl s := by
  have hadj : (Scheme.Modules.pullbackPushforwardAdjunction (Proj.map f hf)).unit.app _ ≫
      (Scheme.Modules.pushforward (Proj.map f hf)).map
        (projGradedModuleSheafPullbackMap f hf ℳ 𝒩 g hg) =
      gradedModuleSheafPushforwardMap f hf ℳ 𝒩 g hg :=
    ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map f hf)).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hs := congr(Scheme.Modules.Hom.app $hadj U s)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    gradedModuleSheafPushforwardMap_app] at hs
  rw [Scheme.Hom.pullbackSections_apply]; exact hs

/-- **Pullback of fraction sections**: the adjoint pullback morphism
`projGradedModuleSheafPullbackMap : (Proj.map f hf)^* M~ ⟶ N~` sends the pullback of a fraction
section `const m s` over `U ≤ D₊(s)` to `const (g m) (f s)` over `(Proj.map f hf)⁻¹ U`. -/
theorem projGradedModuleSheaf_const_pullback (g : M →ₛₗ[f.toRingHom] N)
    (hg : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g m ∈ 𝒩 k)
    {U : (Proj 𝒜).Opens} {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ Proj.basicOpen 𝒜 s) :
    (projGradedModuleSheafPullbackMap f hf ℳ 𝒩 g hg).app (Proj.map f hf ⁻¹ᵁ U)
        ((Proj.map f hf).pullbackSections (Proj.gradedModuleSheaf 𝒜 ℳ) U
          (Proj.gradedModuleSheaf.const m s hm hs U hU)) =
      Proj.gradedModuleSheaf.const (g m) (f s) (hg hm) (Graded.map_mem f hs)
        (Proj.map f hf ⁻¹ᵁ U) (fun _ hy ↦ hU hy) :=
  (projGradedModuleSheafPullbackMap_app_pullbackSections f hf ℳ 𝒩 g hg U _).trans
    (gradedModuleSheafComap_const f hf ℳ 𝒩 g hg Set.Subset.rfl m s hm hs hU)

private theorem gradedModuleSheafLocalizedComap_id (y : _root_.ProjectiveSpectrum 𝒜)
    (v : GradedModuleSheaf.Localizations 𝒜 M
      (ProjectiveSpectrum.comap (GradedRingHom.id 𝒜) (by simp) y)) :
    gradedModuleSheafLocalizedComap (GradedRingHom.id 𝒜) (by simp)
      ({ toFun := id, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
        M →ₛₗ[(GradedRingHom.id 𝒜).toRingHom] M) y v = v := by
  induction v using LocalizedModule.induction_on with | h _ _ => rfl

private theorem gradedModuleSheafLocalizedComap_comp (f₂ : ℬ →+*ᵍ 𝒞) (hf₂ : 𝒞₊ ≤ ℬ₊.map f₂)
    (g₁ : M →ₛₗ[f.toRingHom] N) (g₂ : N →ₛₗ[f₂.toRingHom] P) (z : _root_.ProjectiveSpectrum 𝒞)
    (v : GradedModuleSheaf.Localizations 𝒜 M
      (ProjectiveSpectrum.comap (f₂.comp f) (irrelevant_le_map_comp hf hf₂) z)) :
    gradedModuleSheafLocalizedComap (f₂.comp f) (irrelevant_le_map_comp hf hf₂)
      ({ toFun m := g₂ (g₁ m)
         map_add' x y := by rw [map_add, map_add]
         map_smul' r m := by rw [map_smulₛₗ, map_smulₛₗ]; rfl } :
        M →ₛₗ[(f₂.comp f).toRingHom] P) z v =
      gradedModuleSheafLocalizedComap f₂ hf₂ g₂ z
        (gradedModuleSheafLocalizedComap f hf g₁ (ProjectiveSpectrum.comap f₂ hf₂ z) v) := by
  induction v using LocalizedModule.induction_on with | h _ _ => rfl

private theorem pullback_id_eq_of_pushforward {X : Scheme.{u}} {π : X ⟶ X} (h : π = 𝟙 X)
    {M : X.Modules} (u : (Scheme.Modules.pullback π).obj M ⟶ M)
    (hpush : ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv M M u) ≫
        (Scheme.Modules.pushforwardCongr h).hom.app M =
      (Scheme.Modules.pushforwardId X).inv.app M) :
    u = (Scheme.Modules.pullbackCongr h).hom.app M ≫ (Scheme.Modules.pullbackId X).hom.app M := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv M M).injective ?_
  conv_rhs =>
    rw [Adjunction.homEquiv_unit, ← CategoryTheory.unit_conjugateEquiv Adjunction.id,
      Scheme.Modules.conjugateEquiv_pullbackId_hom]
  change _ = (Scheme.Modules.pushforwardId X).inv.app M
  rw [← hpush]
  ext U s : 3
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem pullback_comp_eq_of_pushforward {X Y Z : Scheme.{u}}
    {π₁ : Z ⟶ Y} {π₂ : Y ⟶ X} {π₁₂ : Z ⟶ X} (h : π₁₂ = π₁ ≫ π₂)
    {M : X.Modules} {N : Y.Modules} {P : Z.Modules}
    (u₁₂ : (Scheme.Modules.pullback π₁₂).obj M ⟶ P)
    (u₁ : (Scheme.Modules.pullback π₂).obj M ⟶ N)
    (u₂ : (Scheme.Modules.pullback π₁).obj N ⟶ P)
    (hpush : ((Scheme.Modules.pullbackPushforwardAdjunction π₁₂).homEquiv M P u₁₂) ≫
        (Scheme.Modules.pushforwardCongr h).hom.app P =
      ((Scheme.Modules.pullbackPushforwardAdjunction π₂).homEquiv M N u₁) ≫
        (Scheme.Modules.pushforward π₂).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π₁).homEquiv N P u₂) ≫
        (Scheme.Modules.pushforwardComp π₁ π₂).hom.app P) :
    u₁₂ = (Scheme.Modules.pullbackCongr h).hom.app M ≫
      (Scheme.Modules.pullbackComp π₁ π₂).inv.app M ≫
      (Scheme.Modules.pullback π₁).map u₁ ≫ u₂ := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction (π₁ ≫ π₂)).homEquiv M P).injective ?_
  conv_rhs =>
    rw [← Adjunction.homEquiv_conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction π₂).comp
          (Scheme.Modules.pullbackPushforwardAdjunction π₁)),
      Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_homEquiv, Equiv.trans_apply,
      Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rw [Category.assoc, ← hpush]
  ext U s : 3
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Identity functoriality** of `projGradedModuleSheafPullbackMap`: for `GradedRingHom.id 𝒜`
and the identity semilinear map on `M`, `projGradedModuleSheafPullbackMap` coincides with the
canonical identity identification of `Scheme.Modules.pullback`. -/
theorem projGradedModuleSheaf_pullback_id :
    projGradedModuleSheafPullbackMap (GradedRingHom.id 𝒜) (by simp) ℳ ℳ
        ({ toFun := id, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
          M →ₛₗ[(GradedRingHom.id 𝒜).toRingHom] M)
        (fun _ _ hm ↦ hm) =
      (Scheme.Modules.pullbackCongr (Proj.map_id (𝒜 := 𝒜))).hom.app
          (Proj.gradedModuleSheaf 𝒜 ℳ) ≫
        (Scheme.Modules.pullbackId (Proj 𝒜)).hom.app (Proj.gradedModuleSheaf 𝒜 ℳ) := by
  refine pullback_id_eq_of_pushforward (Proj.map_id (𝒜 := 𝒜)) _ ?_
  dsimp only [projGradedModuleSheafPullbackMap]
  rw [Equiv.apply_symm_apply]
  ext U s : 3
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  exact Proj.gradedModuleSheaf.ext fun y ↦
    gradedModuleSheafLocalizedComap_id y.1 (s.1 ⟨y.1, y.2⟩)

/-- **Composition functoriality** of `projGradedModuleSheafPullbackMap`: pullback along a
composite `(f₂.comp f, g₂ ∘ g₁)` agrees with iterated pullback along `(f, g₁)` and `(f₂, g₂)`. -/
theorem projGradedModuleSheaf_pullback_comp
    (f₂ : ℬ →+*ᵍ 𝒞) (hf₂ : 𝒞₊ ≤ ℬ₊.map f₂)
    (𝒢 : ℤ → τP) [GradedModuleAction 𝒞 𝒢]
    (g₁ : M →ₛₗ[f.toRingHom] N) (hg₁ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → g₁ m ∈ 𝒩 k)
    (g₂ : N →ₛₗ[f₂.toRingHom] P) (hg₂ : ∀ ⦃k : ℤ⦄ {n : N}, n ∈ 𝒩 k → g₂ n ∈ 𝒢 k) :
    projGradedModuleSheafPullbackMap (f₂.comp f) (irrelevant_le_map_comp hf hf₂) ℳ 𝒢
        ({ toFun m := g₂ (g₁ m)
           map_add' x y := by rw [map_add, map_add]
           map_smul' r m := by rw [map_smulₛₗ, map_smulₛₗ]; rfl } :
          M →ₛₗ[(f₂.comp f).toRingHom] P)
        (fun _ _ hm ↦ hg₂ (hg₁ hm)) =
      (Scheme.Modules.pullbackCongr
          (Proj.map_comp (f := f) (g := f₂) (hf := hf) (hg := hf₂))).hom.app
          (Proj.gradedModuleSheaf 𝒜 ℳ) ≫
        (Scheme.Modules.pullbackComp (Proj.map f₂ hf₂) (Proj.map f hf)).inv.app
          (Proj.gradedModuleSheaf 𝒜 ℳ) ≫
        (Scheme.Modules.pullback (Proj.map f₂ hf₂)).map
          (projGradedModuleSheafPullbackMap f hf ℳ 𝒩 g₁ hg₁) ≫
        projGradedModuleSheafPullbackMap f₂ hf₂ 𝒩 𝒢 g₂ hg₂ := by
  refine pullback_comp_eq_of_pushforward
    (Proj.map_comp (f := f) (g := f₂) (hf := hf) (hg := hf₂)) _ _ _ ?_
  dsimp only [projGradedModuleSheafPullbackMap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext U s : 3
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardComp_hom_app_app,
    AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  exact Proj.gradedModuleSheaf.ext fun z ↦
    gradedModuleSheafLocalizedComap_comp f hf f₂ hf₂ g₁ g₂ z.1
      (s.1 ⟨ProjectiveSpectrum.comap (f₂.comp f) (irrelevant_le_map_comp hf hf₂) z.1, z.2⟩)

end Pullback

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

open MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Non-vacuity witness on the affine base `Spec ℚ`: the graded symmetric algebra of the structure
sheaf on `Spec ℚ` satisfies both `gradedQuasicoherentDegreeZeroSubalgebra` and
`gradedSectionsEquiv_affineProj_compat`. -/
private theorem witness_gradedQuasicoherent_affineProj_specRat :
    ∃ (A : GradedQuasicoherentAlgebra (Spec (.of ℚ))),
      (A.obj.relativeProjIsoProj.hom ≫ Proj.toSpecZero (A.obj.gradedSectionsGrading ⊤) ≫
          Spec.map (CommRingCat.ofHom (A.obj.degreeZeroSectionsAlgEquiv ⊤).toRingHom) ≫
          A.obj.degreeZeroAlgebra.relativeSpecIsoSpec.inv ≫
          A.obj.degreeZeroAlgebra.relativeSpecToBase =
        A.obj.relativeProjToBase) ∧
      (gradedQuasicoherentDegreeZeroSubalgebra A ⊤ (1 : Γ(A.obj.degreeZeroAlgebra.X, ⊤)) :
          ⨁ n, Γ(A.obj.X n, ⊤)) =
        DirectSum.of (fun n ↦ Γ(A.obj.X n, ⊤)) 0 (1 : Γ(A.obj.degreeZeroAlgebra.X, ⊤)) := by
  let A : GradedQuasicoherentAlgebra (Spec (.of ℚ)) :=
    (gradedSymmetricAlgebra (Spec (.of ℚ))).obj (𝟙_ (QuasicoherentSheaf (Spec (.of ℚ))))
  exact ⟨A, (gradedSectionsEquiv_affineProj_compat A).1, rfl⟩

/-- Product `ℤ`-grading on `M × M` induced by a `ℤ`-grading `ℳ` on `M`. -/
@[expose]
def prodIntGrading {M : Type*} {τ : Type*} [AddCommGroup M] [SetLike τ M]
    [AddSubgroupClass τ M] (ℳ : ℤ → τ) : ℤ → AddSubgroup (M × M) := fun k ↦
  { carrier := {p | p.1 ∈ ℳ k ∧ p.2 ∈ ℳ k}
    zero_mem' := ⟨zero_mem _, zero_mem _⟩
    add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    neg_mem' ha := ⟨neg_mem ha.1, neg_mem ha.2⟩ }

/-- Compatibility of `prodIntGrading` with the graded ring action. -/
instance instGradedModuleActionProdIntGrading {A M σ τ : Type*} [Ring A]
    [SetLike σ A] (𝒜 : ℕ → σ) [AddCommGroup M] [Module A M]
    [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ) [GradedModuleAction 𝒜 ℳ] :
    GradedModuleAction 𝒜 (prodIntGrading ℳ) where
  smul_mem {_ _ _ _} ha hm :=
    ⟨GradedModuleAction.smul_mem ha hm.1, GradedModuleAction.smul_mem ha hm.2⟩

/-- Direct-sum decomposition of `prodIntGrading` from a decomposition of `ℳ`. -/
instance instDecompositionProdIntGrading {M : Type*} {τ : Type*} [AddCommGroup M]
    [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] :
    DirectSum.Decomposition (prodIntGrading ℳ) :=
  let inl (k : ℤ) : ℳ k →+ prodIntGrading ℳ k :=
    { toFun x := ⟨(x.1, 0), x.2, zero_mem _⟩
      map_zero' := Subtype.ext (Prod.ext rfl rfl)
      map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero (0 : M)).symm) }
  let inr (k : ℤ) : ℳ k →+ prodIntGrading ℳ k :=
    { toFun y := ⟨(0, y.1), zero_mem _, y.2⟩
      map_zero' := Subtype.ext (Prod.ext rfl rfl)
      map_add' _ _ := Subtype.ext (Prod.ext (add_zero (0 : M)).symm rfl) }
  { decompose' p :=
      DirectSum.map inl (DirectSum.decompose ℳ p.1) + DirectSum.map inr (DirectSum.decompose ℳ p.2)
    left_inv p := by
      have h₁ : ∀ d, DirectSum.coeAddMonoidHom (prodIntGrading ℳ) (DirectSum.map inl d) =
          (DirectSum.coeAddMonoidHom ℳ d, (0 : M)) := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp; rfl
        | of _ _ =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
        | add _ _ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]; exact Prod.ext rfl (add_zero (0 : M))
      have h₂ : ∀ d, DirectSum.coeAddMonoidHom (prodIntGrading ℳ) (DirectSum.map inr d) =
          ((0 : M), DirectSum.coeAddMonoidHom ℳ d) := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp; rfl
        | of _ _ =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
        | add _ _ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]; exact Prod.ext (add_zero (0 : M)) rfl
      have hl1 : DirectSum.coeAddMonoidHom ℳ (DirectSum.decompose ℳ p.1) = p.1 :=
        (DirectSum.decompose ℳ).symm_apply_apply p.1
      have hl2 : DirectSum.coeAddMonoidHom ℳ (DirectSum.decompose ℳ p.2) = p.2 :=
        (DirectSum.decompose ℳ).symm_apply_apply p.2
      rw [map_add, h₁, h₂, hl1, hl2]; exact Prod.ext (add_zero p.1) (zero_add p.2)
    right_inv d := by
      induction d using DirectSum.induction_on with
      | zero => dsimp only; simp
      | of k z =>
        dsimp only
        rw [DirectSum.coeAddMonoidHom_of, DirectSum.decompose_of_mem ℳ z.2.1,
          DirectSum.decompose_of_mem ℳ z.2.2, DirectSum.map_of, DirectSum.map_of, ← map_add]
        exact congrArg (DirectSum.of _ k) (Subtype.ext (Prod.ext (add_zero z.1.1) (zero_add z.1.2)))
      | add _ _ h₁ h₂ =>
        dsimp only at h₁ h₂ ⊢
        rw [map_add, Prod.fst_add, Prod.snd_add, DirectSum.decompose_add, DirectSum.decompose_add,
          map_add, map_add, add_add_add_comm, h₁, h₂] }

/-- Direct-sum decomposition of `natToIntGrading 𝒜` from an `ℕ`-graded decomposition of `𝒜`. -/
@[instance_reducible]
private def decompositionNatToIntGrading {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (natToIntGrading 𝒜) :=
  let lift (n : ℕ) : 𝒜 n →+ ⨁ k : ℤ, natToIntGrading 𝒜 k :=
    { toFun x := DirectSum.of (fun k : ℤ ↦ natToIntGrading 𝒜 k) (n : ℤ)
        ⟨x.1, (mem_natToIntGrading_natCast 𝒜 n x.1).2 x.2⟩
      map_zero' := (congrArg (DirectSum.of _ (n : ℤ)) (Subtype.ext rfl)).trans (map_zero _)
      map_add' _ _ := by rw [← map_add]; rfl }
  { decompose' a := DirectSum.toAddMonoid lift (DirectSum.decompose 𝒜 a)
    left_inv a := by
      have hsum : ∀ d, DirectSum.coeAddMonoidHom (natToIntGrading 𝒜) (DirectSum.toAddMonoid lift d)
          = DirectSum.coeAddMonoidHom 𝒜 d := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of n x =>
          rw [DirectSum.toAddMonoid_of, DirectSum.coeAddMonoidHom_of]
          exact DirectSum.coeAddMonoidHom_of (natToIntGrading 𝒜) (n : ℤ) _
        | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      rw [hsum]; exact (DirectSum.decompose 𝒜).symm_apply_apply a
    right_inv d := by
      induction d using DirectSum.induction_on with
      | zero => dsimp only; simp
      | of k z =>
        dsimp only; rw [DirectSum.coeAddMonoidHom_of]
        by_cases hk : 0 ≤ k
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
          rw [DirectSum.decompose_of_mem 𝒜 ((mem_natToIntGrading_natCast 𝒜 n z.1).1 z.2),
            DirectSum.toAddMonoid_of]; rfl
        · have hz0 : z.1 = 0 := (mem_natToIntGrading_of_neg 𝒜 (not_le.1 hk) z.1).1 z.2
          have hzeq : z = 0 := Subtype.ext hz0
          rw [hz0, DirectSum.decompose_zero, map_zero, hzeq, map_zero]
      | add _ _ h₁ h₂ =>
        dsimp only at h₁ h₂ ⊢; rw [map_add, DirectSum.decompose_add, map_add, h₁, h₂] }

/-- Non-vacuity witness on `ℙ¹_ℚ = Proj (MvPolynomial (Fin 2) ℚ)`: the split short exact sequence
`0 → A → A × A → A → 0` induces a short exact sequence on `Proj.gradedModuleSheaf` (hence exact on
all stalks), and the coordinate-swap automorphism pulls back the fraction section `X₀ / X₀` on
`D₊(X₀)` to `X₁ / X₁` on `D₊(X₁)`. -/
private theorem witness_projGradedModuleSheaf_exact_and_pullback_p1Rat :
    let R := MvPolynomial (Fin 2) ℚ
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
    let ℳ := natToIntGrading 𝒜
    let φ : R →ₗ[R] R × R := LinearMap.inl R R R
    let ψ : R × R →ₗ[R] R := LinearMap.snd R R R
    have hφ : ∀ ⦃k : ℤ⦄ {m}, m ∈ ℳ k → φ m ∈ prodIntGrading ℳ k := fun _ _ hm ↦ ⟨hm, zero_mem _⟩
    have hψ : ∀ ⦃k : ℤ⦄ {m}, m ∈ prodIntGrading ℳ k → ψ m ∈ ℳ k := fun _ _ hm ↦ hm.2
    have hex : Function.Exact φ ψ := fun p ↦
      ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩
    (projGradedModuleSheafShortComplex 𝒜 ℳ (prodIntGrading ℳ) ℳ φ hφ ψ hψ hex).ShortExact ∧
      let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      let f : 𝒜 →+*ᵍ 𝒜 :=
        { __ := (MvPolynomial.rename σ).toRingHom
          map_mem {_ _} hp := MvPolynomial.IsHomogeneous.rename_isHomogeneous hp }
      have hf : 𝒜₊ ≤ 𝒜₊.map f :=
        HomogeneousIdeal.irrelevant_le_map_of_surjective f
          (MvPolynomial.rename_surjective _ σ.surjective)
      let g : R →ₛₗ[f.toRingHom] R :=
        { toFun := f, map_add' := map_add f, map_smul' := map_mul f }
      have hg : ∀ ⦃k : ℤ⦄ {m}, m ∈ ℳ k → g m ∈ ℳ k := fun {k m} hm ↦ by
        by_cases hk : 0 ≤ k
        · have hm' : m ∈ 𝒜 k.toNat := by simpa [ℳ, natToIntGrading, hk] using hm
          change f m ∈ ℳ k; simpa [ℳ, natToIntGrading, hk] using Graded.map_mem f hm'
        · have hm0 : m = 0 := (mem_natToIntGrading_of_neg 𝒜 (not_le.1 hk) m).1 hm
          rw [hm0, map_zero]; exact zero_mem _
      have hx0 : (MvPolynomial.X 0 : R) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℚ 0
      have hx0m : (MvPolynomial.X 0 : R) ∈ ℳ (1 : ℕ) := (mem_natToIntGrading_natCast 𝒜 1 _).2 hx0
      (projGradedModuleSheafPullbackMap f hf ℳ ℳ g hg).app
          (Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0))
          ((Proj.map f hf).pullbackSections (Proj.gradedModuleSheaf 𝒜 ℳ)
            (Proj.basicOpen 𝒜 (MvPolynomial.X 0))
            (Proj.gradedModuleSheaf.const (MvPolynomial.X 0) (MvPolynomial.X 0) hx0m hx0
              (Proj.basicOpen 𝒜 (MvPolynomial.X 0)) le_rfl)) =
        Proj.gradedModuleSheaf.const (g (MvPolynomial.X 0)) (f (MvPolynomial.X 0))
          (hg hx0m) (Graded.map_mem f hx0)
          (Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0)) (fun _ hy ↦ hy) := by
  let _ := decompositionNatToIntGrading (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
  intro R 𝒜 ℳ φ ψ hφ hψ hex
  refine ⟨projGradedModuleSheaf_map_shortExact 𝒜 ℳ (prodIntGrading ℳ) ℳ φ hφ ψ hψ hex
    (fun _ _ h ↦ congrArg Prod.fst h) (fun b ↦ ⟨(0, b), rfl⟩), ?_⟩
  intro σ f hf g hg hx0 hx0m
  exact projGradedModuleSheaf_const_pullback f hf ℳ ℳ g hg
    (MvPolynomial.X 0) (MvPolynomial.X 0) hx0m hx0 le_rfl

end Witnesses

end PaperLib.AlgebraicGeometry.GradedQcohProjInterop
