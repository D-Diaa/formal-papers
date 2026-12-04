module

public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import PaperLib.RepresentationTheory.Semilinear.GaloisAlgebra
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

/-!
# Continuous Nonabelian Hilbert's Theorem 90 for General and Special Linear Groups

For a Galois extension $L / K$ (finite or infinite) with profinite Galois group
$\mathrm{Gal}(L / K)$ and a finite index set $\iota$, this module establishes the continuous
nonabelian Galois cohomology of $\mathrm{GL}_\iota(L)$ and $\mathrm{SL}_\iota(L)$:

1. **Discrete Galois action on $\mathrm{GL}_\iota$ and $\mathrm{SL}_\iota$**:
   Discrete coefficient groups `TauCeti.GLCoeff` and `TauCeti.SLCoeff`, isomorphisms
   `TauCeti.GLCoeff.mulEquiv` and `TauCeti.SLCoeff.mulEquiv`, pushforwards `TauCeti.glCoeffMap` and
   `TauCeti.slCoeffMap`, equivariant inclusion `TauCeti.slToGLHom` and determinant
   `TauCeti.glDetHom`, open-stabilizer continuity instances over algebraic extensions, and fixed
   subgroup equivalences `TauCeti.glFixedPointsEquiv`, `TauCeti.slFixedPointsEquiv`,
   `TauCeti.glClosedSubgroupFixedPointsEquiv`, and `TauCeti.slClosedSubgroupFixedPointsEquiv`.
2. **Continuous nonabelian Hilbert's Theorem 90 for $\mathrm{GL}_\iota$ and $\mathrm{SL}_\iota$**:
   Every continuous $1$-cocycle $\mathrm{Gal}(L / K) \to \mathrm{GL}_\iota(L)$ or
   $\mathrm{SL}_\iota(L)$ (for arbitrary finite $\iota$, including empty $\iota$) is a coboundary,
   yielding `Subsingleton` and `Unique` instances on `NonabelianH1 Gal(L/K) (GLCoeff ι L)` and
   `NonabelianH1 Gal(L/K) (SLCoeff ι L)`, specializations to `AbsoluteGaloisGroup K`, and concrete
   `[Nontrivial]` matrix witnesses over $\mathbb{C} / \mathbb{R}$.

## Main declarations

* `TauCeti.GLCoeff`, `TauCeti.SLCoeff`, `TauCeti.GLCoeff.mulEquiv`, `TauCeti.SLCoeff.mulEquiv`,
  `TauCeti.glCoeffMap`, `TauCeti.slCoeffMap`, `TauCeti.slToGLHom`, `TauCeti.glDetHom`: discrete
  general and special linear Galois coefficient groups and equivariant structure maps.
* `TauCeti.GLCoeff.isOpen_stabilizer`, `TauCeti.GLCoeff.instContinuousSMul`,
  `TauCeti.SLCoeff.isOpen_stabilizer`, `TauCeti.SLCoeff.instContinuousSMul`: open point stabilizers
  and continuity of the Krull Galois action over algebraic extensions.
* `TauCeti.mem_fixedPoints_glCoeff_iff`, `TauCeti.mem_fixedPoints_slCoeff_iff`,
  `TauCeti.glFixedPointsEquiv`, `TauCeti.slFixedPointsEquiv`,
  `TauCeti.glClosedSubgroupFixedPointsEquiv`, `TauCeti.slClosedSubgroupFixedPointsEquiv`: Galois
  descent on fixed-point matrix subgroups.
* `TauCeti.exists_inv_mul_smul_of_cocycle_glCoeff`,
  `TauCeti.NonabelianH1.instSubsingletonGLCoeff`, `TauCeti.NonabelianH1.instUniqueGLCoeff`,
  `TauCeti.NonabelianH1.subsingleton_absoluteGaloisGroup_glCoeff`,
  `TauCeti.exists_inv_mul_smul_of_cocycle_slCoeff`,
  `TauCeti.NonabelianH1.instSubsingletonSLCoeff`, `TauCeti.NonabelianH1.instUniqueSLCoeff`,
  `TauCeti.NonabelianH1.subsingleton_absoluteGaloisGroup_slCoeff`: continuous nonabelian Hilbert's
  Theorem 90 for $\mathrm{GL}_\iota$ and $\mathrm{SL}_\iota$.
* `TauCeti.GLCoeff.nontrivial_fin_two_complex`,
  `TauCeti.NonabelianH1.subsingleton_complex_glCoeff_fin_two`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace TauCeti

/-! ### 1. Discrete Galois coefficient groups for `GL` and `SL` -/

section MatrixCoeffDefs

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (L : Type*) [CommRing L]

/-- The general linear group $\mathrm{GL}_\iota(L)$ equipped with the discrete topology as a
coefficient group for continuous nonabelian Galois cohomology. -/
def GLCoeff : Type _ := Matrix.GeneralLinearGroup ι L

/-- Group structure on `GLCoeff ι L` inherited from `Matrix.GeneralLinearGroup ι L`. -/
instance GLCoeff.instGroup : Group (GLCoeff ι L) :=
  inferInstanceAs (Group (Matrix.GeneralLinearGroup ι L))

/-- Inhabited instance on `GLCoeff ι L` given by the identity matrix. -/
instance GLCoeff.instInhabited : Inhabited (GLCoeff ι L) := ⟨1⟩

/-- Discrete topology `⊥` on `GLCoeff ι L`. -/
instance GLCoeff.instTopologicalSpace : TopologicalSpace (GLCoeff ι L) := ⊥

/-- `GLCoeff ι L` carries the discrete topology. -/
instance GLCoeff.instDiscreteTopology : DiscreteTopology (GLCoeff ι L) := ⟨rfl⟩

/-- `GLCoeff ι L` is a topological group in the discrete topology. -/
instance GLCoeff.instIsTopologicalGroup : IsTopologicalGroup (GLCoeff ι L) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Canonical multiplicative isomorphism `GLCoeff ι L ≃* Matrix.GeneralLinearGroup ι L`. -/
def GLCoeff.mulEquiv : GLCoeff ι L ≃* Matrix.GeneralLinearGroup ι L := MulEquiv.refl _

/-- Elements of `GLCoeff ι L` are determined by their underlying matrix entries. -/
@[ext]
theorem GLCoeff.ext {A B : GLCoeff ι L}
    (h : ∀ i j, (GLCoeff.mulEquiv ι L A : Matrix ι ι L) i j =
      (GLCoeff.mulEquiv ι L B : Matrix ι ι L) i j) : A = B :=
  (GLCoeff.mulEquiv ι L).injective (Matrix.GeneralLinearGroup.ext h)

/-- The special linear group $\mathrm{SL}_\iota(L)$ equipped with the discrete topology as a
coefficient group for continuous nonabelian Galois cohomology. -/
def SLCoeff : Type _ := Matrix.SpecialLinearGroup ι L

/-- Group structure on `SLCoeff ι L` inherited from `Matrix.SpecialLinearGroup ι L`. -/
instance SLCoeff.instGroup : Group (SLCoeff ι L) :=
  inferInstanceAs (Group (Matrix.SpecialLinearGroup ι L))

/-- Inhabited instance on `SLCoeff ι L` given by the identity matrix. -/
instance SLCoeff.instInhabited : Inhabited (SLCoeff ι L) := ⟨1⟩

/-- Discrete topology `⊥` on `SLCoeff ι L`. -/
instance SLCoeff.instTopologicalSpace : TopologicalSpace (SLCoeff ι L) := ⊥

/-- `SLCoeff ι L` carries the discrete topology. -/
instance SLCoeff.instDiscreteTopology : DiscreteTopology (SLCoeff ι L) := ⟨rfl⟩

/-- `SLCoeff ι L` is a topological group in the discrete topology. -/
instance SLCoeff.instIsTopologicalGroup : IsTopologicalGroup (SLCoeff ι L) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Canonical multiplicative isomorphism `SLCoeff ι L ≃* Matrix.SpecialLinearGroup ι L`. -/
def SLCoeff.mulEquiv : SLCoeff ι L ≃* Matrix.SpecialLinearGroup ι L := MulEquiv.refl _

/-- Elements of `SLCoeff ι L` are determined by their underlying matrix entries. -/
@[ext]
theorem SLCoeff.ext {A B : SLCoeff ι L}
    (h : ∀ i j, (SLCoeff.mulEquiv ι L A : Matrix ι ι L) i j =
      (SLCoeff.mulEquiv ι L B : Matrix ι ι L) i j) : A = B :=
  (SLCoeff.mulEquiv ι L).injective (Matrix.SpecialLinearGroup.ext _ _ h)

variable {ι L}

/-- Functorial group homomorphism `GLCoeff ι R →* GLCoeff ι S` induced entrywise by a ring
homomorphism `f : R →+* S`. -/
def glCoeffMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GLCoeff ι R →* GLCoeff ι S := (GLCoeff.mulEquiv ι S).symm.toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.map f).comp (GLCoeff.mulEquiv ι R).toMonoidHom)

/-- Definitional formula for `TauCeti.glCoeffMap`. -/
theorem glCoeffMap_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    glCoeffMap (ι := ι) f =
      (GLCoeff.mulEquiv ι S).symm.toMonoidHom.comp
        ((Matrix.GeneralLinearGroup.map f).comp (GLCoeff.mulEquiv ι R).toMonoidHom) := (rfl)

/-- Compatibility of `GLCoeff.mulEquiv` with `TauCeti.glCoeffMap`. -/
@[simp, grind =]
theorem mulEquiv_glCoeffMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : GLCoeff ι R) :
    GLCoeff.mulEquiv ι S (glCoeffMap f A) =
      Matrix.GeneralLinearGroup.map f (GLCoeff.mulEquiv ι R A) := (rfl)

/-- Entrywise evaluation of `TauCeti.glCoeffMap`. -/
@[grind =]
theorem mulEquiv_glCoeffMap_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : GLCoeff ι R) (i j : ι) :
    (GLCoeff.mulEquiv ι S (glCoeffMap f A) : Matrix ι ι S) i j =
      f ((GLCoeff.mulEquiv ι R A : Matrix ι ι R) i j) := (rfl)

/-- `TauCeti.glCoeffMap` preserves the identity ring homomorphism. -/
@[simp]
theorem glCoeffMap_id :
    glCoeffMap (ι := ι) (RingHom.id L) = MonoidHom.id (GLCoeff ι L) := by
  ext A i j; simp

/-- `TauCeti.glCoeffMap` is functorial with respect to composition of ring homomorphisms. -/
theorem glCoeffMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (glCoeffMap (ι := ι) g).comp (glCoeffMap f) = glCoeffMap (g.comp f) := by
  ext A i j; simp

/-- Entrywise pushforward `glCoeffMap f` along an injective ring homomorphism `f` is injective. -/
theorem glCoeffMap_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (glCoeffMap (ι := ι) f) :=
  fun _ _ h ↦ (GLCoeff.mulEquiv ι R).injective <|
    Matrix.GeneralLinearGroup.map_injective hf <| (GLCoeff.mulEquiv ι S).symm.injective h

/-- Functorial group homomorphism `SLCoeff ι R →* SLCoeff ι S` induced entrywise by a ring
homomorphism `f : R →+* S`. -/
def slCoeffMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SLCoeff ι R →* SLCoeff ι S := (SLCoeff.mulEquiv ι S).symm.toMonoidHom.comp
    ((Matrix.SpecialLinearGroup.map f).comp (SLCoeff.mulEquiv ι R).toMonoidHom)

/-- Definitional formula for `TauCeti.slCoeffMap`. -/
theorem slCoeffMap_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    slCoeffMap (ι := ι) f =
      (SLCoeff.mulEquiv ι S).symm.toMonoidHom.comp
        ((Matrix.SpecialLinearGroup.map f).comp (SLCoeff.mulEquiv ι R).toMonoidHom) := (rfl)

/-- Compatibility of `SLCoeff.mulEquiv` with `TauCeti.slCoeffMap`. -/
@[simp, grind =]
theorem mulEquiv_slCoeffMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : SLCoeff ι R) :
    SLCoeff.mulEquiv ι S (slCoeffMap f A) =
      Matrix.SpecialLinearGroup.map f (SLCoeff.mulEquiv ι R A) := (rfl)

/-- Entrywise evaluation of `TauCeti.slCoeffMap`. -/
@[grind =]
theorem mulEquiv_slCoeffMap_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : SLCoeff ι R) (i j : ι) :
    (SLCoeff.mulEquiv ι S (slCoeffMap f A) : Matrix ι ι S) i j =
      f ((SLCoeff.mulEquiv ι R A : Matrix ι ι R) i j) := (rfl)

/-- `TauCeti.slCoeffMap` preserves the identity ring homomorphism. -/
@[simp]
theorem slCoeffMap_id :
    slCoeffMap (ι := ι) (RingHom.id L) = MonoidHom.id (SLCoeff ι L) := by
  ext A i j; simp

/-- `TauCeti.slCoeffMap` is functorial with respect to composition of ring homomorphisms. -/
theorem slCoeffMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (slCoeffMap (ι := ι) g).comp (slCoeffMap f) = slCoeffMap (g.comp f) := by
  ext A i j; simp

/-- Entrywise pushforward `slCoeffMap f` along an injective ring homomorphism `f` is injective. -/
theorem slCoeffMap_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (slCoeffMap (ι := ι) f) :=
  fun _ _ h ↦ (SLCoeff.mulEquiv ι R).injective <|
    Matrix.SpecialLinearGroup.map_injective hf <| (SLCoeff.mulEquiv ι S).symm.injective h

/-- The canonical continuous inclusion homomorphism `SLCoeff ι L →ₜ* GLCoeff ι L`. -/
def slToGLHom : SLCoeff ι L →ₜ* GLCoeff ι L where
  toMonoidHom := (GLCoeff.mulEquiv ι L).symm.toMonoidHom.comp
    (Matrix.SpecialLinearGroup.toGL.comp (SLCoeff.mulEquiv ι L).toMonoidHom)
  continuous_toFun := continuous_of_discreteTopology

/-- Compatibility of `GLCoeff.mulEquiv` with `TauCeti.slToGLHom`. -/
@[simp, grind =]
theorem mulEquiv_slToGLHom (M : SLCoeff ι L) :
    GLCoeff.mulEquiv ι L (slToGLHom M) =
      Matrix.SpecialLinearGroup.toGL (SLCoeff.mulEquiv ι L M) := (rfl)

/-- Entrywise evaluation of `TauCeti.slToGLHom`. -/
@[grind =]
theorem mulEquiv_slToGLHom_apply (M : SLCoeff ι L) (i j : ι) :
    (GLCoeff.mulEquiv ι L (slToGLHom M) : Matrix ι ι L) i j =
      (SLCoeff.mulEquiv ι L M : Matrix ι ι L) i j := (rfl)

/-- The canonical inclusion `slToGLHom : SLCoeff ι L →ₜ* GLCoeff ι L` is injective. -/
theorem slToGLHom_injective : Function.Injective (slToGLHom (ι := ι) (L := L)) :=
  fun _ _ h ↦ SLCoeff.ext ι L fun i j ↦ by
    have hij := congrArg (fun X : GLCoeff ι L ↦ (GLCoeff.mulEquiv ι L X : Matrix ι ι L) i j) h
    simpa only [mulEquiv_slToGLHom_apply] using hij

/-- The continuous determinant homomorphism
`GLCoeff ι L →ₜ* Multiplicative (ForcedDiscrete (Additive Lˣ))` into the discrete multiplicative
group of units of `L`. -/
def glDetHom : GLCoeff ι L →ₜ* Multiplicative (ForcedDiscrete (Additive Lˣ)) where
  toMonoidHom :=
    { toFun := fun M ↦ Multiplicative.ofAdd (ForcedDiscrete.addEquiv (Additive Lˣ)
        (Additive.ofMul (Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L M))))
      map_one' := by simp
      map_mul' := fun M N ↦ by simp [← ofAdd_add] }
  continuous_toFun := continuous_of_discreteTopology

/-- Evaluation of `TauCeti.glDetHom` via `Matrix.GeneralLinearGroup.det`. -/
@[simp, grind =]
theorem glDetHom_apply (M : GLCoeff ι L) :
    glDetHom M = Multiplicative.ofAdd (ForcedDiscrete.addEquiv (Additive Lˣ)
      (Additive.ofMul (Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L M)))) := (rfl)

/-- Unwrapping `TauCeti.glDetHom M` recovers the unit determinant of `GLCoeff.mulEquiv ι L M`. -/
@[grind =]
theorem toMul_addEquiv_symm_toAdd_glDetHom (M : GLCoeff ι L) :
    ((ForcedDiscrete.addEquiv (Additive Lˣ)).symm (glDetHom M).toAdd).toMul =
      Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L M) := (rfl)

/-- The determinant homomorphism `TauCeti.glDetHom` vanishes on `TauCeti.slToGLHom`. -/
@[grind =]
theorem glDetHom_slToGLHom (M : SLCoeff ι L) : glDetHom (slToGLHom M) = 1 := by simp

/-! ### Entrywise Galois action and equivariance -/

section GalAction

variable {K : Type*} [CommRing K] [Algebra K L]

/-- Entrywise action of `Gal(L/K)` on `GLCoeff ι L` via `Matrix.GeneralLinearGroup.map`. -/
instance GLCoeff.instSMulGal : SMul Gal(L/K) (GLCoeff ι L) where
  smul σ M := glCoeffMap (σ : L →+* L) M

/-- Definitional formula for the `Gal(L/K)`-action on `GLCoeff ι L`. -/
theorem GLCoeff.smul_def (σ : Gal(L/K)) (M : GLCoeff ι L) :
    σ • M = glCoeffMap (σ : L →+* L) M := (rfl)

/-- Compatibility of `GLCoeff.mulEquiv` with the `Gal(L/K)`-action. -/
@[simp, grind =]
theorem GLCoeff.mulEquiv_smul (σ : Gal(L/K)) (M : GLCoeff ι L) :
    GLCoeff.mulEquiv ι L (σ • M) =
      Matrix.GeneralLinearGroup.map (σ : L →+* L) (GLCoeff.mulEquiv ι L M) := (rfl)

/-- Compatibility of `(GLCoeff.mulEquiv ι L).symm` with the `Gal(L/K)`-action. -/
@[simp, grind =]
theorem GLCoeff.smul_mulEquiv_symm (σ : Gal(L/K)) (M : Matrix.GeneralLinearGroup ι L) :
    σ • (GLCoeff.mulEquiv ι L).symm M =
      (GLCoeff.mulEquiv ι L).symm (Matrix.GeneralLinearGroup.map (σ : L →+* L) M) := (rfl)

/-- Entrywise evaluation of the `Gal(L/K)`-action on `GLCoeff ι L`. -/
@[grind =]
theorem GLCoeff.mulEquiv_smul_apply (σ : Gal(L/K)) (M : GLCoeff ι L) (i j : ι) :
    (GLCoeff.mulEquiv ι L (σ • M) : Matrix ι ι L) i j =
      σ ((GLCoeff.mulEquiv ι L M : Matrix ι ι L) i j) := (rfl)

/-- `Gal(L/K)` acts on `GLCoeff ι L` by group automorphisms. -/
instance GLCoeff.instMulDistribMulActionGal : MulDistribMulAction Gal(L/K) (GLCoeff ι L) where
  one_smul M := by ext i j; simp [AlgEquiv.aut_one]
  mul_smul σ τ M := by ext i j; simp [AlgEquiv.aut_mul]
  smul_one σ := by ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  smul_mul σ A B := (GLCoeff.mulEquiv ι L).injective (by simp [_root_.map_mul])

/-- Entrywise action of `Gal(L/K)` on `SLCoeff ι L` via `Matrix.SpecialLinearGroup.map`. -/
instance SLCoeff.instSMulGal : SMul Gal(L/K) (SLCoeff ι L) where
  smul σ M := slCoeffMap (σ : L →+* L) M

/-- Definitional formula for the `Gal(L/K)`-action on `SLCoeff ι L`. -/
theorem SLCoeff.smul_def (σ : Gal(L/K)) (M : SLCoeff ι L) :
    σ • M = slCoeffMap (σ : L →+* L) M := (rfl)

/-- Compatibility of `SLCoeff.mulEquiv` with the `Gal(L/K)`-action. -/
@[simp, grind =]
theorem SLCoeff.mulEquiv_smul (σ : Gal(L/K)) (M : SLCoeff ι L) :
    SLCoeff.mulEquiv ι L (σ • M) =
      Matrix.SpecialLinearGroup.map (σ : L →+* L) (SLCoeff.mulEquiv ι L M) := (rfl)

/-- Compatibility of `(SLCoeff.mulEquiv ι L).symm` with the `Gal(L/K)`-action. -/
@[simp, grind =]
theorem SLCoeff.smul_mulEquiv_symm (σ : Gal(L/K)) (M : Matrix.SpecialLinearGroup ι L) :
    σ • (SLCoeff.mulEquiv ι L).symm M =
      (SLCoeff.mulEquiv ι L).symm (Matrix.SpecialLinearGroup.map (σ : L →+* L) M) := (rfl)

/-- Entrywise evaluation of the `Gal(L/K)`-action on `SLCoeff ι L`. -/
@[grind =]
theorem SLCoeff.mulEquiv_smul_apply (σ : Gal(L/K)) (M : SLCoeff ι L) (i j : ι) :
    (SLCoeff.mulEquiv ι L (σ • M) : Matrix ι ι L) i j =
      σ ((SLCoeff.mulEquiv ι L M : Matrix ι ι L) i j) := (rfl)

/-- `Gal(L/K)` acts on `SLCoeff ι L` by group automorphisms. -/
instance SLCoeff.instMulDistribMulActionGal : MulDistribMulAction Gal(L/K) (SLCoeff ι L) where
  one_smul M := by ext i j; simp [AlgEquiv.aut_one]
  mul_smul σ τ M := by ext i j; simp [AlgEquiv.aut_mul]
  smul_one σ := by ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  smul_mul σ A B := (SLCoeff.mulEquiv ι L).injective (by simp [_root_.map_mul])

/-- Equivariance of the inclusion `slToGLHom : SLCoeff ι L →ₜ* GLCoeff ι L` under `Gal(L/K)`. -/
@[simp, grind =]
theorem slToGLHom_smul (σ : Gal(L/K)) (M : SLCoeff ι L) :
    slToGLHom (σ • M) = σ • slToGLHom M := by ext i j; simp

/-- Equivariance of the determinant `glDetHom` under `Gal(L/K)`. -/
@[grind =]
theorem glDetHom_smul (σ : Gal(L/K)) (M : GLCoeff ι L) :
    glDetHom (σ • M) = σ • glDetHom M := by
  simp only [glDetHom_apply, GLCoeff.mulEquiv_smul, Matrix.GeneralLinearGroup.map_det]
  rfl

end GalAction

end MatrixCoeffDefs

/-! ### Open stabilizers and continuity over algebraic extensions -/

section AlgebraicContinuity

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Every matrix in `GLCoeff ι L` over an algebraic extension `L / K` has open stabilizer in the
Krull topology on `Gal(L/K)`. -/
theorem GLCoeff.isOpen_stabilizer (M : GLCoeff ι L) :
    IsOpen (MulAction.stabilizer Gal(L/K) M : Set Gal(L/K)) := by
  have hloc : IsLocallyConstant fun σ : Gal(L/K) ↦
      (GLCoeff.mulEquiv ι L M : Matrix ι ι L).map σ :=
    Matrix.isLocallyConstant_map fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  convert hloc.isOpen_fiber (GLCoeff.mulEquiv ι L M : Matrix ι ι L) using 1
  ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_ofPred_eq,
    GLCoeff.ext_iff, GLCoeff.mulEquiv_smul_apply, ← Matrix.ext_iff, Matrix.map_apply]

/-- Over an algebraic field extension `L / K`, the discrete group `GLCoeff ι L` is a continuous
`Gal(L/K)`-group. -/
instance GLCoeff.instContinuousSMul : ContinuousSMul Gal(L/K) (GLCoeff ι L) :=
  continuousSMul_iff_stabilizer_isOpen.mpr GLCoeff.isOpen_stabilizer

/-- Every matrix in `SLCoeff ι L` over an algebraic extension `L / K` has open stabilizer in the
Krull topology on `Gal(L/K)`. -/
theorem SLCoeff.isOpen_stabilizer (M : SLCoeff ι L) :
    IsOpen (MulAction.stabilizer Gal(L/K) M : Set Gal(L/K)) := by
  convert GLCoeff.isOpen_stabilizer (K := K) (slToGLHom M) using 1
  ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← slToGLHom_smul,
    slToGLHom_injective.eq_iff]

/-- Over an algebraic field extension `L / K`, the discrete group `SLCoeff ι L` is a continuous
`Gal(L/K)`-group. -/
instance SLCoeff.instContinuousSMul : ContinuousSMul Gal(L/K) (SLCoeff ι L) :=
  continuousSMul_iff_stabilizer_isOpen.mpr SLCoeff.isOpen_stabilizer

end AlgebraicContinuity

/-! ### Galois fixed-point identifications for `GL` and `SL` -/

section GaloisFixedPoints

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Over a Galois extension `L / K`, a matrix in `GLCoeff ι L` is fixed by every `σ ∈ Gal(L/K)`
if and only if it lies in the image of `GLCoeff ι K` under `glCoeffMap (algebraMap K L)`. -/
theorem mem_fixedPoints_glCoeff_iff {M : GLCoeff ι L} :
    (∀ σ : Gal(L/K), σ • M = M) ↔
      ∃ A : GLCoeff ι K, glCoeffMap (algebraMap K L) A = M := by
  constructor
  · intro hM
    have hentry : ∀ i j : ι,
        (GLCoeff.mulEquiv ι L M : Matrix ι ι L) i j ∈ Set.range (algebraMap K L) := fun i j ↦
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ by
        have := congrArg (fun X : GLCoeff ι L ↦ (GLCoeff.mulEquiv ι L X : Matrix ι ι L) i j) (hM σ)
        simpa using this
    choose a ha using hentry
    let A₀ : Matrix ι ι K := Matrix.of a
    have hmap : A₀.map (algebraMap K L) = (GLCoeff.mulEquiv ι L M : Matrix ι ι L) := Matrix.ext ha
    have hdet : IsUnit A₀.det := by
      have hd : algebraMap K L A₀.det =
          ((Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L M) : Lˣ) : L) := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap,
          Matrix.GeneralLinearGroup.val_det_apply]
      obtain ⟨u, hu⟩ := (mem_range_iff_exists_units_map_eq (algebraMap K L)
        (Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L M))).mp ⟨A₀.det, hd⟩
      have hdet_eq : A₀.det = u := (algebraMap K L).injective (by rw [hd, ← hu]; rfl)
      exact hdet_eq ▸ u.isUnit
    refine ⟨(GLCoeff.mulEquiv ι K).symm (Matrix.nonsingInvUnit A₀ hdet), ?_⟩
    ext i j
    exact ha i j
  · rintro ⟨A, rfl⟩ σ
    ext i j; simp [AlgEquiv.commutes]

/-- Over a Galois extension `L / K`, a matrix in `SLCoeff ι L` is fixed by every `σ ∈ Gal(L/K)`
if and only if it lies in the image of `SLCoeff ι K` under `slCoeffMap (algebraMap K L)`. -/
theorem mem_fixedPoints_slCoeff_iff {M : SLCoeff ι L} :
    (∀ σ : Gal(L/K), σ • M = M) ↔
      ∃ A : SLCoeff ι K, slCoeffMap (algebraMap K L) A = M := by
  constructor
  · intro hM
    have hentry : ∀ i j : ι,
        (SLCoeff.mulEquiv ι L M : Matrix ι ι L) i j ∈ (algebraMap K L).range := fun i j ↦
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ by
        have := congrArg (fun X : SLCoeff ι L ↦ (SLCoeff.mulEquiv ι L X : Matrix ι ι L) i j) (hM σ)
        simpa using this
    obtain ⟨A, hA⟩ := (Matrix.SpecialLinearGroup.mem_range_map_iff (algebraMap K L).injective
        (SLCoeff.mulEquiv ι L M)).mpr hentry
    exact ⟨(SLCoeff.mulEquiv ι K).symm A, (SLCoeff.mulEquiv ι L).injective (by simpa using hA)⟩
  · rintro ⟨A, rfl⟩ σ
    ext i j; simp [AlgEquiv.commutes]

variable (ι K L) in
/-- Canonical multiplicative isomorphism identifying `GLCoeff ι K` with the `Gal(L/K)`-fixed
subgroup `FixedPoints.subgroup ⊤ (GLCoeff ι L)` for a Galois extension `L / K`. -/
noncomputable def glFixedPointsEquiv :
    GLCoeff ι K ≃* FixedPoints.subgroup (⊤ : Subgroup Gal(L/K)) (GLCoeff ι L) :=
  MulEquiv.ofBijective
    ((glCoeffMap (ι := ι) (algebraMap K L)).codRestrict _ fun A σ ↦ by
      rw [Subgroup.smul_def]
      exact mem_fixedPoints_glCoeff_iff.mpr ⟨A, rfl⟩ σ.1)
    ⟨fun _ _ h ↦ glCoeffMap_injective (algebraMap K L).injective (congrArg Subtype.val h),
      fun M ↦ by
        obtain ⟨A, hA⟩ := mem_fixedPoints_glCoeff_iff.mp fun σ ↦ M.2 ⟨σ, Subgroup.mem_top σ⟩
        exact ⟨A, Subtype.ext hA⟩⟩

/-- Underlying matrix of `TauCeti.glFixedPointsEquiv ι K L A`. -/
@[simp, grind =]
theorem coe_glFixedPointsEquiv (A : GLCoeff ι K) :
    (glFixedPointsEquiv ι K L A : GLCoeff ι L) = glCoeffMap (algebraMap K L) A := (rfl)

/-- Pushing `(glFixedPointsEquiv ι K L).symm M` forward along `algebraMap K L` recovers `M`. -/
@[simp, grind =]
theorem glCoeffMap_glFixedPointsEquiv_symm
    (M : FixedPoints.subgroup (⊤ : Subgroup Gal(L/K)) (GLCoeff ι L)) :
    glCoeffMap (algebraMap K L) ((glFixedPointsEquiv ι K L).symm M) = (M : GLCoeff ι L) :=
  congrArg Subtype.val ((glFixedPointsEquiv ι K L).apply_symm_apply M)

variable (ι K L) in
/-- Canonical multiplicative isomorphism identifying `SLCoeff ι K` with the `Gal(L/K)`-fixed
subgroup `FixedPoints.subgroup ⊤ (SLCoeff ι L)` for a Galois extension `L / K`. -/
noncomputable def slFixedPointsEquiv :
    SLCoeff ι K ≃* FixedPoints.subgroup (⊤ : Subgroup Gal(L/K)) (SLCoeff ι L) :=
  MulEquiv.ofBijective
    ((slCoeffMap (ι := ι) (algebraMap K L)).codRestrict _ fun A σ ↦ by
      rw [Subgroup.smul_def]
      exact mem_fixedPoints_slCoeff_iff.mpr ⟨A, rfl⟩ σ.1)
    ⟨fun _ _ h ↦ slCoeffMap_injective (algebraMap K L).injective (congrArg Subtype.val h),
      fun M ↦ by
        obtain ⟨A, hA⟩ := mem_fixedPoints_slCoeff_iff.mp fun σ ↦ M.2 ⟨σ, Subgroup.mem_top σ⟩
        exact ⟨A, Subtype.ext hA⟩⟩

/-- Underlying matrix of `TauCeti.slFixedPointsEquiv ι K L A`. -/
@[simp, grind =]
theorem coe_slFixedPointsEquiv (A : SLCoeff ι K) :
    (slFixedPointsEquiv ι K L A : SLCoeff ι L) = slCoeffMap (algebraMap K L) A := (rfl)

/-- Pushing `(slFixedPointsEquiv ι K L).symm M` forward along `algebraMap K L` recovers `M`. -/
@[simp, grind =]
theorem slCoeffMap_slFixedPointsEquiv_symm
    (M : FixedPoints.subgroup (⊤ : Subgroup Gal(L/K)) (SLCoeff ι L)) :
    slCoeffMap (algebraMap K L) ((slFixedPointsEquiv ι K L).symm M) = (M : SLCoeff ι L) :=
  congrArg Subtype.val ((slFixedPointsEquiv ι K L).apply_symm_apply M)

private lemma restrictScalars_mem_of_isClosed {U : Subgroup Gal(L/K)}
    (hcl : IsClosed (U : Set Gal(L/K))) (σ : Gal(L/IntermediateField.fixedField U)) :
    σ.restrictScalars K ∈ U := by
  let σ' : Gal(L/K) := σ.restrictScalars K
  have hUF : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, hcl⟩
  have hmem : σ' ∈ (IntermediateField.fixedField U).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩
  rwa [hUF] at hmem

variable (ι) in
/-- For any closed subgroup `U ≤ Gal(L/K)` of a Galois extension `L / K`, `GLCoeff` over the fixed
intermediate field `L^U` identifies canonically with `FixedPoints.subgroup U (GLCoeff ι L)`. -/
noncomputable def glClosedSubgroupFixedPointsEquiv (U : Subgroup Gal(L/K))
    (hcl : IsClosed (U : Set Gal(L/K))) :
    GLCoeff ι (IntermediateField.fixedField U) ≃* FixedPoints.subgroup U (GLCoeff ι L) :=
  let F := IntermediateField.fixedField U
  MulEquiv.ofBijective
    ((glCoeffMap (ι := ι) (algebraMap F L)).codRestrict _ fun A u ↦ by
      rw [Subgroup.smul_def]; ext i j
      exact (IntermediateField.mem_fixedField_iff U _).mp
        ((GLCoeff.mulEquiv ι F A : Matrix ι ι F) i j).2 u.1 u.2)
    ⟨fun _ _ h ↦ glCoeffMap_injective (algebraMap F L).injective (congrArg Subtype.val h),
      fun M ↦ by
        have hfix : ∀ σ : Gal(L/F), σ • (M : GLCoeff ι L) = M := fun σ ↦ by
          have hm := M.2 ⟨σ.restrictScalars K, restrictScalars_mem_of_isClosed hcl σ⟩
          rw [Subgroup.smul_def] at hm
          ext i j
          simpa using congrArg
            (fun X : GLCoeff ι L ↦ (GLCoeff.mulEquiv ι L X : Matrix ι ι L) i j) hm
        obtain ⟨A, hA⟩ := mem_fixedPoints_glCoeff_iff.mp hfix
        exact ⟨A, Subtype.ext hA⟩⟩

/-- Underlying matrix of `TauCeti.glClosedSubgroupFixedPointsEquiv ι U hcl A`. -/
@[simp, grind =]
theorem coe_glClosedSubgroupFixedPointsEquiv (U : Subgroup Gal(L/K))
    (hcl : IsClosed (U : Set Gal(L/K))) (A : GLCoeff ι (IntermediateField.fixedField U)) :
    (glClosedSubgroupFixedPointsEquiv ι U hcl A : GLCoeff ι L) =
      glCoeffMap (algebraMap (IntermediateField.fixedField U) L) A := (rfl)

variable (ι) in
/-- For any closed subgroup `U ≤ Gal(L/K)` of a Galois extension `L / K`, `SLCoeff` over the fixed
intermediate field `L^U` identifies canonically with `FixedPoints.subgroup U (SLCoeff ι L)`. -/
noncomputable def slClosedSubgroupFixedPointsEquiv (U : Subgroup Gal(L/K))
    (hcl : IsClosed (U : Set Gal(L/K))) :
    SLCoeff ι (IntermediateField.fixedField U) ≃* FixedPoints.subgroup U (SLCoeff ι L) :=
  let F := IntermediateField.fixedField U
  MulEquiv.ofBijective
    ((slCoeffMap (ι := ι) (algebraMap F L)).codRestrict _ fun A u ↦ by
      rw [Subgroup.smul_def]; ext i j
      exact (IntermediateField.mem_fixedField_iff U _).mp
        ((SLCoeff.mulEquiv ι F A : Matrix ι ι F) i j).2 u.1 u.2)
    ⟨fun _ _ h ↦ slCoeffMap_injective (algebraMap F L).injective (congrArg Subtype.val h),
      fun M ↦ by
        have hfix : ∀ σ : Gal(L/F), σ • (M : SLCoeff ι L) = M := fun σ ↦ by
          have hm := M.2 ⟨σ.restrictScalars K, restrictScalars_mem_of_isClosed hcl σ⟩
          rw [Subgroup.smul_def] at hm
          ext i j
          simpa using congrArg
            (fun X : SLCoeff ι L ↦ (SLCoeff.mulEquiv ι L X : Matrix ι ι L) i j) hm
        obtain ⟨A, hA⟩ := mem_fixedPoints_slCoeff_iff.mp hfix
        exact ⟨A, Subtype.ext hA⟩⟩

/-- Underlying matrix of `TauCeti.slClosedSubgroupFixedPointsEquiv ι U hcl A`. -/
@[simp, grind =]
theorem coe_slClosedSubgroupFixedPointsEquiv (U : Subgroup Gal(L/K))
    (hcl : IsClosed (U : Set Gal(L/K))) (A : SLCoeff ι (IntermediateField.fixedField U)) :
    (slClosedSubgroupFixedPointsEquiv ι U hcl A : SLCoeff ι L) =
      slCoeffMap (algebraMap (IntermediateField.fixedField U) L) A := (rfl)

end GaloisFixedPoints

/-! ### 2. Continuous nonabelian Hilbert's Theorem 90 for `GL` and `SL` -/

section NonabelianHilbert90

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- **Continuous nonabelian Hilbert's Theorem 90 for `GL`** (cocycle coboundary form): for any
Galois extension `L / K` (finite or infinite) and any finite index type `ι`, every continuous
`1`-cocycle `c : Gal(L/K) → GLCoeff ι L` is of the form `c σ = P⁻¹ * (σ • P)` for some
`P : GLCoeff ι L`. -/
theorem exists_inv_mul_smul_of_cocycle_glCoeff
    (c : NonabelianH1.Cocycle Gal(L/K) (GLCoeff ι L)) :
    ∃ P : GLCoeff ι L, ∀ σ : Gal(L/K), c σ = P⁻¹ * (σ • P) := by
  suffices hcls : NonabelianH1.mk c = 1 from NonabelianH1.mk_eq_one_iff.mp hcls
  obtain ⟨U, f, hf⟩ := NonabelianH1.exists_mem_range_infl (NonabelianH1.mk c)
  rw [← hf]
  induction f using NonabelianH1.induction_on with | mk f₀ =>
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let F := IntermediateField.fixedField U.toSubgroup
  have : FiniteDimensional K F := by
    refine (InfiniteGalois.isOpen_iff_finite F).mp ?_
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact U.isOpen
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) := InfiniteGalois.normalAutEquivQuotient H
  have he (σ : Gal(L/K)) (x : F) : ((e σ x : F) : L) = σ x := by
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ F x
  let φ := glClosedSubgroupFixedPointsEquiv ι U.toSubgroup U.toOpenSubgroup.isClosed
  let u : Gal(F/K) → Matrix.GeneralLinearGroup ι F :=
    fun τ ↦ GLCoeff.mulEquiv ι F (φ.symm (f₀ (e.symm τ)))
  have hu_map (q : Gal(L/K) ⧸ U.toSubgroup) :
      glCoeffMap (algebraMap F L) ((GLCoeff.mulEquiv ι F).symm (u (e q))) =
        (f₀ q : GLCoeff ι L) := by
    have h1 : (GLCoeff.mulEquiv ι F).symm (u (e q)) = φ.symm (f₀ q) := by simp [u]
    rw [h1, ← coe_glClosedSubgroupFixedPointsEquiv U.toSubgroup U.toOpenSubgroup.isClosed,
      φ.apply_symm_apply]
  have hsmul_map (σ : Gal(L/K)) (A : Matrix.GeneralLinearGroup ι F) :
      glCoeffMap (algebraMap F L)
          ((GLCoeff.mulEquiv ι F).symm
            (Matrix.GeneralLinearGroup.map
              (MulSemiringAction.toRingHom Gal(F/K) F (e σ)) A)) =
        σ • glCoeffMap (algebraMap F L) ((GLCoeff.mulEquiv ι F).symm A) := by
    ext i j
    simp only [mulEquiv_glCoeffMap_apply, MulEquiv.apply_symm_apply,
      Matrix.GeneralLinearGroup.map_apply, MulSemiringAction.toRingHom_apply,
      GLCoeff.mulEquiv_smul_apply]
    exact he σ (A i j)
  have hu : Representation.IsGLSemilinearCocycle u := by
    rw [Representation.isGLSemilinearCocycle_iff]
    intro τ₁ τ₂
    obtain ⟨q₁, rfl⟩ := e.surjective τ₁
    obtain ⟨q₂, rfl⟩ := e.surjective τ₂
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    apply (GLCoeff.mulEquiv ι F).symm.injective
    apply glCoeffMap_injective (algebraMap F L).injective
    rw [← map_mul e, hu_map]
    have hmul : ((f₀ (σ₁ * q₂) : FixedPoints.subgroup U.toSubgroup (GLCoeff ι L)) : GLCoeff ι L) =
        (f₀ σ₁ : GLCoeff ι L) * (σ₁ • (f₀ q₂ : GLCoeff ι L)) := by
      rw [f₀.apply_mul, Subgroup.coe_mul, coe_quotient_smul_fixedPoints_subgroup]
    rw [hmul, _root_.map_mul, _root_.map_mul, hsmul_map, hu_map, hu_map]
  obtain ⟨P₀, hP₀⟩ := (Representation.isGLSemilinearCocycle_iff_exists_inv_mul_map K u).mp hu
  have hf₀ : NonabelianH1.mk f₀ = 1 := by
    refine NonabelianH1.mk_eq_one_iff.mpr ⟨φ ((GLCoeff.mulEquiv ι F).symm P₀), fun q ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    rw [← hu_map, hP₀ (e σ), _root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_inv,
      hsmul_map, Subgroup.coe_mul, Subgroup.coe_inv, coe_quotient_smul_fixedPoints_subgroup,
      coe_glClosedSubgroupFixedPointsEquiv]
  rw [hf₀, NonabelianH1.infl_one]

/-- **Continuous nonabelian Hilbert's Theorem 90 for `SL`** (cocycle coboundary form): for any
Galois extension `L / K` (finite or infinite) and any finite index type `ι` (including empty `ι`),
every continuous `1`-cocycle `c : Gal(L/K) → SLCoeff ι L` is of the form `c σ = Q⁻¹ * (σ • Q)` for
some `Q : SLCoeff ι L`. -/
theorem exists_inv_mul_smul_of_cocycle_slCoeff
    (c : NonabelianH1.Cocycle Gal(L/K) (SLCoeff ι L)) :
    ∃ Q : SLCoeff ι L, ∀ σ : Gal(L/K), c σ = Q⁻¹ * (σ • Q) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let cGL : NonabelianH1.Cocycle Gal(L/K) (GLCoeff ι L) :=
      c.map (ContinuousMonoidHom.id _) slToGLHom (fun σ M ↦ slToGLHom_smul σ M)
    obtain ⟨P, hP⟩ := exists_inv_mul_smul_of_cocycle_glCoeff cGL
    let d : Lˣ := Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L P)
    have hcGL_apply (σ : Gal(L/K)) : cGL σ = slToGLHom (c σ) :=
      NonabelianH1.Cocycle.map_apply (ContinuousMonoidHom.id _) slToGLHom
        (fun σ M ↦ slToGLHom_smul σ M) c σ
    have hd_fix : ∀ σ : Gal(L/K), σ (d : L) = (d : L) := fun σ ↦ by
      have hσ := congrArg (fun X : GLCoeff ι L ↦
        Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L X)) (hP σ)
      rw [hcGL_apply, mulEquiv_slToGLHom, Matrix.SpecialLinearGroup.coeToGL_det,
        _root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_inv,
        GLCoeff.mulEquiv_smul, Matrix.GeneralLinearGroup.map_det] at hσ
      exact congrArg Units.val (inv_mul_eq_one.mp hσ.symm).symm
    obtain ⟨d₀_val, hd₀_val⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (d : L)).mpr hd_fix
    obtain ⟨d₀, hd₀⟩ := (mem_range_iff_exists_units_map_eq (algebraMap K L) d).mp ⟨d₀_val, hd₀_val⟩
    let D₀ : Matrix.GeneralLinearGroup ι K := diagGL (Pi.mulSingle i₀ d₀⁻¹)
    let D : GLCoeff ι L := glCoeffMap (algebraMap K L) ((GLCoeff.mulEquiv ι K).symm D₀)
    have hD_fix : ∀ σ : Gal(L/K), σ • D = D :=
      mem_fixedPoints_glCoeff_iff.mpr ⟨(GLCoeff.mulEquiv ι K).symm D₀, rfl⟩
    have hdet_DP : ((GLCoeff.mulEquiv ι L (D * P) : Matrix.GeneralLinearGroup ι L) :
        Matrix ι ι L).det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      have hdet_unit : Matrix.GeneralLinearGroup.det (GLCoeff.mulEquiv ι L (D * P)) = 1 := by
        rw [_root_.map_mul, mulEquiv_glCoeffMap, MulEquiv.apply_symm_apply]
        simp only [D₀, _root_.map_mul, map_diagGL, det_diagGL]
        have hsingle : (fun i : ι ↦ Units.map (algebraMap K L : K →* L)
            (Pi.mulSingle (M := fun _ : ι ↦ Kˣ) i₀ d₀⁻¹ i)) =
            Pi.mulSingle (M := fun _ : ι ↦ Lˣ) i₀ d⁻¹ := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [← hd₀]
          · simp [Pi.mulSingle_eq_of_ne hi]
        rw [hsingle, Fintype.prod_pi_mulSingle' i₀, inv_mul_cancel]
      rw [hdet_unit, Units.val_one]
    let Q : SLCoeff ι L := (SLCoeff.mulEquiv ι L).symm
      ⟨(GLCoeff.mulEquiv ι L (D * P) : Matrix ι ι L), hdet_DP⟩
    have hQ_gl : slToGLHom Q = D * P := by ext i j; rw [mulEquiv_slToGLHom_apply]; rfl
    refine ⟨Q, fun σ ↦ slToGLHom_injective ?_⟩
    rw [_root_.map_mul, _root_.map_inv, slToGLHom_smul, hQ_gl, ← hcGL_apply, hP σ,
      smul_mul', hD_fix σ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · rw [not_nonempty_iff] at hι
    exact ⟨1, fun _ ↦ SLCoeff.ext ι L fun i ↦ hι.elim i⟩

end NonabelianHilbert90

namespace NonabelianH1

section Hilbert90Instances

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- **Continuous nonabelian Hilbert's Theorem 90 for `GL`**: for any Galois extension `L / K` and
any finite index type `ι`, the pointed set `NonabelianH1 Gal(L/K) (GLCoeff ι L)` is a
subsingleton. -/
instance instSubsingletonGLCoeff : Subsingleton (NonabelianH1 Gal(L/K) (GLCoeff ι L)) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    induction x using induction_on with | mk c =>
    exact mk_eq_one_iff.mpr (exists_inv_mul_smul_of_cocycle_glCoeff c)

/-- Pointed uniqueness of `NonabelianH1 Gal(L/K) (GLCoeff ι L)` with basepoint `1`. -/
noncomputable instance instUniqueGLCoeff : Unique (NonabelianH1 Gal(L/K) (GLCoeff ι L)) where
  default := 1
  uniq x := Subsingleton.elim x 1

/-- **Continuous nonabelian Hilbert's Theorem 90 for `SL`**: for any Galois extension `L / K` and
any finite index type `ι` (including empty `ι`), the pointed set
`NonabelianH1 Gal(L/K) (SLCoeff ι L)` is a subsingleton. -/
instance instSubsingletonSLCoeff : Subsingleton (NonabelianH1 Gal(L/K) (SLCoeff ι L)) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    induction x using induction_on with | mk c =>
    exact mk_eq_one_iff.mpr (exists_inv_mul_smul_of_cocycle_slCoeff c)

/-- Pointed uniqueness of `NonabelianH1 Gal(L/K) (SLCoeff ι L)` with basepoint `1`. -/
noncomputable instance instUniqueSLCoeff : Unique (NonabelianH1 Gal(L/K) (SLCoeff ι L)) where
  default := 1
  uniq x := Subsingleton.elim x 1

end Hilbert90Instances

section AbsoluteGaloisGroupHilbert90

variable (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K]

/-- **Continuous nonabelian Hilbert's Theorem 90 for `GL` over the absolute Galois group**:
`H¹_cont(G_K, GL_ι(K^sep)) = {1}`. -/
theorem subsingleton_absoluteGaloisGroup_glCoeff :
    Subsingleton (NonabelianH1 (AbsoluteGaloisGroup K) (GLCoeff ι (SeparableClosure K))) :=
  inferInstance

/-- **Continuous nonabelian Hilbert's Theorem 90 for `SL` over the absolute Galois group**:
`H¹_cont(G_K, SL_ι(K^sep)) = {1}`. -/
theorem subsingleton_absoluteGaloisGroup_slCoeff :
    Subsingleton (NonabelianH1 (AbsoluteGaloisGroup K) (SLCoeff ι (SeparableClosure K))) :=
  inferInstance

end AbsoluteGaloisGroupHilbert90
end NonabelianH1

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- `GLCoeff (Fin 2) ℂ` is a `Nontrivial` group (witnessed by scalar multiplication by `I`). -/
theorem GLCoeff.nontrivial_fin_two_complex : Nontrivial (GLCoeff (Fin 2) ℂ) := by
  let P : GLCoeff (Fin 2) ℂ := (GLCoeff.mulEquiv (Fin 2) ℂ).symm
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Complex.I Complex.I_ne_zero))
  refine ⟨P, 1, fun h ↦ ?_⟩
  have h00 := congrArg
    (fun M : GLCoeff (Fin 2) ℂ ↦ (GLCoeff.mulEquiv (Fin 2) ℂ M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  have him := congrArg Complex.im h00
  simp [P] at him

namespace NonabelianH1

/-- Contrast witness (Speiser Galois action): despite `Nontrivial (GLCoeff (Fin 2) ℂ)`, the
continuous nonabelian Galois cohomology set `NonabelianH1 Gal(ℂ/ℝ) (GLCoeff (Fin 2) ℂ)` is a
subsingleton. -/
theorem subsingleton_complex_glCoeff_fin_two :
    Subsingleton (NonabelianH1 Gal(ℂ/ℝ) (GLCoeff (Fin 2) ℂ)) := inferInstance
end NonabelianH1

end Witnesses

end TauCeti
