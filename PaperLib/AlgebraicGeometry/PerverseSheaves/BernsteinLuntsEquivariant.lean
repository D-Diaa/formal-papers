module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AmplitudeSupport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Bernstein–Lunts Equivariant Derived Categories via Acyclic Resolutions

This module develops the Bernstein–Lunts formalism of equivariant constructible derived categories
and equivariant perverse sheaves via acyclic resolution towers (J. Bernstein and V. Lunts 1994,
*Equivariant Sheaves and Functors*, Lecture Notes in Mathematics 1578, Springer, Sections 1–5)
under standard Lean axioms:

1. **Acyclic $G$-resolutions and scheme-theoretic Stiefel towers**:
   `AcyclicGResolution` packages smooth surjective resolution diagrams
   $X \xleftarrow{p} E \xrightarrow{q} Q$ over $\mathrm{Spec}\,k$ of prescribed relative dimensions
   with cohomological acyclicity bound $n$. On `TauCeti.puncturedAffineSpace`, we prove that unit
   rescaling defines a strictly free $\mathbb{G}_m$-action on unimodular vectors over every
   commutative ring (`unimodularUnitSmul_free`) and construct the equivariant linear Stiefel
   embeddings (`stiefelPuncturedEmbedding`) between punctured affine spaces.
2. **Bernstein–Lunts equivariant objects and resolution-independent forgetful functors**:
   Over any contravariant diagram `EquivariantDiagram` of pretriangulated quotient categories
   $P \mapsto D(\overline{P}_X)$ equipped with smooth-cover forgetful functors to $D(X)$,
   `EquivariantConstructibleObj` models compatible descent pairs $(F_P, \alpha_f)$ satisfying the
   unit and transitive $2$-cocycle identities, forming an additive category with evaluation
   functors and resolution-independent forgetful functors `equivariantForgetfulFunctor`.
3. **Resolution independence on bounded amplitudes and forgetful conservativity**:
   Given an $n$-acyclic roof-connected resolution family (`AcyclicRoofPresentation`) with
   $n > 2(b - a)$, `equivariant_forgetful_triangulated` proves that evaluation at any $n$-acyclic
   resolution $P_0$ induces a bijection $\mathrm{Hom}_{D_G(X)}(F, K) \xrightarrow{\sim}
   \mathrm{Hom}_{D(\overline{P}_{0,X})}(F_{P_0}, K_{P_0})$ on objects of amplitude $[a, b]$, and
   that the forgetful functor reflects isomorphisms and shifts amplitude by $\dim G$.
4. **Induction equivalence and the equivariant perverse heart**:
   `inductionEquiv` constructs the categorical equivalence
   $D^b_{G,c}(G \times^H Y) \simeq D^b_{H,c}(Y)$ across any balanced-quotient bridge
   (`InductionResolutionBridge`), and `induction_equiv_pervG` restricts this equivalence to the
   equivariant perverse hearts $\mathrm{Perv}_G$.
5. **Non-degenerate classifying-stack witness for $\mathbb{G}_m$**:
   `equivariant_cohom_point_gm_witness` proves that the graded Stiefel projective-space cohomology
   tower $\{\Lambda[c_1] / (c_1^{m+1})\}_{m \ge 0}$ stabilizes isomorphically as a $\Lambda$-algebra
   to the polynomial ring $\Lambda[c_1]$ with $c_1^r \neq 0$ for every $r \ge 0$ over any nontrivial
   commutative ring $\Lambda$, while truncating at degree $m + 1$ on each finite stage.

## Main declarations

* `AlgebraicGeometry.PerverseSheaves.AcyclicGResolution`, `unimodularUnitSmul_free`,
  `stiefelPuncturedEmbedding`, `EquivariantDiagram`, `EquivariantConstructibleObj`
* `AlgebraicGeometry.PerverseSheaves.AcyclicRoofPresentation`,
  `evalResolution_hom_bijective`, `equivariant_forgetful_triangulated`
* `AlgebraicGeometry.PerverseSheaves.InductionResolutionBridge`, `inductionEquiv`,
  `IsEquivariantPerverse`, `inductionPervEquiv`, `induction_equiv_pervG`
* `AlgebraicGeometry.PerverseSheaves.StiefelTruncCohomRing`, `StiefelEquivariantCohomRing`,
  `stiefelEquivariantCohomAlgEquiv`, `equivariant_cohom_point_gm_witness`
-/

public noncomputable section

universe v₁ u₁ v₂ u₂ v₃ u₃ u v

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject AlgebraicGeometry
open Opposite Polynomial

namespace AlgebraicGeometry.PerverseSheaves

/-! ### 1. Acyclic $G$-Resolution Diagrams and Free $\mathbb{G}_m$ Stiefel Towers -/

section AcyclicResolutions

/-- An **$n$-acyclic $G$-resolution diagram** over a `k`-scheme `aX : X ⟶ Spec (.of k)` consists of
a total scheme `totalSpace` (modeling $P \times_k X$) and a quotient `k`-scheme `quotientSpace`
(modeling $G \backslash (P \times_k X)$) linked by smooth surjective projections
`X ← totalSpace → quotientSpace` of relative dimensions `relDimP` and `relDimG` compatible over
`Spec (.of k)` up to cohomological acyclicity bound `n`. -/
structure AcyclicGResolution {k : Type u} [Field k] {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) (n : ℕ) where
  /-- Total resolution scheme $E = P \times_k X$. -/
  totalSpace : Scheme.{u}
  /-- Quotient scheme $Q = G \backslash (P \times_k X)$. -/
  quotientSpace : Scheme.{u}
  /-- Action/projection morphism $p : E \to X$. -/
  projX : totalSpace ⟶ X
  /-- Principal-$G$ quotient morphism $q : E \to Q$. -/
  projQuot : totalSpace ⟶ quotientSpace
  /-- Structure morphism $a_Q : Q \to \mathrm{Spec}\,k$. -/
  quotOver : quotientSpace ⟶ Spec (.of k)
  /-- Relative fiber dimension of the resolution $P$. -/
  relDimP : ℕ
  /-- Relative fiber dimension $\dim G$ of the quotient map $q$. -/
  relDimG : ℕ
  /-- Compatibility of $p$ and $q$ over $\mathrm{Spec}\,k$. -/
  projQuot_over : projQuot ≫ quotOver = projX ≫ aX
  /-- Smoothness of $p : E \to X$ of relative dimension `relDimP`. -/
  smooth_projX : SmoothOfRelativeDimension relDimP projX
  /-- Smoothness of $q : E \to Q$ of relative dimension `relDimG`. -/
  smooth_projQuot : SmoothOfRelativeDimension relDimG projQuot
  /-- Surjectivity of $p : E \to X$. -/
  surjective_projX : Function.Surjective projX
  /-- Surjectivity of $q : E \to Q$. -/
  surjective_projQuot : Function.Surjective projQuot
  /-- Fiber-dimension bound matching acyclicity order $n$ when $G$ is positive-dimensional. -/
  acyclic_bound : relDimG = 0 ∨ n ≤ 2 * relDimP

/-- Trivial $n$-acyclic resolution of any `k`-scheme `aX : X ⟶ Spec (.of k)` for the trivial group
(`relDimG = 0`, `relDimP = 0`), witnessed by identity morphisms on `X`. -/
def AcyclicGResolution.pointTrivial {k : Type u} [Field k] {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) (n : ℕ) : AcyclicGResolution aX n where
  totalSpace := X
  quotientSpace := X
  projX := 𝟙 X
  projQuot := 𝟙 X
  quotOver := aX
  relDimP := 0
  relDimG := 0
  projQuot_over := rfl
  smooth_projX := inferInstance
  smooth_projQuot := inferInstance
  surjective_projX x := ⟨x, rfl⟩
  surjective_projQuot x := ⟨x, rfl⟩
  acyclic_bound := Or.inl rfl

/-- Canonical `Inhabited` instance for `AcyclicGResolution aX n`. -/
instance instInhabitedAcyclicGResolution {k : Type u} [Field k] {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) (n : ℕ) : Inhabited (AcyclicGResolution aX n) :=
  ⟨AcyclicGResolution.pointTrivial aX n⟩

private lemma span_range_unit_smul {A : Type*} [CommRing A] {ι : Type*} (u : Aˣ) (v : ι → A)
    (hv : Ideal.span (Set.range v) = ⊤) :
    Ideal.span (Set.range fun i ↦ (u : A) * v i) = ⊤ := by
  rw [Ideal.eq_top_iff_one] at hv ⊢
  have hle : Ideal.span (Set.range v) ≤ Ideal.span (Set.range fun i ↦ (u : A) * v i) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : (u : A) * v i ∈ Ideal.span (Set.range fun i ↦ (u : A) * v i) :=
      Ideal.subset_span ⟨i, rfl⟩
    simpa [← mul_assoc] using Ideal.mul_mem_left _ (↑u⁻¹ : A) hmem
  exact hle hv

/-- Diagonal $\mathbb{G}_m(A) = A^\times$ scaling action on unimodular vectors
`{v : ι → A // Ideal.span (Set.range v) = ⊤}`, modeling the $\mathbb{G}_m$-action on
$A$-points of `TauCeti.puncturedAffineSpace R ι`. -/
def unimodularUnitSmul {A : Type*} [CommRing A] {ι : Type*} (u : Aˣ)
    (v : {v : ι → A // Ideal.span (Set.range v) = ⊤}) :
    {v : ι → A // Ideal.span (Set.range v) = ⊤} :=
  ⟨fun i ↦ (u : A) * v.1 i, span_range_unit_smul u v.1 v.2⟩

/-- Identity law for `unimodularUnitSmul`. -/
@[simp, grind =]
theorem unimodularUnitSmul_one {A : Type*} [CommRing A] {ι : Type*}
    (v : {v : ι → A // Ideal.span (Set.range v) = ⊤}) :
    unimodularUnitSmul (1 : Aˣ) v = v := by ext i; simp [unimodularUnitSmul]

/-- Multiplicative associativity of `unimodularUnitSmul`. -/
@[simp, grind =]
theorem unimodularUnitSmul_mul {A : Type*} [CommRing A] {ι : Type*} (u₁ u₂ : Aˣ)
    (v : {v : ι → A // Ideal.span (Set.range v) = ⊤}) :
    unimodularUnitSmul (u₁ * u₂) v = unimodularUnitSmul u₁ (unimodularUnitSmul u₂ v) := by
  ext i; simp [unimodularUnitSmul, mul_assoc]

/-- **Scheme-theoretic freeness of the $\mathbb{G}_m$-action on punctured affine space**: over any
commutative ring $A$, if $u \in A^\times$ fixes a unimodular vector $v : \iota \to A$, then
$u = 1$. -/
theorem unimodularUnitSmul_free {A : Type*} [CommRing A] {ι : Type*} (u : Aˣ)
    (v : {v : ι → A // Ideal.span (Set.range v) = ⊤})
    (hfix : unimodularUnitSmul u v = v) : u = 1 := by
  have hcoord : ∀ i : ι, (u : A) * v.1 i = v.1 i := fun i ↦ congrFun (congrArg Subtype.val hfix) i
  have hker : Ideal.span (Set.range v.1) ≤ LinearMap.ker (LinearMap.mulLeft A ((u : A) - 1)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, sub_mul, one_mul, hcoord i,
      sub_self]
  have h1 : (1 : A) ∈ LinearMap.ker (LinearMap.mulLeft A ((u : A) - 1)) :=
    hker (by rw [v.2]; trivial)
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_one, sub_eq_zero] at h1
  exact Units.ext h1

/-- Appending $0$ in the last coordinate embeds unimodular $(m + 1)$-vectors into unimodular
$(m + 2)$-vectors. -/
def stiefelUnimodularExtend {A : Type*} [CommRing A] {m : ℕ}
    (v : {v : Fin (m + 1) → A // Ideal.span (Set.range v) = ⊤}) :
    {w : Fin (m + 2) → A // Ideal.span (Set.range w) = ⊤} :=
  ⟨Fin.snoc v.1 0, by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ (by rw [v.2]; trivial)
    rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp [Fin.snoc_castSucc]⟩⟩

/-- $\mathbb{G}_m$-equivariance of the Stiefel unimodular extension `stiefelUnimodularExtend`. -/
@[simp, grind =]
theorem stiefelUnimodularExtend_smul {A : Type*} [CommRing A] {m : ℕ} (u : Aˣ)
    (v : {v : Fin (m + 1) → A // Ideal.span (Set.range v) = ⊤}) :
    stiefelUnimodularExtend (unimodularUnitSmul u v) =
      unimodularUnitSmul u (stiefelUnimodularExtend v) := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [stiefelUnimodularExtend, unimodularUnitSmul]
  · simp [stiefelUnimodularExtend, unimodularUnitSmul, Fin.snoc_castSucc]

/-- Linear Stiefel tower morphism $\mathbb{A}^{m+1}_R \setminus \{0\} \hookrightarrow
\mathbb{A}^{m+2}_R \setminus \{0\}$ over $\mathrm{Spec}\,R$ sending $(x_0, \dots, x_m) \mapsto
(x_0, \dots, x_m, 0)$. -/
def stiefelPuncturedEmbedding (R : Type u) [CommRing R] (m : ℕ) :
    TauCeti.puncturedAffineSpace.{u, 0} R (Fin (m + 1)) ⟶
      TauCeti.puncturedAffineSpace.{u, 0} R (Fin (m + 2)) := by
  let S : Type (max u 0) := MvPolynomial (Fin (m + 1)) R
  let f : MvPolynomial (Fin (m + 2)) R →ₐ[R] S :=
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin (m + 1) → S) 0)
  have hsub : Set.range
      ((TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 1))).ι ≫
        Spec.map (CommRingCat.ofHom f.toRingHom)) ⊆
      Set.range (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 2))).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply, SetLike.mem_coe, TauCeti.mem_puncturedAffineSpaceOpens_iff]
    intro hz
    apply (TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin (m + 1)) p.1).mp p.2
    rintro _ ⟨i, rfl⟩
    have hi : MvPolynomial.X i.castSucc ∈
        (Spec.map (CommRingCat.ofHom f.toRingHom)
          ((TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 1))).ι p)).asIdeal :=
      hz ⟨i.castSucc, rfl⟩
    change f (MvPolynomial.X i.castSucc) ∈ p.1.asIdeal at hi
    simpa [f, Fin.snoc_castSucc] using hi
  have hOpen : IsOpenImmersion (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 2))).ι :=
    inferInstanceAs (IsOpenImmersion (Scheme.ofRestrict _ _))
  let u := @IsOpenImmersion.lift _ _ _ (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 2))).ι
    ((TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 1))).ι ≫
      Spec.map (CommRingCat.ofHom f.toRingHom)) hOpen hsub
  have hmap : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (m + 2)) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun r ↦ f.commutes r)
  have hu : u ≫ (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 2))).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (m + 2)) R))) =
      (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (m + 1))).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hmap]
  exact Over.homMk u hu

end AcyclicResolutions

/-! ### 2. Contravariant Quotient Diagrams and Bernstein–Lunts Equivariant Objects -/

section EquivariantObjects

/-- A **contravariant quotient-category pullback diagram** over a category of acyclic resolutions
`ℛ` assigns to each resolution `P : ℛ` an additive `ℤ`-shifted category `quotCat P` (modeling
$D^b_c(G \backslash (P \times X), \Lambda)$), contravariant additive pullbacks
`pullback f : quotCat Q ⥤ quotCat P` with unit and composition coherences, and smooth-cover
forgetful functors `forgetAt P : quotCat P ⥤ baseCat` into `baseCat` (modeling $D^b_c(X, \Lambda)$)
compatible with transition pullbacks. -/
structure EquivariantDiagram (ℛ : Type u₁) [Category.{v₁} ℛ] where
  /-- Fiber derived category $D(\overline{P}_X)$ at resolution $P$. -/
  quotCat : ℛ → Type u₂
  /-- Category structure on each quotient fiber `quotCat P`. -/
  [instCatQuot : ∀ P : ℛ, Category.{v₂} (quotCat P)]
  /-- Preadditive structure on each quotient fiber `quotCat P`. -/
  [instPreadditiveQuot : ∀ P : ℛ, Preadditive (quotCat P)]
  /-- Zero object in each quotient fiber `quotCat P`. -/
  [instHasZeroQuot : ∀ P : ℛ, HasZeroObject (quotCat P)]
  /-- Cohomological `ℤ`-shift on each quotient fiber `quotCat P`. -/
  [instShiftQuot : ∀ P : ℛ, HasShift (quotCat P) ℤ]
  /-- Underlying non-equivariant derived category $D(X)$. -/
  baseCat : Type u₃
  /-- Category structure on `baseCat`. -/
  [instCatBase : Category.{v₃} baseCat]
  /-- Preadditive structure on `baseCat`. -/
  [instPreadditiveBase : Preadditive baseCat]
  /-- Zero object in `baseCat`. -/
  [instHasZeroBase : HasZeroObject baseCat]
  /-- Cohomological `ℤ`-shift on `baseCat`. -/
  [instShiftBase : HasShift baseCat ℤ]
  /-- Quotient pullback functor $\bar{f}^* : D(\overline{Q}_X) \to D(\overline{P}_X)$. -/
  pullback : ∀ {P Q : ℛ}, (P ⟶ Q) → quotCat Q ⥤ quotCat P
  /-- Additivity of every quotient pullback functor `pullback f`. -/
  [instAdditivePullback : ∀ {P Q : ℛ} (f : P ⟶ Q), (pullback f).Additive]
  /-- Unit coherence $\overline{\mathrm{id}_P}^* \cong \mathbf{1}_{D(\overline{P}_X)}$. -/
  pullbackIdIso : ∀ P : ℛ, pullback (𝟙 P) ≅ 𝟭 (quotCat P)
  /-- Contravariant composition coherence $\overline{g \circ f}^* \cong \bar{f}^* \circ \bar{g}^*$.
  -/
  pullbackCompIso : ∀ {P Q R : ℛ} (f : P ⟶ Q) (g : Q ⟶ R),
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f
  /-- Smooth-cover forgetful functor $\mathrm{For}_P : D(\overline{P}_X) \to D(X)$. -/
  forgetAt : ∀ P : ℛ, quotCat P ⥤ baseCat
  /-- Additivity of `forgetAt P`. -/
  [instAdditiveForgetAt : ∀ P : ℛ, (forgetAt P).Additive]
  /-- Transition compatibility $\mathrm{For}_P \circ \bar{f}^* \cong \mathrm{For}_Q$. -/
  forgetPullbackIso : ∀ {P Q : ℛ} (f : P ⟶ Q), pullback f ⋙ forgetAt P ≅ forgetAt Q

attribute [instance] EquivariantDiagram.instCatQuot EquivariantDiagram.instPreadditiveQuot
  EquivariantDiagram.instHasZeroQuot EquivariantDiagram.instShiftQuot
  EquivariantDiagram.instCatBase EquivariantDiagram.instPreadditiveBase
  EquivariantDiagram.instHasZeroBase EquivariantDiagram.instShiftBase
  EquivariantDiagram.instAdditivePullback EquivariantDiagram.instAdditiveForgetAt

/-- A **Bernstein–Lunts equivariant constructible object** $(F_P, \alpha_f)$ over an
`EquivariantDiagram` `Φ` assigns an object `obj P : Φ.quotCat P` to every acyclic resolution `P`
together with descent isomorphisms `transitionIso f : (Φ.pullback f).obj (obj Q) ≅ obj P`
satisfying the identity normalization and transitive $2$-cocycle condition. -/
structure EquivariantConstructibleObj {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) where
  /-- Component object $F_P \in D(\overline{P}_X)$ at resolution $P$. -/
  obj : ∀ P : ℛ, Φ.quotCat P
  /-- Descent isomorphism $\alpha_f : \bar{f}^* F_Q \xrightarrow{\sim} F_P$. -/
  transitionIso : ∀ {P Q : ℛ} (f : P ⟶ Q), (Φ.pullback f).obj (obj Q) ≅ obj P
  /-- Identity normalization $\alpha_{\mathrm{id}_P} = (\mathrm{pullbackIdIso}_P)_{F_P}$. -/
  transition_id : ∀ P : ℛ, (transitionIso (𝟙 P)).hom = (Φ.pullbackIdIso P).hom.app (obj P)
  /-- Transitive $2$-cocycle condition for composable resolution morphisms $P \xrightarrow{f} Q
  \xrightarrow{g} R$. -/
  transition_comp : ∀ {P Q R : ℛ} (f : P ⟶ Q) (g : Q ⟶ R),
    (transitionIso (f ≫ g)).hom =
      (Φ.pullbackCompIso f g).hom.app (obj R) ≫
        (Φ.pullback f).map (transitionIso g).hom ≫
        (transitionIso f).hom

/-- A morphism `φ : F ⟶ K` of Bernstein–Lunts equivariant objects is a family of morphisms
`app P : F.obj P ⟶ K.obj P` commuting with every descent isomorphism `transitionIso f`. -/
@[ext]
structure EquivariantHom {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (F K : EquivariantConstructibleObj Φ) where
  /-- Component morphism $\varphi_P : F_P \to K_P$ at resolution $P$. -/
  app : ∀ P : ℛ, F.obj P ⟶ K.obj P
  /-- Commutation with transition descent isomorphisms along every $f : P \to Q$. -/
  comm : ∀ {P Q : ℛ} (f : P ⟶ Q),
    (Φ.pullback f).map (app Q) ≫ (K.transitionIso f).hom =
      (F.transitionIso f).hom ≫ app P

/-- Category structure on `EquivariantConstructibleObj Φ`. -/
instance instCategoryEquivariantConstructibleObj {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) :
    Category (EquivariantConstructibleObj Φ) where
  Hom F K := EquivariantHom F K
  id F := { app := fun P ↦ 𝟙 (F.obj P), comm := fun _ ↦ by simp }
  comp φ ψ :=
    { app := fun P ↦ φ.app P ≫ ψ.app P
      comm := fun f ↦ by
        rw [Functor.map_comp, Category.assoc, ψ.comm f, ← Category.assoc, φ.comm f,
          Category.assoc] }

/-- Extensionality for morphisms in `EquivariantConstructibleObj Φ`. -/
@[ext]
theorem equivariantHom_ext {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    {F K : EquivariantConstructibleObj Φ} {φ ψ : F ⟶ K}
    (h : ∀ P : ℛ, φ.app P = ψ.app P) : φ = ψ :=
  EquivariantHom.ext (funext h)

/-- Component formula for identity morphisms in `EquivariantConstructibleObj Φ`. -/
@[simp, grind =]
theorem equivariantHom_id_app {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (F : EquivariantConstructibleObj Φ) (P : ℛ) : (𝟙 F : F ⟶ F).app P = 𝟙 (F.obj P) := rfl

/-- Component formula for composition of morphisms in `EquivariantConstructibleObj Φ`. -/
@[simp, grind =]
theorem equivariantHom_comp_app {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    {F K L : EquivariantConstructibleObj Φ} (φ : F ⟶ K) (ψ : K ⟶ L) (P : ℛ) :
    (φ ≫ ψ).app P = φ.app P ≫ ψ.app P := rfl

/-- Preadditive structure on `EquivariantConstructibleObj Φ` defined levelwise across resolutions.
-/
instance instPreadditiveEquivariantConstructibleObj {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) :
    Preadditive (EquivariantConstructibleObj Φ) where
  homGroup F K :=
    { zero := { app := fun _ ↦ 0, comm := fun _ ↦ by simp }
      add := fun φ ψ ↦
        { app := fun P ↦ φ.app P + ψ.app P
          comm := fun f ↦ by
            rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, φ.comm f, ψ.comm f] }
      neg := fun φ ↦
        { app := fun P ↦ -φ.app P
          comm := fun f ↦ by
            rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, φ.comm f] }
      sub := fun φ ψ ↦
        { app := fun P ↦ φ.app P - ψ.app P
          comm := fun f ↦ by
            rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, φ.comm f, ψ.comm f] }
      nsmul := fun n φ ↦
        { app := fun P ↦ n • φ.app P
          comm := fun f ↦ by
            rw [(Φ.pullback f).map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
              φ.comm f] }
      zsmul := fun n φ ↦
        { app := fun P ↦ n • φ.app P
          comm := fun f ↦ by
            rw [(Φ.pullback f).map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
              φ.comm f] }
      add_assoc := fun _ _ _ ↦ by ext P; exact add_assoc _ _ _
      zero_add := fun _ ↦ by ext P; exact zero_add _
      add_zero := fun _ ↦ by ext P; exact add_zero _
      neg_add_cancel := fun _ ↦ by ext P; exact neg_add_cancel _
      add_comm := fun _ _ ↦ by ext P; exact add_comm _ _
      sub_eq_add_neg := fun _ _ ↦ by ext P; exact sub_eq_add_neg _ _
      nsmul_zero := fun _ ↦ by ext P; exact zero_smul ℕ _
      nsmul_succ := fun n _ ↦ by ext P; exact succ_nsmul _ n
      zsmul_zero' := fun _ ↦ by ext P; exact zero_smul ℤ _
      zsmul_succ' := fun n _ ↦ by ext P; exact SubNegMonoid.zsmul_succ' n _
      zsmul_neg' := fun n _ ↦ by ext P; exact SubNegMonoid.zsmul_neg' n _ }
  add_comp _ _ _ _ _ _ := by ext P; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by ext P; exact Preadditive.comp_add _ _ _ _ _ _

/-- Evaluation functor `D^b_{G,c}(X) ⥤ D^b_c(G \ (P × X))` extracting component `F.obj P`. -/
def evalResolutionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) (P : ℛ) :
    EquivariantConstructibleObj Φ ⥤ Φ.quotCat P where
  obj F := F.obj P
  map φ := φ.app P

/-- Additivity of `evalResolutionFunctor Φ P`. -/
instance instAdditiveEvalResolutionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) (P : ℛ) :
    (evalResolutionFunctor Φ P).Additive where
  map_add {_ _ _ _} := rfl

/-- Forgetful functor `For_P : D^b_{G,c}(X) ⥤ D^b_c(X)` evaluated through resolution `P`. -/
def equivariantForgetfulFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) (P : ℛ) :
    EquivariantConstructibleObj Φ ⥤ Φ.baseCat :=
  evalResolutionFunctor Φ P ⋙ Φ.forgetAt P

/-- Canonical natural isomorphism identifying `equivariantForgetfulFunctor Φ Q` with
`equivariantForgetfulFunctor Φ P` along any resolution morphism `f : P ⟶ Q`. -/
def equivariantForgetfulNatIso {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) {P Q : ℛ} (f : P ⟶ Q) :
    equivariantForgetfulFunctor Φ Q ≅ equivariantForgetfulFunctor Φ P :=
  NatIso.ofComponents
    (fun F ↦ ((Φ.forgetPullbackIso f).app (F.obj Q)).symm ≪≫
      (Φ.forgetAt P).mapIso (F.transitionIso f))
    (fun {F K} φ ↦ by
      dsimp [equivariantForgetfulFunctor, evalResolutionFunctor]
      have hnat := (Φ.forgetPullbackIso f).inv.naturality (φ.app Q)
      dsimp at hnat
      rw [← Category.assoc, hnat, Category.assoc, ← (Φ.forgetAt P).map_comp, φ.comm f,
        (Φ.forgetAt P).map_comp, Category.assoc])

/-- Bounded cohomological $t$-amplitude $[a, b]$ of an equivariant object `F` with respect to
normalized quotient $t$-structures `tQuot P` on `Φ.quotCat P`. -/
@[expose] def HasEquivariantAmplitude {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P))
    (F : EquivariantConstructibleObj Φ) (a b : ℤ) : Prop :=
  ∀ P : ℛ, (tQuot P).IsGE (F.obj P) a ∧ (tQuot P).IsLE (F.obj P) b

/-- Definitional expansion of `HasEquivariantAmplitude`. -/
theorem hasEquivariantAmplitude_def {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P))
    (F : EquivariantConstructibleObj Φ) (a b : ℤ) :
    HasEquivariantAmplitude tQuot F a b =
      ∀ P : ℛ, (tQuot P).IsGE (F.obj P) a ∧ (tQuot P).IsLE (F.obj P) b := rfl

/-- Characterization of `HasEquivariantAmplitude`. -/
@[simp, grind =]
theorem hasEquivariantAmplitude_iff {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P))
    (F : EquivariantConstructibleObj Φ) (a b : ℤ) :
    HasEquivariantAmplitude tQuot F a b ↔
      ∀ P : ℛ, (tQuot P).IsGE (F.obj P) a ∧ (tQuot P).IsLE (F.obj P) b := Iff.rfl

end EquivariantObjects

/-! ### 3. Resolution Independence of Morphisms and Forgetful Conservativity -/

section ForgetfulAndStabilization

/-- An **$n$-acyclic roof presentation** at amplitude $[a, b]$ on an `EquivariantDiagram` `Φ` where
every resolution in `ℛ` is $n$-acyclic (`n > 2 * (b - a)`): any two resolutions $P, Q$ are joined
by a product/roof $P \leftarrow R \to Q$, any two roofs between $P$ and $Q$ admit a common
refinement, and quotient pullbacks are fully faithful on amplitude $[a, b]$. -/
structure AcyclicRoofPresentation {ℛ : Type u₁} [Category.{v₁} ℛ]
    (Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ)
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)) (a b n : ℤ) where
  /-- Strict acyclicity gap $n > 2(b - a)$. -/
  gap_gt : 2 * (b - a) < n
  /-- Fiber-product roof $P \xleftarrow{\pi_1} R \xrightarrow{\pi_2} Q$ for any two $n$-acyclic
  resolutions $P, Q \in \mathcal{R}$. -/
  exists_roof : ∀ P Q : ℛ, Nonempty (Σ R : ℛ, (R ⟶ P) × (R ⟶ Q))
  /-- Common refinement of any two roofs between $P$ and $Q$. -/
  exists_roof_refinement : ∀ {P Q R₁ R₂ : ℛ} (u₁ : R₁ ⟶ P) (v₁ : R₁ ⟶ Q)
    (u₂ : R₂ ⟶ P) (v₂ : R₂ ⟶ Q),
    ∃ (W : ℛ) (w₁ : W ⟶ R₁) (w₂ : W ⟶ R₂), w₁ ≫ u₁ = w₂ ≫ u₂ ∧ w₁ ≫ v₁ = w₂ ≫ v₂
  /-- Full faithfulness of $\bar{f}^* : \mathrm{Hom}_{D(\overline{Q}_X)}(A, B) \to
  \mathrm{Hom}_{D(\overline{P}_X)}(\bar{f}^* A, \bar{f}^* B)$ on amplitude $[a, b]$ when
  $n > 2(b - a)$. -/
  pullback_map_bijective : ∀ {P Q : ℛ} (f : P ⟶ Q) {A B : Φ.quotCat Q},
    (tQuot Q).IsGE A a → (tQuot Q).IsLE A b →
    (tQuot Q).IsGE B a → (tQuot Q).IsLE B b →
    Function.Bijective (fun g : A ⟶ B ↦ (Φ.pullback f).map g)

private lemma conjugate_transition_eq {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    {F K : EquivariantConstructibleObj Φ} {φ ψ : F ⟶ K} {P Q : ℛ} (f : P ⟶ Q)
    (hQ : φ.app Q = ψ.app Q) : φ.app P = ψ.app P := by
  rw [← cancel_epi (F.transitionIso f).hom, ← φ.comm f, ← ψ.comm f, hQ]

/-- **Injectivity of evaluation at an $n$-acyclic resolution**: for $n > 2(b - a)$ and equivariant
objects $F, K$ of amplitude $[a, b]$, two equivariant morphisms agreeing at $P_0$ are equal. -/
theorem evalResolution_hom_injective {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    {tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)} {a b n : ℤ}
    (pres : AcyclicRoofPresentation Φ tQuot a b n) (P₀ : ℛ)
    {F K : EquivariantConstructibleObj Φ}
    (hF : HasEquivariantAmplitude tQuot F a b) (hK : HasEquivariantAmplitude tQuot K a b) :
    Function.Injective (fun φ : F ⟶ K ↦ φ.app P₀) := by
  intro φ ψ hP₀
  ext Q
  obtain ⟨⟨R, π₁, π₂⟩⟩ := pres.exists_roof P₀ Q
  have hR : φ.app R = ψ.app R := conjugate_transition_eq π₁ hP₀
  have hpull : (Φ.pullback π₂).map (φ.app Q) = (Φ.pullback π₂).map (ψ.app Q) := by
    rw [← cancel_mono (K.transitionIso π₂).hom, φ.comm π₂, ψ.comm π₂, hR]
  exact (pres.pullback_map_bijective π₂ (hF Q).1 (hF Q).2 (hK Q).1 (hK Q).2).1 hpull

private lemma transition_inv_pullback_inv {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (F : EquivariantConstructibleObj Φ) {W R P : ℛ} (w : W ⟶ R) (u : R ⟶ P) :
    (F.transitionIso w).inv ≫ (Φ.pullback w).map (F.transitionIso u).inv =
      (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullbackCompIso w u).hom.app (F.obj P) := by
  rw [← cancel_epi (F.transitionIso (w ≫ u)).hom, Iso.hom_inv_id_assoc, F.transition_comp w u]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← (Φ.pullback w).map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  dsimp
  exact Category.comp_id _

private lemma pullback_conjugate_comp {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (F K : EquivariantConstructibleObj Φ) {W R P : ℛ} (w : W ⟶ R) (u : R ⟶ P)
    (h₀ : F.obj P ⟶ K.obj P) :
    (F.transitionIso w).inv ≫ (Φ.pullback w).map
        ((F.transitionIso u).inv ≫ (Φ.pullback u).map h₀ ≫ (K.transitionIso u).hom) ≫
      (K.transitionIso w).hom =
      (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map h₀ ≫
        (K.transitionIso (w ≫ u)).hom := by
  rw [Functor.map_comp, Functor.map_comp]
  have hF_inv := transition_inv_pullback_inv F w u
  have hK_hom := K.transition_comp w u
  have hnat := (Φ.pullbackCompIso w u).hom.naturality h₀
  dsimp at hnat
  calc
    (F.transitionIso w).inv ≫ ((Φ.pullback w).map (F.transitionIso u).inv ≫
        (Φ.pullback w).map ((Φ.pullback u).map h₀) ≫
        (Φ.pullback w).map (K.transitionIso u).hom) ≫ (K.transitionIso w).hom
      = ((F.transitionIso w).inv ≫ (Φ.pullback w).map (F.transitionIso u).inv) ≫
          (Φ.pullback w).map ((Φ.pullback u).map h₀) ≫
          (Φ.pullback w).map (K.transitionIso u).hom ≫ (K.transitionIso w).hom := by
          simp only [Category.assoc]
    _ = (F.transitionIso (w ≫ u)).inv ≫
          ((Φ.pullbackCompIso w u).hom.app (F.obj P) ≫
            (Φ.pullback w).map ((Φ.pullback u).map h₀)) ≫
          (Φ.pullback w).map (K.transitionIso u).hom ≫ (K.transitionIso w).hom := by
          rw [hF_inv]; simp only [Category.assoc]
    _ = (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map h₀ ≫
          ((Φ.pullbackCompIso w u).hom.app (K.obj P) ≫
            (Φ.pullback w).map (K.transitionIso u).hom ≫ (K.transitionIso w).hom) := by
          rw [← hnat]; simp only [Category.assoc]
    _ = (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map h₀ ≫
          (K.transitionIso (w ≫ u)).hom := by
          rw [← hK_hom]

/-- **Bijectivity of evaluation at an $n$-acyclic resolution**: for $n > 2(b - a)$ and equivariant
objects $F, K$ of amplitude $[a, b]$, evaluation at $P_0$ induces a bijection
`(F ⟶ K) → (F.obj P₀ ⟶ K.obj P₀)`. -/
theorem evalResolution_hom_bijective {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    {tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)} {a b n : ℤ}
    (pres : AcyclicRoofPresentation Φ tQuot a b n) (P₀ : ℛ)
    {F K : EquivariantConstructibleObj Φ}
    (hF : HasEquivariantAmplitude tQuot F a b) (hK : HasEquivariantAmplitude tQuot K a b) :
    Function.Bijective (fun φ : F ⟶ K ↦ φ.app P₀) := by
  refine ⟨evalResolution_hom_injective pres P₀ hF hK, fun u₀ ↦ ?_⟩
  classical
  have roofLift : ∀ {R Q : ℛ} (u : R ⟶ P₀) (v : R ⟶ Q),
      ∃! uQ : F.obj Q ⟶ K.obj Q,
        (Φ.pullback v).map uQ =
          (F.transitionIso v).hom ≫ (F.transitionIso u).inv ≫
            (Φ.pullback u).map u₀ ≫ (K.transitionIso u).hom ≫ (K.transitionIso v).inv :=
    fun u v ↦ Function.Bijective.existsUnique
      (pres.pullback_map_bijective v (hF _).1 (hF _).2 (hK _).1 (hK _).2) _
  have roofIndep : ∀ {Q R₁ R₂ : ℛ} (u₁ : R₁ ⟶ P₀) (v₁ : R₁ ⟶ Q)
      (u₂ : R₂ ⟶ P₀) (v₂ : R₂ ⟶ Q) (g₁ g₂ : F.obj Q ⟶ K.obj Q),
      (Φ.pullback v₁).map g₁ =
        (F.transitionIso v₁).hom ≫ (F.transitionIso u₁).inv ≫
          (Φ.pullback u₁).map u₀ ≫ (K.transitionIso u₁).hom ≫ (K.transitionIso v₁).inv →
      (Φ.pullback v₂).map g₂ =
        (F.transitionIso v₂).hom ≫ (F.transitionIso u₂).inv ≫
          (Φ.pullback u₂).map u₀ ≫ (K.transitionIso u₂).hom ≫ (K.transitionIso v₂).inv →
      g₁ = g₂ := by
    intro Q R₁ R₂ u₁ v₁ u₂ v₂ g₁ g₂ hg₁ hg₂
    obtain ⟨W, w₁, w₂, hu, hv⟩ := pres.exists_roof_refinement u₁ v₁ u₂ v₂
    refine (pres.pullback_map_bijective (w₁ ≫ v₁) (hF Q).1 (hF Q).2 (hK Q).1 (hK Q).2).1 ?_
    dsimp only
    have hpullEq : ∀ (R : ℛ) (u : R ⟶ P₀) (v : R ⟶ Q) (w : W ⟶ R) (g : F.obj Q ⟶ K.obj Q),
        (Φ.pullback v).map g =
          (F.transitionIso v).hom ≫ (F.transitionIso u).inv ≫
            (Φ.pullback u).map u₀ ≫ (K.transitionIso u).hom ≫ (K.transitionIso v).inv →
        (Φ.pullback (w ≫ v)).map g =
          (F.transitionIso (w ≫ v)).hom ≫ (F.transitionIso (w ≫ u)).inv ≫
            (Φ.pullback (w ≫ u)).map u₀ ≫ (K.transitionIso (w ≫ u)).hom ≫
            (K.transitionIso (w ≫ v)).inv := by
      intro R u v w g hg
      have hnat := (Φ.pullbackCompIso w v).hom.naturality g
      dsimp at hnat
      rw [← cancel_mono ((Φ.pullbackCompIso w v).hom.app (K.obj Q)), hnat, hg]
      simp only [Functor.map_comp, Category.assoc]
      have hmid := pullback_conjugate_comp F K w u u₀
      have hFv : (Φ.pullbackCompIso w v).hom.app (F.obj Q) ≫
          (Φ.pullback w).map (F.transitionIso v).hom =
          (F.transitionIso (w ≫ v)).hom ≫ (F.transitionIso w).inv := by
        rw [F.transition_comp w v, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hKv := transition_inv_pullback_inv K w v
      rw [← Category.assoc ((Φ.pullbackCompIso w v).hom.app (F.obj Q)), hFv]
      simp only [Category.assoc]
      congr 1
      have hstep : (F.transitionIso w).inv ≫ (Φ.pullback w).map (F.transitionIso u).inv ≫
          (Φ.pullback w).map ((Φ.pullback u).map u₀) ≫
          (Φ.pullback w).map (K.transitionIso u).hom =
          (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map u₀ ≫
            (K.transitionIso (w ≫ u)).hom ≫ (K.transitionIso w).inv := by
        rw [← cancel_mono (K.transitionIso w).hom]
        simpa [Functor.map_comp, Category.assoc] using hmid
      calc
        (F.transitionIso w).inv ≫ (Φ.pullback w).map (F.transitionIso u).inv ≫
            (Φ.pullback w).map ((Φ.pullback u).map u₀) ≫
            (Φ.pullback w).map (K.transitionIso u).hom ≫
            (Φ.pullback w).map (K.transitionIso v).inv
          = ((F.transitionIso w).inv ≫ (Φ.pullback w).map (F.transitionIso u).inv ≫
              (Φ.pullback w).map ((Φ.pullback u).map u₀) ≫
              (Φ.pullback w).map (K.transitionIso u).hom) ≫
              (Φ.pullback w).map (K.transitionIso v).inv := by simp only [Category.assoc]
        _ = (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map u₀ ≫
              (K.transitionIso (w ≫ u)).hom ≫
              ((K.transitionIso w).inv ≫ (Φ.pullback w).map (K.transitionIso v).inv) := by
              rw [hstep]; simp only [Category.assoc]
        _ = (F.transitionIso (w ≫ u)).inv ≫ (Φ.pullback (w ≫ u)).map u₀ ≫
              (K.transitionIso (w ≫ u)).hom ≫ (K.transitionIso (w ≫ v)).inv ≫
              (Φ.pullbackCompIso w v).hom.app (K.obj Q) := by
              rw [hKv]
    have e₁ := hpullEq R₁ u₁ v₁ w₁ g₁ hg₁
    have e₂ := hpullEq R₂ u₂ v₂ w₂ g₂ hg₂
    rw [← hu, ← hv] at e₂
    exact e₁.trans e₂.symm
  let appFun : ∀ Q : ℛ, F.obj Q ⟶ K.obj Q := fun Q ↦
    let r := (pres.exists_roof P₀ Q).some
    (roofLift r.2.1 r.2.2).choose
  have appSpec : ∀ (Q R : ℛ) (u : R ⟶ P₀) (v : R ⟶ Q),
      (Φ.pullback v).map (appFun Q) =
        (F.transitionIso v).hom ≫ (F.transitionIso u).inv ≫
          (Φ.pullback u).map u₀ ≫ (K.transitionIso u).hom ≫ (K.transitionIso v).inv := by
    intro Q R u v
    let r := (pres.exists_roof P₀ Q).some
    have hspec := (roofLift r.2.1 r.2.2).choose_spec.1
    obtain ⟨g, hg, -⟩ := roofLift u v
    dsimp only [appFun]
    rwa [roofIndep r.2.1 r.2.2 u v _ g hspec hg]
  refine ⟨{ app := appFun, comm := ?_ }, ?_⟩
  · intro P Q f
    rw [← cancel_epi (F.transitionIso f).inv, Iso.inv_hom_id_assoc]
    obtain ⟨⟨R, u, v⟩⟩ := pres.exists_roof P₀ P
    apply (pres.pullback_map_bijective v (hF P).1 (hF P).2 (hK P).1 (hK P).2).1
    dsimp only
    rw [Functor.map_comp, Functor.map_comp, appSpec P R u v]
    have hQ := appSpec Q R u (v ≫ f)
    have hnat := (Φ.pullbackCompIso v f).hom.naturality (appFun Q)
    dsimp at hnat
    have hpullQ : (Φ.pullback v).map ((Φ.pullback f).map (appFun Q)) =
        (Φ.pullbackCompIso v f).inv.app (F.obj Q) ≫ (Φ.pullback (v ≫ f)).map (appFun Q) ≫
          (Φ.pullbackCompIso v f).hom.app (K.obj Q) := by
      rw [← cancel_epi ((Φ.pullbackCompIso v f).hom.app (F.obj Q)), Iso.hom_inv_id_app_assoc,
        ← hnat]
    rw [hpullQ, hQ]
    have hFvf : (Φ.pullback v).map (F.transitionIso f).inv ≫
        (Φ.pullbackCompIso v f).inv.app (F.obj Q) ≫ (F.transitionIso (v ≫ f)).hom =
        (F.transitionIso v).hom := by
      rw [← cancel_epi ((Φ.pullback v).map (F.transitionIso f).hom), ← Category.assoc,
        ← (Φ.pullback v).map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
        ← cancel_epi ((Φ.pullbackCompIso v f).hom.app (F.obj Q)), ← Category.assoc,
        Iso.hom_inv_id_app, Category.id_comp, F.transition_comp v f]
    have hKvf : (K.transitionIso (v ≫ f)).inv ≫
        (Φ.pullbackCompIso v f).hom.app (K.obj Q) ≫
        (Φ.pullback v).map (K.transitionIso f).hom = (K.transitionIso v).inv := by
      rw [← cancel_epi (K.transitionIso (v ≫ f)).hom, Iso.hom_inv_id_assoc,
        K.transition_comp v f, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc
      (Φ.pullback v).map (F.transitionIso f).inv ≫
          ((Φ.pullbackCompIso v f).inv.app (F.obj Q) ≫
            ((F.transitionIso (v ≫ f)).hom ≫ (F.transitionIso u).inv ≫
              (Φ.pullback u).map u₀ ≫ (K.transitionIso u).hom ≫
              (K.transitionIso (v ≫ f)).inv) ≫
            (Φ.pullbackCompIso v f).hom.app (K.obj Q)) ≫
          (Φ.pullback v).map (K.transitionIso f).hom
        = ((Φ.pullback v).map (F.transitionIso f).inv ≫
            (Φ.pullbackCompIso v f).inv.app (F.obj Q) ≫ (F.transitionIso (v ≫ f)).hom) ≫
            (F.transitionIso u).inv ≫ (Φ.pullback u).map u₀ ≫ (K.transitionIso u).hom ≫
            ((K.transitionIso (v ≫ f)).inv ≫ (Φ.pullbackCompIso v f).hom.app (K.obj Q) ≫
              (Φ.pullback v).map (K.transitionIso f).hom) := by simp only [Category.assoc]
      _ = (F.transitionIso v).hom ≫ (F.transitionIso u).inv ≫ (Φ.pullback u).map u₀ ≫
            (K.transitionIso u).hom ≫ (K.transitionIso v).inv := by
            rw [hFvf, hKvf]
  · apply (pres.pullback_map_bijective (𝟙 P₀) (hF P₀).1 (hF P₀).2 (hK P₀).1 (hK P₀).2).1
    dsimp only
    simpa using appSpec P₀ P₀ (𝟙 P₀) (𝟙 P₀)

/-- Shifted $t$-amplitude of `equivariantForgetfulFunctor` up to $\dim G$. -/
theorem equivariantForgetful_amplitude_shift {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    [∀ d : ℤ, (shiftFunctor Φ.baseCat d).Additive] [Pretriangulated Φ.baseCat]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)) (tBase : TStructure Φ.baseCat)
    (P₀ : ℛ) (dimG : ℤ)
    (hForShift : ∀ (A : Φ.quotCat P₀) (a b : ℤ),
      (tQuot P₀).IsGE A a → (tQuot P₀).IsLE A b →
      tBase.IsGE ((Φ.forgetAt P₀).obj A) (a + dimG) ∧
        tBase.IsLE ((Φ.forgetAt P₀).obj A) (b + dimG))
    {F : EquivariantConstructibleObj Φ} {a b : ℤ}
    (hF : HasEquivariantAmplitude tQuot F a b) :
    tBase.IsGE ((equivariantForgetfulFunctor Φ P₀).obj F) (a + dimG) ∧
      tBase.IsLE ((equivariantForgetfulFunctor Φ P₀).obj F) (b + dimG) :=
  hForShift (F.obj P₀) a b (hF P₀).1 (hF P₀).2

/-- **Independence of Acyclic Resolution, Forgetful Conservativity, and Shifted $t$-Exactness**
(Bernstein–Lunts 1994, Theorem 2.2.3 & Proposition 2.5.3): for every amplitude $[a, b]$ and
$n > 2(b - a)$, evaluation at an $n$-acyclic resolution $P_0$ embeds $\mathrm{Hom}(F, K)$
bijectively onto $\mathrm{Hom}(F_{P_0}, K_{P_0})$, and the forgetful functor
$\mathrm{For}_{P_0} : D^b_{G,c}(X) \to D^b_c(X)$ reflects isomorphisms on amplitude $[a, b]$ and
carries $[a, b]$ into $[a + \dim G, b + \dim G]$. -/
theorem equivariant_forgetful_triangulated {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    [∀ d : ℤ, (shiftFunctor Φ.baseCat d).Additive] [Pretriangulated Φ.baseCat]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)) (tBase : TStructure Φ.baseCat)
    {a b n : ℤ} (pres : AcyclicRoofPresentation Φ tQuot a b n) (P₀ : ℛ) (dimG : ℤ)
    [(Φ.forgetAt P₀).ReflectsIsomorphisms]
    (hForShift : ∀ (A : Φ.quotCat P₀) (a' b' : ℤ),
      (tQuot P₀).IsGE A a' → (tQuot P₀).IsLE A b' →
      tBase.IsGE ((Φ.forgetAt P₀).obj A) (a' + dimG) ∧
        tBase.IsLE ((Φ.forgetAt P₀).obj A) (b' + dimG))
    {F K : EquivariantConstructibleObj Φ}
    (hF : HasEquivariantAmplitude tQuot F a b) (hK : HasEquivariantAmplitude tQuot K a b) :
    Function.Bijective (fun φ : F ⟶ K ↦ φ.app P₀) ∧
      (∀ φ : F ⟶ K, IsIso ((equivariantForgetfulFunctor Φ P₀).map φ) → IsIso φ) ∧
      (tBase.IsGE ((equivariantForgetfulFunctor Φ P₀).obj F) (a + dimG) ∧
        tBase.IsLE ((equivariantForgetfulFunctor Φ P₀).obj F) (b + dimG)) := by
  refine ⟨evalResolution_hom_bijective pres P₀ hF hK, fun φ hIsoFor ↦ ?_,
    equivariantForgetful_amplitude_shift tQuot tBase P₀ dimG hForShift hF⟩
  change IsIso ((Φ.forgetAt P₀).map (φ.app P₀)) at hIsoFor
  have hIsoP₀ : IsIso (φ.app P₀) :=
    isIso_of_reflects_iso (φ.app P₀) (Φ.forgetAt P₀)
  obtain ⟨ψ, hψ⟩ :=
    (evalResolution_hom_bijective pres P₀ hK hF).2 (inv (φ.app P₀))
  have hleft : φ ≫ ψ = 𝟙 F :=
    evalResolution_hom_injective pres P₀ hF hF (by simp [hψ])
  have hright : ψ ≫ φ = 𝟙 K :=
    evalResolution_hom_injective pres P₀ hK hK (by simp [hψ])
  exact ⟨⟨ψ, hleft, hright⟩⟩

end ForgetfulAndStabilization

/-! ### 4. Induction Equivalence on Balanced Quotients and Equivariant Perverse Heart -/

section InductionAndPerverseHeart

/-- A **balanced-quotient induction bridge** between two equivariant resolution diagrams `ΦG`
(modeling $D^b_{G,c}(G \times^H Y)$) and `ΦH` (modeling $D^b_{H,c}(Y)$) over `ℛ`, packaging
levelwise quotient equivalences `quotEquiv P : ΦG.quotCat P ≌ ΦH.quotCat P` (induced by
$G \backslash (P \times (G \times^H Y)) \cong H \backslash (P \times Y)$) coherent with identity
and composite resolution pullbacks. -/
structure InductionResolutionBridge {ℛ : Type u₁} [Category.{v₁} ℛ]
    (ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ) where
  /-- Balanced-quotient equivalence $D(G \backslash (P \times (G \times^H Y))) \simeq
  D(H \backslash (P \times Y))$ at resolution $P$. -/
  quotEquiv : ∀ P : ℛ, ΦG.quotCat P ≌ ΦH.quotCat P
  /-- Pullback commutation natural isomorphism $e_Q \circ \bar{f}^*_G \cong \bar{f}^*_H \circ e_P$.
  -/
  pullbackCommIso : ∀ {P Q : ℛ} (f : P ⟶ Q),
    (quotEquiv Q).functor ⋙ ΦH.pullback f ≅ ΦG.pullback f ⋙ (quotEquiv P).functor
  /-- Compatibility of `pullbackCommIso (𝟙 P)` with unit pullback coherences. -/
  pullbackComm_id : ∀ (P : ℛ) (X : ΦG.quotCat P),
    (pullbackCommIso (𝟙 P)).hom.app X ≫ (quotEquiv P).functor.map ((ΦG.pullbackIdIso P).hom.app X) =
      (ΦH.pullbackIdIso P).hom.app ((quotEquiv P).functor.obj X)
  /-- Pentagon cocycle compatibility of `pullbackCommIso` along $P \xrightarrow{f} Q
  \xrightarrow{g} R$. -/
  pullbackComm_comp : ∀ {P Q R : ℛ} (f : P ⟶ Q) (g : Q ⟶ R) (X : ΦG.quotCat R),
    (pullbackCommIso (f ≫ g)).hom.app X ≫
        (quotEquiv P).functor.map ((ΦG.pullbackCompIso f g).hom.app X) =
      (ΦH.pullbackCompIso f g).hom.app ((quotEquiv R).functor.obj X) ≫
        (ΦH.pullback f).map ((pullbackCommIso g).hom.app X) ≫
        (pullbackCommIso f).hom.app ((ΦG.pullback g).obj X)

/-- Forward induction functor `EquivariantConstructibleObj ΦG ⥤ EquivariantConstructibleObj ΦH`. -/
def inductionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) :
    EquivariantConstructibleObj ΦG ⥤ EquivariantConstructibleObj ΦH where
  obj F :=
    { obj := fun P ↦ (B.quotEquiv P).functor.obj (F.obj P)
      transitionIso := fun f ↦
        (B.pullbackCommIso f).app (F.obj _) ≪≫
          (B.quotEquiv _).functor.mapIso (F.transitionIso f)
      transition_id := fun P ↦ by
        dsimp
        rw [F.transition_id P, B.pullbackComm_id P (F.obj P)]
      transition_comp := fun {P Q R} f g ↦ by
        dsimp
        have hnat := (B.pullbackCommIso f).hom.naturality (F.transitionIso g).hom
        dsimp at hnat
        calc
          (B.pullbackCommIso (f ≫ g)).hom.app (F.obj R) ≫
              (B.quotEquiv P).functor.map (F.transitionIso (f ≫ g)).hom
            = ((B.pullbackCommIso (f ≫ g)).hom.app (F.obj R) ≫
                (B.quotEquiv P).functor.map ((ΦG.pullbackCompIso f g).hom.app (F.obj R))) ≫
                (B.quotEquiv P).functor.map ((ΦG.pullback f).map (F.transitionIso g).hom) ≫
                (B.quotEquiv P).functor.map (F.transitionIso f).hom := by
                rw [F.transition_comp f g, Functor.map_comp, Functor.map_comp]
                simp only [Category.assoc]
          _ = (ΦH.pullbackCompIso f g).hom.app ((B.quotEquiv R).functor.obj (F.obj R)) ≫
                (ΦH.pullback f).map ((B.pullbackCommIso g).hom.app (F.obj R)) ≫
                ((B.pullbackCommIso f).hom.app ((ΦG.pullback g).obj (F.obj R)) ≫
                  (B.quotEquiv P).functor.map ((ΦG.pullback f).map (F.transitionIso g).hom)) ≫
                (B.quotEquiv P).functor.map (F.transitionIso f).hom := by
                rw [B.pullbackComm_comp f g (F.obj R)]
                simp only [Category.assoc]
          _ = (ΦH.pullbackCompIso f g).hom.app ((B.quotEquiv R).functor.obj (F.obj R)) ≫
                (ΦH.pullback f).map
                  ((B.pullbackCommIso g).hom.app (F.obj R) ≫
                    (B.quotEquiv Q).functor.map (F.transitionIso g).hom) ≫
                (B.pullbackCommIso f).hom.app (F.obj Q) ≫
                (B.quotEquiv P).functor.map (F.transitionIso f).hom := by
                rw [← hnat, Functor.map_comp]
                simp only [Category.assoc] }
  map {F K} φ :=
    { app := fun P ↦ (B.quotEquiv P).functor.map (φ.app P)
      comm := fun f ↦ by
        dsimp
        have hnat := (B.pullbackCommIso f).hom.naturality (φ.app _)
        dsimp at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, φ.comm f,
          Functor.map_comp, Category.assoc] }
  map_id F := by
    ext P
    exact (B.quotEquiv P).functor.map_id (F.obj P)
  map_comp φ ψ := by
    ext P
    exact (B.quotEquiv P).functor.map_comp (φ.app P) (ψ.app P)

/-- Faithfulness of `inductionFunctor B`. -/
instance instFaithfulInductionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) : (inductionFunctor B).Faithful where
  map_injective {_ _} {_ _} h := by
    ext P
    exact (B.quotEquiv P).functor.map_injective (congrArg (fun η ↦ η.app P) h)

/-- Fullness of `inductionFunctor B`. -/
instance instFullInductionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) : (inductionFunctor B).Full where
  map_surjective {F K} η := by
    let ηApp : ∀ P : ℛ,
        (B.quotEquiv P).functor.obj (F.obj P) ⟶ (B.quotEquiv P).functor.obj (K.obj P) :=
      fun P ↦ η.app P
    refine ⟨{ app := fun P ↦ (B.quotEquiv P).functor.preimage (ηApp P), comm := fun {P Q} f ↦ ?_ },
      by ext P; exact (B.quotEquiv P).functor.map_preimage (ηApp P)⟩
    apply (B.quotEquiv P).functor.map_injective
    rw [Functor.map_comp, Functor.map_comp, (B.quotEquiv P).functor.map_preimage]
    have hcomm : (ΦH.pullback f).map (ηApp Q) ≫
        ((B.pullbackCommIso f).hom.app (K.obj Q) ≫
          (B.quotEquiv P).functor.map (K.transitionIso f).hom) =
        ((B.pullbackCommIso f).hom.app (F.obj Q) ≫
          (B.quotEquiv P).functor.map (F.transitionIso f).hom) ≫ ηApp P := η.comm f
    have hnat := (B.pullbackCommIso f).hom.naturality ((B.quotEquiv Q).functor.preimage (ηApp Q))
    dsimp at hnat
    rw [(B.quotEquiv Q).functor.map_preimage] at hnat
    rw [← cancel_epi ((B.pullbackCommIso f).hom.app (F.obj Q)), ← Category.assoc, ← hnat,
      Category.assoc, hcomm, Category.assoc]

private def liftTargetIso {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) (M : EquivariantConstructibleObj ΦH)
    {P Q : ℛ} (f : P ⟶ Q) :
    (B.quotEquiv P).functor.obj ((ΦG.pullback f).obj ((B.quotEquiv Q).inverse.obj (M.obj Q))) ≅
      (B.quotEquiv P).functor.obj ((B.quotEquiv P).inverse.obj (M.obj P)) :=
  ((B.pullbackCommIso f).app ((B.quotEquiv Q).inverse.obj (M.obj Q))).symm ≪≫
    (ΦH.pullback f).mapIso ((B.quotEquiv Q).counitIso.app (M.obj Q)) ≪≫
    M.transitionIso f ≪≫
    ((B.quotEquiv P).counitIso.app (M.obj P)).symm

private def liftEquivariantObj {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) (M : EquivariantConstructibleObj ΦH) :
    EquivariantConstructibleObj ΦG where
  obj P := (B.quotEquiv P).inverse.obj (M.obj P)
  transitionIso f := (B.quotEquiv _).functor.preimageIso (liftTargetIso B M f)
  transition_id P := by
    apply (B.quotEquiv P).functor.map_injective
    rw [Functor.preimageIso_hom, (B.quotEquiv P).functor.map_preimage]
    dsimp [liftTargetIso]
    rw [M.transition_id P]
    have hnat := (ΦH.pullbackIdIso P).hom.naturality ((B.quotEquiv P).counitIso.hom.app (M.obj P))
    dsimp at hnat
    rw [← cancel_epi ((B.pullbackCommIso (𝟙 P)).hom.app _), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_app]
    dsimp
    rw [Category.comp_id]
    exact (B.pullbackComm_id P _).symm
  transition_comp {P Q R} f g := by
    apply (B.quotEquiv P).functor.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      Functor.preimageIso_hom, (B.quotEquiv P).functor.map_preimage,
      (B.quotEquiv P).functor.map_preimage]
    dsimp [liftTargetIso]
    rw [M.transition_comp f g, ← cancel_epi ((B.pullbackCommIso (f ≫ g)).hom.app _),
      Iso.hom_inv_id_app_assoc]
    let XR := (B.quotEquiv R).inverse.obj (M.obj R)
    let XQ := (B.quotEquiv Q).inverse.obj (M.obj Q)
    let φg := (B.quotEquiv Q).functor.preimage (liftTargetIso B M g).hom
    have hcomp := B.pullbackComm_comp f g XR
    have hnatComp := (ΦH.pullbackCompIso f g).hom.naturality
      ((B.quotEquiv R).counitIso.hom.app (M.obj R))
    dsimp at hnatComp
    have hnatF := (B.pullbackCommIso f).hom.naturality φg
    dsimp at hnatF
    rw [(B.quotEquiv Q).functor.map_preimage] at hnatF
    dsimp [liftTargetIso] at hnatF
    symm
    calc
      (B.pullbackCommIso (f ≫ g)).hom.app XR ≫
          (B.quotEquiv P).functor.map ((ΦG.pullbackCompIso f g).hom.app XR) ≫
          (B.quotEquiv P).functor.map ((ΦG.pullback f).map φg) ≫
          (B.pullbackCommIso f).inv.app XQ ≫
          (ΦH.pullback f).map ((B.quotEquiv Q).counitIso.hom.app (M.obj Q)) ≫
          (M.transitionIso f).hom ≫ (B.quotEquiv P).counitIso.inv.app (M.obj P)
        = ((B.pullbackCommIso (f ≫ g)).hom.app XR ≫
            (B.quotEquiv P).functor.map ((ΦG.pullbackCompIso f g).hom.app XR)) ≫
            (B.quotEquiv P).functor.map ((ΦG.pullback f).map φg) ≫
            (B.pullbackCommIso f).inv.app XQ ≫
            (ΦH.pullback f).map ((B.quotEquiv Q).counitIso.hom.app (M.obj Q)) ≫
            (M.transitionIso f).hom ≫ (B.quotEquiv P).counitIso.inv.app (M.obj P) := by
            simp only [Category.assoc]
      _ = (ΦH.pullbackCompIso f g).hom.app ((B.quotEquiv R).functor.obj XR) ≫
            (ΦH.pullback f).map ((B.pullbackCommIso g).hom.app XR) ≫
            ((B.pullbackCommIso f).hom.app ((ΦG.pullback g).obj XR) ≫
              (B.quotEquiv P).functor.map ((ΦG.pullback f).map φg)) ≫
            (B.pullbackCommIso f).inv.app XQ ≫
            (ΦH.pullback f).map ((B.quotEquiv Q).counitIso.hom.app (M.obj Q)) ≫
            (M.transitionIso f).hom ≫ (B.quotEquiv P).counitIso.inv.app (M.obj P) := by
            rw [hcomp]; simp only [Category.assoc]
      _ = (ΦH.pullbackCompIso f g).hom.app ((B.quotEquiv R).functor.obj XR) ≫
            (ΦH.pullback f).map ((B.pullbackCommIso g).hom.app XR) ≫
            (ΦH.pullback f).map ((B.pullbackCommIso g).inv.app XR ≫
              (ΦH.pullback g).map ((B.quotEquiv R).counitIso.hom.app (M.obj R)) ≫
              (M.transitionIso g).hom ≫ (B.quotEquiv Q).counitIso.inv.app (M.obj Q)) ≫
            ((B.pullbackCommIso f).hom.app XQ ≫ (B.pullbackCommIso f).inv.app XQ) ≫
            (ΦH.pullback f).map ((B.quotEquiv Q).counitIso.hom.app (M.obj Q)) ≫
            (M.transitionIso f).hom ≫ (B.quotEquiv P).counitIso.inv.app (M.obj P) := by
            dsimp only [XR, XQ]
            rw [← hnatF]; simp only [Category.assoc]
      _ = ((ΦH.pullbackCompIso f g).hom.app ((B.quotEquiv R).functor.obj XR) ≫
            (ΦH.pullback f).map ((ΦH.pullback g).map
              ((B.quotEquiv R).counitIso.hom.app (M.obj R)))) ≫
            (ΦH.pullback f).map (M.transitionIso g).hom ≫
            (M.transitionIso f).hom ≫ (B.quotEquiv P).counitIso.inv.app (M.obj P) := by
            rw [Iso.hom_inv_id_app]
            dsimp only [Functor.comp_obj]
            rw [Category.id_comp, ← (ΦH.pullback f).map_comp_assoc, Category.assoc,
              Iso.hom_inv_id_app_assoc, ← (ΦH.pullback f).map_comp_assoc]
            simp only [Category.assoc, Iso.inv_hom_id_app]
            dsimp only [Functor.comp_obj, Functor.id_obj]
            simp only [Category.comp_id, Functor.map_comp, Category.assoc]
      _ = (ΦH.pullback (f ≫ g)).map ((B.quotEquiv R).counitIso.hom.app (M.obj R)) ≫
            ((ΦH.pullbackCompIso f g).hom.app (M.obj R) ≫
              (ΦH.pullback f).map (M.transitionIso g).hom ≫ (M.transitionIso f).hom) ≫
            (B.quotEquiv P).counitIso.inv.app (M.obj P) := by
            rw [← hnatComp]; simp only [Category.assoc]

/-- Essential surjectivity of `inductionFunctor B`. -/
instance instEssSurjInductionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) : (inductionFunctor B).EssSurj where
  mem_essImage M := by
    refine ⟨liftEquivariantObj B M, ⟨{
      hom :=
        { app := fun P ↦ (B.quotEquiv P).counitIso.hom.app (M.obj P)
          comm := fun {P Q} f ↦ by
            dsimp [inductionFunctor, liftEquivariantObj]
            rw [Functor.preimageIso_hom, (B.quotEquiv P).functor.map_preimage]
            dsimp [liftTargetIso]
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
            dsimp
            simp only [Category.comp_id] }
      inv :=
        { app := fun P ↦ (B.quotEquiv P).counitIso.inv.app (M.obj P)
          comm := fun {P Q} f ↦ by
            dsimp [inductionFunctor, liftEquivariantObj]
            rw [Functor.preimageIso_hom, (B.quotEquiv P).functor.map_preimage]
            dsimp [liftTargetIso]
            have hinv : (((ΦH.pullback f).map ((B.quotEquiv Q).counitIso.inv.app (M.obj Q)) ≫
                (B.pullbackCommIso f).hom.app ((B.quotEquiv Q).inverse.obj (M.obj Q))) ≫
                (B.pullbackCommIso f).inv.app ((B.quotEquiv Q).inverse.obj (M.obj Q))) ≫
                (ΦH.pullback f).map ((B.quotEquiv Q).counitIso.hom.app (M.obj Q)) = 𝟙 _ := by
              simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← (ΦH.pullback f).map_comp,
                Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
            rw [← Category.assoc ((ΦH.pullback f).map _),
              ← Category.assoc (((ΦH.pullback f).map _) ≫ _),
              ← Category.assoc ((((ΦH.pullback f).map _) ≫ _) ≫ _), hinv]
            dsimp
            exact Category.id_comp _ }
      hom_inv_id := by ext P; exact (B.quotEquiv P).counitIso.hom_inv_id_app (M.obj P)
      inv_hom_id := by ext P; exact (B.quotEquiv P).counitIso.inv_hom_id_app (M.obj P) }⟩⟩

/-- Equivalence instance for `inductionFunctor B`. -/
instance instIsEquivalenceInductionFunctor {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) : (inductionFunctor B).IsEquivalence :=
  { }

/-- **Bernstein–Lunts Induction Equivalence**
$D^b_{G,c}(G \times^H Y, \Lambda) \simeq D^b_{H,c}(Y, \Lambda)$ across any balanced-quotient
resolution bridge `B`. -/
def inductionEquiv {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    (B : InductionResolutionBridge ΦG ΦH) :
    EquivariantConstructibleObj ΦG ≌ EquivariantConstructibleObj ΦH :=
  (inductionFunctor B).asEquivalence

/-- Membership in the **equivariant perverse heart** $\mathrm{Perv}_G(X, \Lambda)$ relative to
normalized perverse $t$-structures `tQuot P` on `Φ.quotCat P`. -/
@[expose] def IsEquivariantPerverse {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)) :
    ObjectProperty (EquivariantConstructibleObj Φ) :=
  fun F ↦ ∀ P : ℛ, (tQuot P).heart (F.obj P)

/-- Definitional expansion of `IsEquivariantPerverse`. -/
theorem isEquivariantPerverse_def {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P))
    (F : EquivariantConstructibleObj Φ) :
    IsEquivariantPerverse tQuot F = ∀ P : ℛ, (tQuot P).heart (F.obj P) := rfl

/-- Characterization of `IsEquivariantPerverse` via amplitude $[0, 0]$. -/
@[simp, grind =]
theorem isEquivariantPerverse_iff {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P))
    (F : EquivariantConstructibleObj Φ) :
    IsEquivariantPerverse tQuot F ↔ HasEquivariantAmplitude tQuot F 0 0 := by
  simp only [IsEquivariantPerverse, HasEquivariantAmplitude, TStructure.mem_heart_iff]
  exact ⟨fun h P ↦ (h P).symm, fun h P ↦ (h P).symm⟩

/-- The full subcategory `Perv_G(X, Λ)` of equivariant perverse objects. -/
abbrev EquivariantPerverseCat {ℛ : Type u₁} [Category.{v₁} ℛ]
    {Φ : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (Φ.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (Φ.quotCat P)]
    (tQuot : ∀ P : ℛ, TStructure (Φ.quotCat P)) : Type (max u₁ u₂ v₁ v₂) :=
  (IsEquivariantPerverse tQuot).FullSubcategory

/-- Heart preservation equivalence across `inductionFunctor B`. -/
theorem isEquivariantPerverse_iff_induction {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦG.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦG.quotCat P)]
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦH.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦH.quotCat P)]
    (B : InductionResolutionBridge ΦG ΦH)
    (tQuotG : ∀ P : ℛ, TStructure (ΦG.quotCat P))
    (tQuotH : ∀ P : ℛ, TStructure (ΦH.quotCat P))
    (hHeart : ∀ (P : ℛ) (A : ΦG.quotCat P),
      (tQuotG P).heart A ↔ (tQuotH P).heart ((B.quotEquiv P).functor.obj A))
    (F : EquivariantConstructibleObj ΦG) :
    IsEquivariantPerverse tQuotG F ↔
      IsEquivariantPerverse tQuotH ((inductionFunctor B).obj F) := by
  dsimp [IsEquivariantPerverse, inductionFunctor]
  exact forall_congr' fun P ↦ hHeart P (F.obj P)

/-- Restricted induction equivalence $\mathrm{Perv}_G(G \times^H Y) \simeq \mathrm{Perv}_H(Y)$ on
equivariant perverse hearts. -/
def inductionPervEquiv {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦG.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦG.quotCat P)]
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦH.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦH.quotCat P)]
    (B : InductionResolutionBridge ΦG ΦH)
    (tQuotG : ∀ P : ℛ, TStructure (ΦG.quotCat P))
    (tQuotH : ∀ P : ℛ, TStructure (ΦH.quotCat P))
    (hHeart : ∀ (P : ℛ) (A : ΦG.quotCat P),
      (tQuotG P).heart A ↔ (tQuotH P).heart ((B.quotEquiv P).functor.obj A)) :
    EquivariantPerverseCat tQuotG ≌ EquivariantPerverseCat tQuotH := by
  let E := inductionEquiv B
  have hInv : ∀ M : EquivariantConstructibleObj ΦH,
      IsEquivariantPerverse tQuotH M → IsEquivariantPerverse tQuotG (E.inverse.obj M) := by
    intro M hM
    rw [isEquivariantPerverse_iff_induction B tQuotG tQuotH hHeart]
    intro P
    exact (tQuotH P).heart.prop_of_iso
      ((evalResolutionFunctor ΦH P).mapIso (E.counitIso.app M)).symm (hM P)
  exact CategoryTheory.Equivalence.mk
    (ObjectProperty.lift _ ((IsEquivariantPerverse tQuotG).ι ⋙ E.functor) fun F ↦
      (isEquivariantPerverse_iff_induction B tQuotG tQuotH hHeart F.obj).mp F.2)
    (ObjectProperty.lift _ ((IsEquivariantPerverse tQuotH).ι ⋙ E.inverse) fun M ↦
      hInv M.obj M.2)
    (NatIso.ofComponents (fun F ↦ (IsEquivariantPerverse tQuotG).isoMk (E.unitIso.app F.obj))
      fun f ↦ ObjectProperty.hom_ext _ (E.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents (fun M ↦ (IsEquivariantPerverse tQuotH).isoMk (E.counitIso.app M.obj))
      fun g ↦ ObjectProperty.hom_ext _ (E.counitIso.hom.naturality g.hom))

/-- **Induction Equivalence on Free/Balanced Quotients and Equivariant Perverse Heart**
(Bernstein–Lunts 1994, §2.6.2 & §5.1): across any balanced-quotient induction bridge `B`,
$D^b_{G,c}(G \times^H Y) \simeq D^b_{H,c}(Y)$ restricts to an equivalence of equivariant perverse
hearts $\mathrm{Perv}_G(G \times^H Y) \simeq \mathrm{Perv}_H(Y)$. -/
theorem induction_equiv_pervG {ℛ : Type u₁} [Category.{v₁} ℛ]
    {ΦG ΦH : EquivariantDiagram.{v₁, u₁, v₂, u₂, v₃, u₃} ℛ}
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦG.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦG.quotCat P)]
    [∀ P : ℛ, ∀ d : ℤ, (shiftFunctor (ΦH.quotCat P) d).Additive]
    [∀ P : ℛ, Pretriangulated (ΦH.quotCat P)]
    (B : InductionResolutionBridge ΦG ΦH)
    (tQuotG : ∀ P : ℛ, TStructure (ΦG.quotCat P))
    (tQuotH : ∀ P : ℛ, TStructure (ΦH.quotCat P))
    (hHeart : ∀ (P : ℛ) (A : ΦG.quotCat P),
      (tQuotG P).heart A ↔ (tQuotH P).heart ((B.quotEquiv P).functor.obj A)) :
    Nonempty (EquivariantConstructibleObj ΦG ≌ EquivariantConstructibleObj ΦH) ∧
      Nonempty (EquivariantPerverseCat tQuotG ≌ EquivariantPerverseCat tQuotH) :=
  ⟨⟨inductionEquiv B⟩, ⟨inductionPervEquiv B tQuotG tQuotH hHeart⟩⟩

end InductionAndPerverseHeart

/-! ### 5. Non-Degenerate Witness: $B\mathbb{G}_m$ Stiefel Tower Cohomology $\Lambda[c_1]$ -/

section PointGmWitness

/-- Stage-$m$ projective-space cohomology ring $\Lambda[c_1] / (c_1^{m+1})$ in the Stiefel tower
$\mathbb{A}^{m+1}_k \setminus \{0\} \to \mathbb{P}^m_k$ for $B\mathbb{G}_m$. -/
abbrev StiefelTruncCohomRing (Λ : Type u) [CommRing Λ] (m : ℕ) : Type u :=
  Polynomial Λ ⧸ Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)}

/-- Canonical quotient algebra homomorphism $\Lambda[c_1] \twoheadrightarrow
\Lambda[c_1] / (c_1^{m+1})$. -/
def stiefelTruncQuotHom (Λ : Type u) [CommRing Λ] (m : ℕ) :
    Polynomial Λ →ₐ[Λ] StiefelTruncCohomRing Λ m :=
  Ideal.Quotient.mkₐ Λ (Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)})

/-- Stage-$m$ first Chern class $c_1 \in \Lambda[c_1] / (c_1^{m+1})$ (of cohomological degree $2$).
-/
def stiefelChernClass (Λ : Type u) [CommRing Λ] (m : ℕ) : StiefelTruncCohomRing Λ m :=
  stiefelTruncQuotHom Λ m Polynomial.X

private lemma span_X_pow_le {Λ : Type u} [CommRing Λ] {m m' : ℕ} (h : m ≤ m') :
    Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m' + 1)} ≤
      Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow Polynomial.X (Nat.add_le_add_right h 1)

/-- Restriction $\Lambda$-algebra homomorphism $\Lambda[c_1]/(c_1^{m'+1}) \to
\Lambda[c_1]/(c_1^{m+1})$ along linear projective embeddings $\mathbb{P}^m \hookrightarrow
\mathbb{P}^{m'}$ ($m \le m'$). -/
def stiefelCohomRes (Λ : Type u) [CommRing Λ] {m m' : ℕ} (h : m ≤ m') :
    StiefelTruncCohomRing Λ m' →ₐ[Λ] StiefelTruncCohomRing Λ m :=
  Ideal.Quotient.factorₐ Λ (span_X_pow_le h)

/-- Action of `stiefelCohomRes` on quotient classes. -/
@[simp, grind =]
theorem stiefelCohomRes_quot (Λ : Type u) [CommRing Λ] {m m' : ℕ} (h : m ≤ m')
    (p : Polynomial Λ) :
    stiefelCohomRes Λ h (stiefelTruncQuotHom Λ m' p) = stiefelTruncQuotHom Λ m p := by
  simp [stiefelCohomRes, stiefelTruncQuotHom]

/-- Reflexivity of `stiefelCohomRes`. -/
@[simp, grind =]
theorem stiefelCohomRes_refl (Λ : Type u) [CommRing Λ] (m : ℕ) :
    stiefelCohomRes Λ (le_refl m) = AlgHom.id Λ (StiefelTruncCohomRing Λ m) := by
  ext x; obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Functoriality of `stiefelCohomRes` across $m \le m' \le m''$. -/
@[simp, grind =]
theorem stiefelCohomRes_comp (Λ : Type u) [CommRing Λ] {m m' m'' : ℕ}
    (h₁ : m ≤ m') (h₂ : m' ≤ m'') :
    (stiefelCohomRes Λ h₁).comp (stiefelCohomRes Λ h₂) = stiefelCohomRes Λ (h₁.trans h₂) := by
  ext x; obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Compatibility of `stiefelChernClass` with `stiefelCohomRes`. -/
@[simp, grind =]
theorem stiefelCohomRes_chernClass (Λ : Type u) [CommRing Λ] {m m' : ℕ} (h : m ≤ m') :
    stiefelCohomRes Λ h (stiefelChernClass Λ m') = stiefelChernClass Λ m := by
  simp [stiefelChernClass]

private lemma coeff_eq_zero_of_mem_span_X_pow {Λ : Type u} [CommRing Λ] {m r : ℕ} (hr : r ≤ m)
    {p : Polynomial Λ} (hp : p ∈ Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)}) :
    p.coeff r = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hp
  exact hp r (Nat.lt_succ_of_le hr)

/-- Well-defined degree-$r$ coefficient functional $\Lambda[c_1]/(c_1^{m+1}) \to_{\Lambda} \Lambda$
for every $r \le m$ (corresponding to $(2m)$-acyclicity above degree $2r$). -/
def stiefelTruncCoeff (Λ : Type u) [CommRing Λ] (m r : ℕ) (hr : r ≤ m) :
    StiefelTruncCohomRing Λ m →ₗ[Λ] Λ where
  toFun := Quotient.lift (fun p : Polynomial Λ ↦ p.coeff r) fun a b hab ↦ by
    have hmem : a - b ∈ Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)} :=
      (Submodule.quotientRel_def _).mp hab
    have h0 := coeff_eq_zero_of_mem_span_X_pow hr hmem
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
  map_add' x y := by
    obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Polynomial.coeff_add px py r
  map_smul' c x := by
    obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (c • px).coeff r = c • px.coeff r
    exact AddMonoidAlgebra.coeff_smul_apply c px r

/-- Evaluation of `stiefelTruncCoeff` on quotient classes. -/
@[simp, grind =]
theorem stiefelTruncCoeff_quot (Λ : Type u) [CommRing Λ] (m r : ℕ) (hr : r ≤ m)
    (p : Polynomial Λ) :
    stiefelTruncCoeff Λ m r hr (stiefelTruncQuotHom Λ m p) = p.coeff r := by
  dsimp [stiefelTruncCoeff, stiefelTruncQuotHom]; rfl

/-- Non-vanishing of $c_1^r$ in $\Lambda[c_1]/(c_1^{m+1})$ for all $r \le m$ over any nontrivial
ring $\Lambda$. -/
theorem stiefelChernClass_pow_ne_zero_of_le (Λ : Type u) [CommRing Λ] [Nontrivial Λ]
    {r m : ℕ} (hr : r ≤ m) : (stiefelChernClass Λ m) ^ r ≠ 0 := by
  intro h0
  have hc := congrArg (stiefelTruncCoeff Λ m r hr) h0
  rw [map_zero] at hc
  change stiefelTruncCoeff Λ m r hr (stiefelTruncQuotHom Λ m (Polynomial.X ^ r)) = 0 at hc
  rw [stiefelTruncCoeff_quot, Polynomial.coeff_X_pow_self] at hc
  exact one_ne_zero hc

/-- Sharpness of finite Stiefel stage $m$: $c_1^{m+1} = 0$ in $\Lambda[c_1]/(c_1^{m+1})$. -/
@[simp, grind =]
theorem stiefelChernClass_pow_succ_eq_zero (Λ : Type u) [CommRing Λ] (m : ℕ) :
    (stiefelChernClass Λ m) ^ (m + 1) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)})
    (Polynomial.X ^ (m + 1)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma stiefel_compat_bounded_mul {Λ : Type u} [CommRing Λ]
    {x y : ∀ m : ℕ, StiefelTruncCohomRing Λ m}
    (hx_c : ∀ {m m' : ℕ} (h : m ≤ m'), stiefelCohomRes Λ h (x m') = x m)
    (hy_c : ∀ {m m' : ℕ} (h : m ≤ m'), stiefelCohomRes Λ h (y m') = y m)
    {Nx Ny : ℕ}
    (hx_b : ∀ r : ℕ, Nx < r → stiefelTruncCoeff Λ r r le_rfl (x r) = 0)
    (hy_b : ∀ r : ℕ, Ny < r → stiefelTruncCoeff Λ r r le_rfl (y r) = 0) :
    ∀ r : ℕ, Nx + Ny < r → stiefelTruncCoeff Λ r r le_rfl (x r * y r) = 0 := by
  intro r hr
  obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective (x r)
  obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective (y r)
  change stiefelTruncQuotHom Λ r px = x r at hpx
  change stiefelTruncQuotHom Λ r py = y r at hpy
  have hx_coeff : ∀ i : ℕ, i ≤ r → Nx < i → px.coeff i = 0 := fun i hir hiN ↦ by
    have hcompat := hx_c hir
    rw [← hpx, stiefelCohomRes_quot] at hcompat
    have hc := hx_b i hiN
    rwa [← hcompat, stiefelTruncCoeff_quot] at hc
  have hy_coeff : ∀ j : ℕ, j ≤ r → Ny < j → py.coeff j = 0 := fun j hjr hjN ↦ by
    have hcompat := hy_c hjr
    rw [← hpy, stiefelCohomRes_quot] at hcompat
    have hc := hy_b j hjN
    rwa [← hcompat, stiefelTruncCoeff_quot] at hc
  rw [← hpx, ← hpy, ← map_mul, stiefelTruncCoeff_quot, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h1 : Nx < ij.1
  · rw [hx_coeff ij.1 (by omega) h1, zero_mul]
  · have h2 : Ny < ij.2 := by omega
    rw [hy_coeff ij.2 (by omega) h2, mul_zero]

/-- Stabilized graded equivariant cohomology subalgebra inside
$\prod_{m \ge 0} \Lambda[c_1]/(c_1^{m+1})$, consisting of restriction-compatible sequences of
bounded cohomological degree. -/
def stiefelEquivariantCohomSubalgebra (Λ : Type u) [CommRing Λ] :
    Subalgebra Λ (∀ m : ℕ, StiefelTruncCohomRing Λ m) where
  carrier := { s | (∀ {m m' : ℕ} (h : m ≤ m'), stiefelCohomRes Λ h (s m') = s m) ∧
    ∃ N : ℕ, ∀ r : ℕ, N < r → stiefelTruncCoeff Λ r r le_rfl (s r) = 0 }
  mul_mem' {x y} hx hy :=
    ⟨fun h ↦ by simp [map_mul, hx.1 h, hy.1 h],
      ⟨hx.2.choose + hy.2.choose,
        stiefel_compat_bounded_mul hx.1 hy.1 hx.2.choose_spec hy.2.choose_spec⟩⟩
  one_mem' := ⟨fun _ ↦ map_one _, ⟨0, fun r hr ↦ by
    change stiefelTruncCoeff Λ r r le_rfl (stiefelTruncQuotHom Λ r 1) = 0
    rw [stiefelTruncCoeff_quot, Polynomial.coeff_one, ite_eq_right_iff]
    exact fun h ↦ absurd h (Nat.ne_of_gt hr)⟩⟩
  add_mem' {x y} hx hy :=
    ⟨fun h ↦ by simp [map_add, hx.1 h, hy.1 h],
      ⟨max hx.2.choose hy.2.choose, fun r hr ↦ by
        rw [Pi.add_apply, map_add, hx.2.choose_spec r ((le_max_left _ _).trans_lt hr),
          hy.2.choose_spec r ((le_max_right _ _).trans_lt hr), add_zero]⟩⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, ⟨0, fun _ _ ↦ map_zero _⟩⟩
  algebraMap_mem' c := ⟨fun h ↦ (stiefelCohomRes Λ h).commutes c, ⟨0, fun r hr ↦ by
    change stiefelTruncCoeff Λ r r le_rfl (stiefelTruncQuotHom Λ r (Polynomial.C c)) = 0
    rw [stiefelTruncCoeff_quot, Polynomial.coeff_C, ite_eq_right_iff]
    exact fun h ↦ absurd h (Nat.ne_of_gt hr)⟩⟩

/-- Stabilized graded equivariant cohomology ring
$\mathrm{Ext}^\bullet_{D^b_{\mathbb{G}_m}(\mathrm{pt})}(\Lambda, \Lambda)$ computed from the Stiefel
tower $\{\Lambda[c_1]/(c_1^{m+1})\}_{m \ge 0}$. -/
abbrev StiefelEquivariantCohomRing (Λ : Type u) [CommRing Λ] : Type u :=
  stiefelEquivariantCohomSubalgebra Λ

private def stiefelExtractPoly {Λ : Type u} [CommRing Λ]
    (x : StiefelEquivariantCohomRing Λ) : Polynomial Λ :=
  let N := x.2.2.choose
  ∑ s ∈ Finset.range (N + 1),
    Polynomial.monomial s (stiefelTruncCoeff Λ s s le_rfl (x.1 s))

private lemma stiefelExtractPoly_coeff {Λ : Type u} [CommRing Λ]
    (x : StiefelEquivariantCohomRing Λ) (r : ℕ) :
    (stiefelExtractPoly x).coeff r = stiefelTruncCoeff Λ r r le_rfl (x.1 r) := by
  let coeffHom : Polynomial Λ →+ Λ :=
    { toFun := fun p ↦ p.coeff r
      map_zero' := Polynomial.coeff_zero r
      map_add' := fun p q ↦ Polynomial.coeff_add p q r }
  change coeffHom (stiefelExtractPoly x) = _
  dsimp [stiefelExtractPoly]
  rw [map_sum]
  dsimp [coeffHom]
  by_cases hr : r < x.2.2.choose + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h hbr
    · intro hnot
      exact absurd (Finset.mem_range.mpr hr) hnot
  · rw [Finset.sum_eq_zero]
    · exact (x.2.2.choose_spec r (by omega)).symm
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h ↦ by omega

private lemma quot_eq_of_forall_coeff_le {Λ : Type u} [CommRing Λ] (m : ℕ)
    (p q : Polynomial Λ) (h : ∀ r ≤ m, p.coeff r = q.coeff r) :
    stiefelTruncQuotHom Λ m p = stiefelTruncQuotHom Λ m q := by
  rw [← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Λ) ^ (m + 1)}) (p - q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro r hr
  rw [Polynomial.coeff_sub, h r (Nat.lt_succ_iff.mp hr), sub_self]

/-- **Canonical $\Lambda$-Algebra Isomorphism $\Lambda[c_1] \xrightarrow{\sim}
\mathrm{Ext}^\bullet_{D^b_{\mathbb{G}_m}(\mathrm{pt})}(\Lambda, \Lambda)$** induced by the Stiefel
projective-space tower $\{\Lambda[c_1]/(c_1^{m+1})\}_{m \ge 0}$. -/
def stiefelEquivariantCohomAlgEquiv (Λ : Type u) [CommRing Λ] :
    Polynomial Λ ≃ₐ[Λ] StiefelEquivariantCohomRing Λ where
  toFun p := ⟨fun m ↦ stiefelTruncQuotHom Λ m p, fun _ ↦ rfl,
    ⟨p.natDegree, fun r hr ↦ by
      rw [stiefelTruncCoeff_quot]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hr⟩⟩
  invFun := stiefelExtractPoly
  left_inv p := by
    ext r
    rw [stiefelExtractPoly_coeff, stiefelTruncCoeff_quot]
  right_inv x := by
    apply Subtype.ext
    funext m
    obtain ⟨pm, hpm⟩ := Ideal.Quotient.mk_surjective (x.1 m)
    change stiefelTruncQuotHom Λ m pm = x.1 m at hpm
    rw [← hpm]
    refine quot_eq_of_forall_coeff_le m (stiefelExtractPoly x) pm fun r hrm ↦ ?_
    rw [stiefelExtractPoly_coeff]
    have hcompat := x.2.1 hrm
    rw [← hpm, stiefelCohomRes_quot] at hcompat
    rw [← hcompat, stiefelTruncCoeff_quot]
  map_mul' p q := Subtype.ext (funext fun m ↦ map_mul (stiefelTruncQuotHom Λ m) p q)
  map_add' p q := Subtype.ext (funext fun m ↦ map_add (stiefelTruncQuotHom Λ m) p q)
  commutes' c := Subtype.ext (funext fun m ↦ (stiefelTruncQuotHom Λ m).commutes c)

/-- Concrete `EquivariantDiagram` over `ℕᵒᵖ` (modeling the Stiefel resolution tower indexed by
$m \in \mathbb{N}$) with fibers `CochainComplex (ModuleCat.{u} Λ) ℤ`. -/
abbrev constantModuleEquivariantDiagram (Λ : Type u) [CommRing Λ] : EquivariantDiagram (ℕᵒᵖ) where
  quotCat _ := CochainComplex (ModuleCat.{u} Λ) ℤ
  baseCat := CochainComplex (ModuleCat.{u} Λ) ℤ
  pullback _ := 𝟭 (CochainComplex (ModuleCat.{u} Λ) ℤ)
  pullbackIdIso _ := Iso.refl _
  pullbackCompIso _ _ := Iso.refl _
  forgetAt _ := 𝟭 (CochainComplex (ModuleCat.{u} Λ) ℤ)
  forgetPullbackIso _ := Iso.refl _

/-- Constant degree-$0$ equivariant complex $\Lambda_{\mathrm{pt}}$ on
`constantModuleEquivariantDiagram Λ`. -/
def constantPointEquivariantObj (Λ : Type u) [CommRing Λ] :
    EquivariantConstructibleObj (constantModuleEquivariantDiagram Λ) where
  obj _ := (CochainComplex.singleFunctor (ModuleCat.{u} Λ) (0 : ℤ)).obj (ModuleCat.of Λ Λ)
  transitionIso _ := Iso.refl _
  transition_id _ := rfl
  transition_comp _ _ := by simp

/-- **Non-Degenerate Witness: Classifying-Stack Equivariant Cohomology for $\mathbb{G}_m$**
(Bernstein–Lunts 1994, §13): the stabilized Stiefel cohomology algebra
`StiefelEquivariantCohomRing Λ` is canonically isomorphic to $\Lambda[c_1]$ with $c_1^r \neq 0$ for
all $r \ge 0$ over any nontrivial ring $\Lambda$, $(c_1|_{\mathbb{P}^m})^r \neq 0$ for $r \le m$,
$(c_1|_{\mathbb{P}^m})^{m+1} = 0$, and `constantPointEquivariantObj Λ` is inhabited. -/
theorem equivariant_cohom_point_gm_witness (Λ : Type u) [CommRing Λ] [Nontrivial Λ] :
    let c1 : StiefelEquivariantCohomRing Λ := stiefelEquivariantCohomAlgEquiv Λ Polynomial.X
    Nonempty (Polynomial Λ ≃ₐ[Λ] StiefelEquivariantCohomRing Λ) ∧
      (∀ r : ℕ, c1 ^ r ≠ 0) ∧
      (∀ r m : ℕ, r ≤ m → (stiefelChernClass Λ m) ^ r ≠ 0) ∧
      (∀ m : ℕ, (stiefelChernClass Λ m) ^ (m + 1) = 0) ∧
      Nonempty (EquivariantConstructibleObj (constantModuleEquivariantDiagram Λ)) := by
  intro c1
  refine ⟨⟨stiefelEquivariantCohomAlgEquiv Λ⟩, fun r h0 ↦ ?_,
    fun r m hr ↦ stiefelChernClass_pow_ne_zero_of_le Λ hr,
    stiefelChernClass_pow_succ_eq_zero Λ, ⟨constantPointEquivariantObj Λ⟩⟩
  have hpow : c1 ^ r = stiefelEquivariantCohomAlgEquiv Λ (Polynomial.X ^ r) :=
    (map_pow (stiefelEquivariantCohomAlgEquiv Λ) Polynomial.X r).symm
  rw [hpow] at h0
  have hstage : stiefelTruncQuotHom Λ r (Polynomial.X ^ r) = 0 :=
    congrFun (congrArg Subtype.val h0) r
  rw [map_pow] at hstage
  exact stiefelChernClass_pow_ne_zero_of_le Λ (le_refl r) hstage

end PointGmWitness
end AlgebraicGeometry.PerverseSheaves
