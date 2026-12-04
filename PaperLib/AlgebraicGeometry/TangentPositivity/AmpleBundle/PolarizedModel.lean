module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import PaperLib.AlgebraicGeometry.Threefold.Basic

import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Projective Spaces, Polarized Models, and Smooth Hyperquadrics

This module defines intrinsic $K$-scheme and bundle isomorphism predicates over projective space
$\mathbb{P}^n_K$ and over smooth degree-$2$ projective hypersurfaces
$V_+(q) \subset \mathbb{P}^{n+1}_K$:

1. **Degree-$2$ projective hypersurfaces** (`AlgebraicGeometry.quadricHomIdeal`,
   `AlgebraicGeometry.quadricHypersurface`, `AlgebraicGeometry.quadricHypersurfaceι`):
   homogeneous ideal, projective quotient scheme $V_+(q) = \mathrm{Proj}(K[X_0,\dots,X_{n+1}]/(q))$,
   properness over $\mathrm{Spec}\,K$, and canonical closed immersion into $\mathbb{P}^{n+1}_K$.
2. **Projective-space and polarized bundle predicates**
   (`AlgebraicGeometry.Scheme.IsProjectiveSpaceOver`,
   `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver`,
   `AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver`,
   `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceSplitOver`,
   `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceTangentOver`,
   `AlgebraicGeometry.Scheme.IsSmoothHyperquadricOver`,
   `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver`):
   dimension uniqueness, properness, ampleness, rank-$1$ equivalences, and witnesses on
   $\mathbb{P}^n_K$, $\mathbb{P}^1_K$, $\mathbb{A}^m_K$, smooth plane conics, and elliptic
   Weierstrass models.

## Main declarations

- `AlgebraicGeometry.quadricHomIdeal`, `AlgebraicGeometry.quadricIdeal_toIdeal`,
  `AlgebraicGeometry.quadricHypersurface`, `AlgebraicGeometry.quadricHypersurface_def`,
  `AlgebraicGeometry.instOverQuadricHypersurface`,
  `AlgebraicGeometry.instIsProperQuadricHypersurface`,
  `AlgebraicGeometry.quadricFactor_le`, `AlgebraicGeometry.quadricFactorGradedHom`,
  `AlgebraicGeometry.quadricFactorGradedHom_apply`,
  `AlgebraicGeometry.quadricFactorGradedHom_surjective`,
  `AlgebraicGeometry.quadricHypersurfaceι`, `AlgebraicGeometry.quadricHypersurfaceι_def`,
  `AlgebraicGeometry.isClosedImmersion_quadricHypersurfaceι`,
  `AlgebraicGeometry.isOver_quadricHypersurfaceι`.
- `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver`,
  `AlgebraicGeometry.Scheme.isProjectiveSpaceOver_def`,
  `AlgebraicGeometry.Scheme.isProjectiveSpaceOver_iff`,
  `AlgebraicGeometry.Scheme.isProjectiveSpaceOver_self`,
  `AlgebraicGeometry.Scheme.isProjectiveSpaceOver_projectiveLine`,
  `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver.isProper`,
  `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver.topologicalKrullDim_eq`,
  `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver.eq_of_isProjectiveSpaceOver`,
  `AlgebraicGeometry.Scheme.not_isProjectiveSpaceOver_of_not_isProper`,
  `AlgebraicGeometry.Scheme.not_isProjectiveSpaceOver_mvPolynomial`,
  `AlgebraicGeometry.Scheme.not_isProjectiveSpaceOver_projModel`.
- `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceOver_def`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceOver_iff`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver.isProjectiveSpaceOver`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver.isAmple`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceOver_self`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceOver_projectiveLine`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveLineQuadricOver_def`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveLineQuadricOver_iff`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver.isProjectiveSpaceOver`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver.isAmple`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveLineQuadricOver_projectiveLine`.
- `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceSplitOver`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceSplitOver_def`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceSplitOver_iff`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceSplitOver.isProjectiveSpaceOver`,
  `Scheme.IsPolarizedProjectiveSpaceSplitOver.isPolarizedProjectiveSpaceOver_of_rank_one`,
  `Scheme.IsPolarizedProjectiveSpaceOver.isPolarizedProjectiveSpaceSplitOver_one`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceTangentOver`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceTangentOver_def`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceTangentOver_iff`,
  `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceTangentOver.isProjectiveSpaceOver`,
  `Scheme.IsPolarizedProjectiveSpaceTangentOver.isPolarizedProjectiveLineQuadricOver_of_rank_one`,
  `Scheme.IsPolarizedProjectiveLineQuadricOver.isPolarizedProjectiveSpaceTangentOver_of_rank_one`,
  `Scheme.isPolarizedProjectiveSpaceTangentOver_one_iff_isPolarizedProjectiveLineQuadricOver`,
  `AlgebraicGeometry.Scheme.isPolarizedProjectiveSpaceTangentOver_projectiveLine`.
- `AlgebraicGeometry.Scheme.IsSmoothHyperquadricOver`,
  `AlgebraicGeometry.Scheme.isSmoothHyperquadricOver_def`,
  `AlgebraicGeometry.Scheme.isSmoothHyperquadricOver_iff`,
  `AlgebraicGeometry.Scheme.IsSmoothHyperquadricOver.isProper`,
  `AlgebraicGeometry.Scheme.not_isSmoothHyperquadricOver_of_not_isProper`,
  `AlgebraicGeometry.Scheme.not_isSmoothHyperquadricOver_mvPolynomial`,
  `AlgebraicGeometry.Scheme.isSmoothHyperquadricOver_standardConic`,
  `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver`,
  `AlgebraicGeometry.Scheme.isPolarizedHyperquadricOver_def`,
  `AlgebraicGeometry.Scheme.isPolarizedHyperquadricOver_iff`,
  `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver.isSmoothHyperquadricOver`,
  `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver.isAmple`,
  `AlgebraicGeometry.Scheme.not_isPolarizedHyperquadricOver_of_not_isProper`,
  `AlgebraicGeometry.Scheme.not_isPolarizedHyperquadricOver_mvPolynomial`,
  `AlgebraicGeometry.Scheme.isPolarizedHyperquadricOver_standardConic`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section Hyperquadrics

variable (K : Type u) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous ideal generated by a degree-$2$ homogeneous polynomial $q \in
K[X_0, \dots, X_{n+1}]$. -/
noncomputable def quadricHomIdeal (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K) where
  toSubmodule := Ideal.span {q}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun x hx ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨2, hq⟩

/-- Underlying ideal of `quadricHomIdeal K n q hq`. -/
@[simp, grind =]
theorem quadricIdeal_toIdeal (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    (quadricHomIdeal K n q hq).toIdeal = Ideal.span {q} := rfl

/-- The projective degree-$2$ hypersurface $V_+(q) = \mathrm{Proj}(K[X_0, \dots, X_{n+1}]/(q))
\subset \mathbb{P}^{n+1}_K$. -/
noncomputable def quadricHypersurface (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) : Scheme.{u} :=
  Proj (quadricHomIdeal K n q hq).quotientGrading

/-- Definitional equality unfolding `AlgebraicGeometry.quadricHypersurface` as a `Proj` scheme. -/
theorem quadricHypersurface_def (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    quadricHypersurface K n q hq = Proj (quadricHomIdeal K n q hq).quotientGrading := rfl

/-- Structure morphism making `quadricHypersurface K n q hq` a scheme over $\mathrm{Spec}\,K$. -/
noncomputable instance instOverQuadricHypersurface (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    (quadricHypersurface K n q hq).Over (Spec (.of K)) :=
  inferInstanceAs ((Proj (quadricHomIdeal K n q hq).quotientGrading).Over (Spec (.of K)))

/-- Every degree-$2$ projective hypersurface $V_+(q) \subset \mathbb{P}^{n+1}_K$ is proper over
$\mathrm{Spec}\,K$. -/
instance instIsProperQuadricHypersurface (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    IsProper (quadricHypersurface K n q hq ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (Proj (quadricHomIdeal K n q hq).quotientGrading ↘ Spec (.of K)))

/-- The bottom homogeneous ideal is contained in `quadricHomIdeal K n q hq`. -/
theorem quadricFactor_le (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K)).toIdeal ≤
      (quadricHomIdeal K n q hq).toIdeal := by
  intro x hx
  have hx0 : x = 0 := hx
  rw [hx0]
  exact zero_mem _

/-- Graded quotient homomorphism from `K[X_0, ..., X_{n+1}] / ⊥` onto
`K[X_0, ..., X_{n+1}] / (q)`. -/
noncomputable def quadricFactorGradedHom (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K)).quotientGrading →+*ᵍ
      (quadricHomIdeal K n q hq).quotientGrading where
  toRingHom := Ideal.Quotient.factor (quadricFactor_le K n q hq)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨p, hp, rfl⟩

/-- Evaluation of `quadricFactorGradedHom` on quotient classes. -/
@[grind =]
theorem quadricFactorGradedHom_apply (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2)
    (x : MvPolynomial (Fin (n + 2)) K ⧸
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K)).toIdeal) :
    quadricFactorGradedHom K n q hq x = Ideal.Quotient.factor (quadricFactor_le K n q hq) x := rfl

/-- `quadricFactorGradedHom` is surjective. -/
theorem quadricFactorGradedHom_surjective (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    Function.Surjective (quadricFactorGradedHom K n q hq) :=
  Ideal.Quotient.factor_surjective (quadricFactor_le K n q hq)

/-- The canonical closed immersion $V_+(q) \hookrightarrow \mathbb{P}^{n+1}_K$ over
$\mathrm{Spec}\,K$. -/
noncomputable def quadricHypersurfaceι (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    quadricHypersurface K n q hq ⟶ projectiveSpace K (n + 1) :=
  Proj.map (quadricFactorGradedHom K n q hq)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (quadricFactorGradedHom_surjective K n q hq))

/-- Definitional equality unfolding `AlgebraicGeometry.quadricHypersurfaceι` as `Proj.map`. -/
theorem quadricHypersurfaceι_def (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    quadricHypersurfaceι K n q hq =
      Proj.map (quadricFactorGradedHom K n q hq)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (quadricFactorGradedHom_surjective K n q hq)) := rfl

/-- The canonical embedding $V_+(q) \hookrightarrow \mathbb{P}^{n+1}_K$ is a closed immersion. -/
instance isClosedImmersion_quadricHypersurfaceι (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    IsClosedImmersion (quadricHypersurfaceι K n q hq) :=
  Proj.isClosedImmersion_map _ _ (quadricFactorGradedHom_surjective K n q hq)

/-- The canonical embedding $V_+(q) \hookrightarrow \mathbb{P}^{n+1}_K$ is a morphism over
$\mathrm{Spec}\,K$. -/
instance isOver_quadricHypersurfaceι (n : ℕ) (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) :
    (quadricHypersurfaceι K n q hq).IsOver (Spec (.of K)) where
  comp_over := by
    change Proj.map _ _ ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    rfl

end Hyperquadrics

namespace Scheme

variable (K : Type u) [Field K]

/-- A $K$-scheme $X$ is **isomorphic to projective $n$-space over $K$** if there exists a
$K$-scheme isomorphism $X \cong \mathbb{P}^n_K$. -/
def IsProjectiveSpaceOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) : Prop :=
  ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K))

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver`. -/
theorem isProjectiveSpaceOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    X.IsProjectiveSpaceOver K n =
      (∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K))) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsProjectiveSpaceOver` by a $K$-scheme
isomorphism $X \cong \mathbb{P}^n_K$. -/
@[grind =]
theorem isProjectiveSpaceOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} :
    X.IsProjectiveSpaceOver K n ↔
      ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) := Iff.rfl

/-- `projectiveSpace K n` is isomorphic to projective $n$-space over $K$. -/
@[simp]
theorem isProjectiveSpaceOver_self (n : ℕ) :
    (projectiveSpace K n).IsProjectiveSpaceOver K n :=
  ⟨Iso.refl _, ⟨by simp⟩⟩

/-- `projectiveLine K` is isomorphic to projective $1$-space over $K$. -/
theorem isProjectiveSpaceOver_projectiveLine :
    (projectiveLine K).IsProjectiveSpaceOver K 1 :=
  ⟨projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2)), inferInstance⟩

/-- Any $K$-scheme isomorphic to $\mathbb{P}^n_K$ is proper over $\mathrm{Spec}\,K$. -/
theorem IsProjectiveSpaceOver.isProper {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (hX : X.IsProjectiveSpaceOver K n) : IsProper (X ↘ Spec (.of K)) := by
  obtain ⟨e, he⟩ := hX
  rw [← he.comp_over]
  infer_instance

/-- Any $K$-scheme isomorphic to $\mathbb{P}^n_K$ has topological Krull dimension $n$. -/
theorem IsProjectiveSpaceOver.topologicalKrullDim_eq {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} (hX : X.IsProjectiveSpaceOver K n) : topologicalKrullDim X = n := by
  obtain ⟨e, _⟩ := hX
  rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_projectiveSpace]

/-- The dimension $n$ of a $K$-scheme isomorphic to $\mathbb{P}^n_K$ is uniquely determined. -/
theorem IsProjectiveSpaceOver.eq_of_isProjectiveSpaceOver {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n m : ℕ} (hn : X.IsProjectiveSpaceOver K n) (hm : X.IsProjectiveSpaceOver K m) : n = m := by
  have h : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) :=
    hn.topologicalKrullDim_eq.symm.trans hm.topologicalKrullDim_eq
  exact_mod_cast h

/-- A non-proper $K$-scheme cannot be isomorphic to $\mathbb{P}^n_K$. -/
theorem not_isProjectiveSpaceOver_of_not_isProper {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hnp : ¬ IsProper (X ↘ Spec (.of K))) (n : ℕ) : ¬ X.IsProjectiveSpaceOver K n :=
  fun hX ↦ hnp hX.isProper

/-- For $m \ge 1$, affine $m$-space $\mathrm{Spec}(K[T_1, \dots, T_m])$ is not isomorphic to any
projective space $\mathbb{P}^n_K$. -/
theorem not_isProjectiveSpaceOver_mvPolynomial {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ¬ (Spec (.of (MvPolynomial (Fin m) K))).IsProjectiveSpaceOver K n :=
  not_isProjectiveSpaceOver_of_not_isProper K (not_isProper_mvPolynomial_of_one_le K hm) n

/-- The projective model of an elliptic Weierstrass curve $W / K$ is not isomorphic to any
projective space $\mathbb{P}^n_K$. -/
theorem not_isProjectiveSpaceOver_projModel (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) :
    ¬ W.projModel.IsProjectiveSpaceOver K n := by
  intro hX
  have hdim : n = 1 := by
    have h1 : (n : WithBot ℕ∞) = (1 : WithBot ℕ∞) :=
      hX.topologicalKrullDim_eq.symm.trans W.topologicalKrullDim_projModel
    exact_mod_cast h1
  subst hdim
  obtain ⟨e, he⟩ := hX
  let e' : W.projModel ≅ projectiveLine K :=
    e ≪≫ (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))).symm
  have : e'.hom.IsOver (Spec (.of K)) := ⟨by
    simp only [e', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [comp_over (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))).inv
        (Spec (.of K)), he.comp_over]⟩
  have hFano : W.projModel.IsSmoothFanoOver K :=
    (Scheme.isSmoothFanoOver_congr e').mpr (instIsSmoothFanoOverProjectiveLine K)
  exact not_isSmoothFanoOver_projModel K W hFano

/-- A polarized $K$-scheme $(X, \mathcal{L})$ is **isomorphic to $(\mathbb{P}^n_K,
\mathcal{O}_{\mathbb{P}^n_K}(1))$** if there is a $K$-scheme isomorphism $e : X \xrightarrow{\sim}
\mathbb{P}^n_K$ pulling back $[\mathcal{O}_{\mathbb{P}^n_K}(1)]$ to $[\mathcal{L}]$. -/
def IsPolarizedProjectiveSpaceOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (L : InvertibleSheaf X) : Prop :=
  ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
    LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) =
      LineBundleClass.mk L

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver`. -/
theorem isPolarizedProjectiveSpaceOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (L : InvertibleSheaf X) :
    X.IsPolarizedProjectiveSpaceOver K n L =
      (∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) =
          LineBundleClass.mk L) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceOver` by a $K$-scheme
isomorphism $X \cong \mathbb{P}^n_K$ pulling back $[\mathcal{O}_{\mathbb{P}^n_K}(1)]$ to
$[\mathcal{L}]$. -/
@[grind =]
theorem isPolarizedProjectiveSpaceOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {L : InvertibleSheaf X} :
    X.IsPolarizedProjectiveSpaceOver K n L ↔
      ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) =
          LineBundleClass.mk L := Iff.rfl

/-- Forgetting the polarization of $(\mathbb{P}^n_K, \mathcal{O}(1))$ gives
`IsProjectiveSpaceOver`. -/
theorem IsPolarizedProjectiveSpaceOver.isProjectiveSpaceOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveSpaceOver K n L) : X.IsProjectiveSpaceOver K n := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

/-- The polarization $\mathcal{L}$ on a polarized projective space is ample. -/
theorem IsPolarizedProjectiveSpaceOver.isAmple {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {L : InvertibleSheaf X} (h : X.IsPolarizedProjectiveSpaceOver K n L) : L.IsAmple := by
  obtain ⟨e, _, hL⟩ := h
  rw [InvertibleSheaf.isAmple_iff, ← hL]
  exact (isAmple_projectiveSpaceTwistingOne K n).pullback_of_isAffineHom e.hom

/-- `projectiveSpace K n` with `projectiveSpaceTwistingOne K n` is a polarized projective
$n$-space. -/
@[simp]
theorem isPolarizedProjectiveSpaceOver_self (n : ℕ) :
    (projectiveSpace K n).IsPolarizedProjectiveSpaceOver K n (projectiveSpaceTwistingOne K n) :=
  ⟨Iso.refl _, ⟨by simp⟩, LineBundleClass.pullback_id _⟩

/-- `projectiveLine K` with its degree-$1$ twisting sheaf is a polarized projective $1$-space. -/
theorem isPolarizedProjectiveSpaceOver_projectiveLine :
    (projectiveLine K).IsPolarizedProjectiveSpaceOver K 1
      (symTwistingOne K (Fin 2 → K)) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  refine ⟨e, inferInstance, ?_⟩
  rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]

/-- A polarized $K$-scheme $(X, \mathcal{L})$ is **isomorphic to $(\mathbb{P}^1_K,
\mathcal{O}_{\mathbb{P}^1_K}(2))$** (the polarized smooth plane conic) if there is a $K$-scheme
isomorphism $e : X \xrightarrow{\sim} \mathbb{P}^1_K$ pulling back
$[\mathcal{O}_{\mathbb{P}^1_K}(1)]^2$ to $[\mathcal{L}]$. -/
def IsPolarizedProjectiveLineQuadricOver (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) : Prop :=
  ∃ e : X ≅ projectiveSpace K 1, e.hom.IsOver (Spec (.of K)) ∧
    LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K 1) ^ 2) =
      LineBundleClass.mk L

/-- Definitional equality unfolding
`AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver`. -/
theorem isPolarizedProjectiveLineQuadricOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) :
    X.IsPolarizedProjectiveLineQuadricOver K L =
      (∃ e : X ≅ projectiveSpace K 1, e.hom.IsOver (Spec (.of K)) ∧
        LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K 1) ^ 2) =
          LineBundleClass.mk L) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsPolarizedProjectiveLineQuadricOver` by a
$K$-scheme isomorphism $X \cong \mathbb{P}^1_K$ pulling back
$[\mathcal{O}_{\mathbb{P}^1_K}(1)]^2$ to $[\mathcal{L}]$. -/
@[grind =]
theorem isPolarizedProjectiveLineQuadricOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} :
    X.IsPolarizedProjectiveLineQuadricOver K L ↔
      ∃ e : X ≅ projectiveSpace K 1, e.hom.IsOver (Spec (.of K)) ∧
        LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne K 1) ^ 2) =
          LineBundleClass.mk L := Iff.rfl

/-- Forgetting the degree-$2$ polarization gives `IsProjectiveSpaceOver K X 1`. -/
theorem IsPolarizedProjectiveLineQuadricOver.isProjectiveSpaceOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveLineQuadricOver K L) : X.IsProjectiveSpaceOver K 1 := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

/-- The degree-$2$ polarization on $(\mathbb{P}^1_K, \mathcal{O}(2))$ is ample. -/
theorem IsPolarizedProjectiveLineQuadricOver.isAmple {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (h : X.IsPolarizedProjectiveLineQuadricOver K L) : L.IsAmple := by
  obtain ⟨e, _, hL⟩ := h
  rw [InvertibleSheaf.isAmple_iff, ← hL]
  exact ((isAmple_projectiveSpaceTwistingOne K 1).pow (by decide)).pullback_of_isAffineHom e.hom

/-- `projectiveLine K` with its anticanonical bundle $\omega_{\mathbb{P}^1_K/K}^\vee \cong
\mathcal{O}(2)$ satisfies `IsPolarizedProjectiveLineQuadricOver`. -/
theorem isPolarizedProjectiveLineQuadricOver_projectiveLine :
    (projectiveLine K).IsPolarizedProjectiveLineQuadricOver K
      (anticanonicalSheaf K (projectiveLine K)) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  refine ⟨e, inferInstance, ?_⟩
  rw [← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
    projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
    e.hom_inv_id, LineBundleClass.pullback_id, mk_anticanonicalSheaf,
    anticanonicalClass_projectiveLine_eq_sq K]
  rfl

/-- A pair $(X, \mathcal{E})$ is **isomorphic to $(\mathbb{P}^n_K,
\mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r})$** if there is a $K$-scheme isomorphism
$e : X \xrightarrow{\sim} \mathbb{P}^n_K$ pulling back
$\mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r}$ to $\mathcal{E}$. -/
def IsPolarizedProjectiveSpaceSplitOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n r : ℕ)
    (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
    Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
      (FiniteLocallyFreeSheaf.FixedRank.lineSum (projectiveSpaceTwistingOne K n) r).obj ≅ E)

/-- Definitional equality unfolding
`AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceSplitOver`. -/
theorem isPolarizedProjectiveSpaceSplitOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (n r : ℕ) (E : FiniteLocallyFreeSheaf X) :
    X.IsPolarizedProjectiveSpaceSplitOver K n r E =
      (∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
          (FiniteLocallyFreeSheaf.FixedRank.lineSum (projectiveSpaceTwistingOne K n) r).obj ≅
            E)) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceSplitOver` by a
$K$-scheme isomorphism $X \cong \mathbb{P}^n_K$ pulling back
$\mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r}$ to $\mathcal{E}$. -/
@[grind =]
theorem isPolarizedProjectiveSpaceSplitOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n r : ℕ} {E : FiniteLocallyFreeSheaf X} :
    X.IsPolarizedProjectiveSpaceSplitOver K n r E ↔
      ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
          (FiniteLocallyFreeSheaf.FixedRank.lineSum (projectiveSpaceTwistingOne K n) r).obj ≅
            E) := Iff.rfl

/-- Forgetting the split bundle gives `IsProjectiveSpaceOver`. -/
theorem IsPolarizedProjectiveSpaceSplitOver.isProjectiveSpaceOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n r : ℕ} {E : FiniteLocallyFreeSheaf X}
    (h : X.IsPolarizedProjectiveSpaceSplitOver K n r E) : X.IsProjectiveSpaceOver K n := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

private noncomputable def lineSumOneTwistingIso (n : ℕ) :
    (FiniteLocallyFreeSheaf.FixedRank.lineSum (projectiveSpaceTwistingOne K n) 1).obj ≅
      (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace K n)).obj
        (projectiveSpaceTwistingOne K n) :=
  ((FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree (projectiveSpace K n) 1).mapIso
    (FiniteLocallyFreeSheaf.FixedRank.lineSumOneIso (projectiveSpaceTwistingOne K n))) ≪≫
    eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj (projectiveSpace K n)
      (projectiveSpaceTwistingOne K n))

/-- In rank $1$, `IsPolarizedProjectiveSpaceSplitOver K X n 1 L` implies
`IsPolarizedProjectiveSpaceOver K X n L`. -/
theorem IsPolarizedProjectiveSpaceSplitOver.isPolarizedProjectiveSpaceOver_of_rank_one
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveSpaceSplitOver K n 1
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) :
    X.IsPolarizedProjectiveSpaceOver K n L := by
  obtain ⟨e, he, ⟨iso⟩⟩ := h
  refine ⟨e, he, ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  let iso' : (InvertibleSheaf.pullback e.hom).obj (projectiveSpaceTwistingOne K n) ≅ L :=
    ObjectProperty.isoMk _
      (eqToIso (InvertibleSheaf.pullback_obj_obj e.hom (projectiveSpaceTwistingOne K n)) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e.hom
          ((InvertibleSheaf.toFiniteLocallyFree (projectiveSpace K n)).obj
            (projectiveSpaceTwistingOne K n))).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
          (((FiniteLocallyFreeSheaf.pullback e.hom).mapIso (lineSumOneTwistingIso K n)).symm ≪≫
            iso))
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso iso'⟩

/-- In rank $1$, `IsPolarizedProjectiveSpaceOver K X n L` implies
`IsPolarizedProjectiveSpaceSplitOver K X n 1 L`. -/
theorem IsPolarizedProjectiveSpaceOver.isPolarizedProjectiveSpaceSplitOver_one
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveSpaceOver K n L) :
    X.IsPolarizedProjectiveSpaceSplitOver K n 1
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) := by
  obtain ⟨e, he, hL⟩ := h
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at hL
  obtain ⟨isoL⟩ := hL
  refine ⟨e, he, ⟨(FiniteLocallyFreeSheaf.pullback e.hom).mapIso (lineSumOneTwistingIso K n) ≪≫
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e.hom
          ((InvertibleSheaf.toFiniteLocallyFree (projectiveSpace K n)).obj
            (projectiveSpaceTwistingOne K n))) ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj e.hom
          (projectiveSpaceTwistingOne K n)).symm ≪≫ isoL)⟩⟩

/-- A pair $(X, \mathcal{E})$ is **isomorphic to
$(\mathbb{P}^n_K, \mathcal{T}_{\mathbb{P}^n_K/K})$** if there is a $K$-scheme isomorphism
$e : X \xrightarrow{\sim} \mathbb{P}^n_K$ pulling back $\mathcal{T}_{\mathbb{P}^n_K/K}$ to
$\mathcal{E}$. -/
def IsPolarizedProjectiveSpaceTangentOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
    Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
      (relativeTangentSheaf K (projectiveSpace K n)) ≅ E)

/-- Definitional equality unfolding
`AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceTangentOver`. -/
theorem isPolarizedProjectiveSpaceTangentOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (E : FiniteLocallyFreeSheaf X) :
    X.IsPolarizedProjectiveSpaceTangentOver K n E =
      (∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
          (relativeTangentSheaf K (projectiveSpace K n)) ≅ E)) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsPolarizedProjectiveSpaceTangentOver` by a
$K$-scheme isomorphism $X \cong \mathbb{P}^n_K$ pulling back $\mathcal{T}_{\mathbb{P}^n_K/K}$ to
$\mathcal{E}$. -/
@[grind =]
theorem isPolarizedProjectiveSpaceTangentOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {E : FiniteLocallyFreeSheaf X} :
    X.IsPolarizedProjectiveSpaceTangentOver K n E ↔
      ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) ∧
        Nonempty ((FiniteLocallyFreeSheaf.pullback e.hom).obj
          (relativeTangentSheaf K (projectiveSpace K n)) ≅ E) := Iff.rfl

/-- Forgetting the tangent polarization gives `IsProjectiveSpaceOver`. -/
theorem IsPolarizedProjectiveSpaceTangentOver.isProjectiveSpaceOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {E : FiniteLocallyFreeSheaf X}
    (h : X.IsPolarizedProjectiveSpaceTangentOver K n E) : X.IsProjectiveSpaceOver K n := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

private theorem anticanonicalClass_projectiveSpace_one :
    anticanonicalClass K (projectiveSpace K 1) =
      LineBundleClass.mk (projectiveSpaceTwistingOne K 1) ^ 2 := by
  let eP : projectiveLine K ≅ projectiveSpace K 1 :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  have : eP.hom.IsOver (Spec (.of K)) := inferInstance
  have : eP.inv.IsOver (Spec (.of K)) := inferInstance
  have hαP : LineBundleClass.pullback eP.hom (anticanonicalClass K (projectiveSpace K 1)) =
      anticanonicalClass K (projectiveLine K) :=
    pullback_anticanonicalClass_of_iso K eP
  have hinv : LineBundleClass.pullback eP.inv (anticanonicalClass K (projectiveLine K)) =
      anticanonicalClass K (projectiveSpace K 1) := by
    rw [← hαP, LineBundleClass.pullback_comp, eP.inv_hom_id, LineBundleClass.pullback_id]
  rw [← hinv, anticanonicalClass_projectiveLine_eq_sq K,
    ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
    projectiveSpaceTwistingOne_def, LineBundleClass.pullback_mk]
  rfl

/-- In dimension $1$, if an invertible sheaf $\mathcal{L}$ on $X$ satisfies
`IsPolarizedProjectiveSpaceTangentOver K X 1 L`, then $(X, \mathcal{L}) \cong
(\mathbb{P}^1_K, \mathcal{O}(2))$ (`IsPolarizedProjectiveLineQuadricOver`). -/
theorem IsPolarizedProjectiveSpaceTangentOver.isPolarizedProjectiveLineQuadricOver_of_rank_one
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveSpaceTangentOver K 1
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) :
    X.IsPolarizedProjectiveLineQuadricOver K L := by
  obtain ⟨e, he, ⟨iso⟩⟩ := h
  refine ⟨e, he, ?_⟩
  have hT : (relativeTangentSheaf K (projectiveSpace K 1)).obj ≅
      (anticanonicalSheaf K (projectiveSpace K 1)).obj :=
    relativeTangentSheafIsoAnticanonicalSheaf K (projectiveSpace K 1)
  rw [← anticanonicalClass_projectiveSpace_one K, ← mk_anticanonicalSheaf,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj e.hom _) ≪≫
    (Scheme.Modules.pullback e.hom).mapIso hT.symm ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e.hom _).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso iso⟩

/-- Conversely, in dimension $1$, if $(X, \mathcal{L}) \cong (\mathbb{P}^1_K, \mathcal{O}(2))$
(`IsPolarizedProjectiveLineQuadricOver`), then $(X, \mathcal{L})$ satisfies
`IsPolarizedProjectiveSpaceTangentOver K X 1`. -/
theorem IsPolarizedProjectiveLineQuadricOver.isPolarizedProjectiveSpaceTangentOver_of_rank_one
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (h : X.IsPolarizedProjectiveLineQuadricOver K L) :
    X.IsPolarizedProjectiveSpaceTangentOver K 1
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) := by
  obtain ⟨e, he, hL⟩ := h
  have hT : (relativeTangentSheaf K (projectiveSpace K 1)).obj ≅
      (anticanonicalSheaf K (projectiveSpace K 1)).obj :=
    relativeTangentSheafIsoAnticanonicalSheaf K (projectiveSpace K 1)
  rw [← anticanonicalClass_projectiveSpace_one K, ← mk_anticanonicalSheaf,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at hL
  obtain ⟨isoL⟩ := hL
  refine ⟨e, he, ⟨ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e.hom _) ≪≫
      (Scheme.Modules.pullback e.hom).mapIso hT ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj e.hom _).symm ≪≫ isoL)⟩⟩

/-- In dimension $1$, an invertible sheaf $\mathcal{L}$ satisfies
`IsPolarizedProjectiveSpaceTangentOver K X 1` if and only if $(X, \mathcal{L}) \cong
(\mathbb{P}^1_K, \mathcal{O}(2))$. -/
theorem isPolarizedProjectiveSpaceTangentOver_one_iff_isPolarizedProjectiveLineQuadricOver
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X} :
    X.IsPolarizedProjectiveSpaceTangentOver K 1 ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ↔
      X.IsPolarizedProjectiveLineQuadricOver K L :=
  ⟨IsPolarizedProjectiveSpaceTangentOver.isPolarizedProjectiveLineQuadricOver_of_rank_one K,
    IsPolarizedProjectiveLineQuadricOver.isPolarizedProjectiveSpaceTangentOver_of_rank_one K⟩

/-- `projectiveLine K` with its tangent bundle satisfies
`IsPolarizedProjectiveSpaceTangentOver K (projectiveLine K) 1`. -/
theorem isPolarizedProjectiveSpaceTangentOver_projectiveLine :
    (projectiveLine K).IsPolarizedProjectiveSpaceTangentOver K 1
      (relativeTangentSheaf K (projectiveLine K)) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  refine ⟨e, inferInstance, ⟨?_⟩⟩
  have : e.hom.IsOver (Spec (.of K)) := inferInstance
  have hdiff : (FiniteLocallyFreeSheaf.pullback e.hom).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials K (projectiveSpace K 1)) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials K (projectiveLine K) :=
    pullbackRelativeDifferentialsIso K e.hom
  exact (FiniteLocallyFreeSheaf.pullbackDualNatIso (f := e.hom)).app
      (op (FiniteLocallyFreeSheaf.relativeDifferentials K (projectiveSpace K 1))) ≪≫
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso hdiff.op).symm

/-- A $K$-scheme $X$ is a **smooth $n$-dimensional hyperquadric over $K$** if it is $K$-isomorphic
to a smooth degree-$2$ projective hypersurface $V_+(q) \subset \mathbb{P}^{n+1}_K$. -/
def IsSmoothHyperquadricOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) : Prop :=
  ∃ (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
    q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
      ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K))

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.IsSmoothHyperquadricOver`. -/
theorem isSmoothHyperquadricOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    X.IsSmoothHyperquadricOver K n =
      (∃ (q : MvPolynomial (Fin (n + 2)) K)
        (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
        q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
          ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K))) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsSmoothHyperquadricOver` by a $K$-scheme
isomorphism to a smooth degree-$2$ projective hypersurface $V_+(q) \subset \mathbb{P}^{n+1}_K$. -/
@[grind =]
theorem isSmoothHyperquadricOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} :
    X.IsSmoothHyperquadricOver K n ↔
      ∃ (q : MvPolynomial (Fin (n + 2)) K)
        (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
        q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
          ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K)) := Iff.rfl

/-- Every smooth hyperquadric over $K$ is proper over $\mathrm{Spec}\,K$. -/
theorem IsSmoothHyperquadricOver.isProper {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (hX : X.IsSmoothHyperquadricOver K n) : IsProper (X ↘ Spec (.of K)) := by
  obtain ⟨_, _, _, _, e, he⟩ := hX
  rw [← he.comp_over]
  infer_instance

/-- A non-proper $K$-scheme cannot be a smooth hyperquadric over $K$. -/
theorem not_isSmoothHyperquadricOver_of_not_isProper {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hnp : ¬ IsProper (X ↘ Spec (.of K))) (n : ℕ) : ¬ X.IsSmoothHyperquadricOver K n :=
  fun hX ↦ hnp hX.isProper

/-- For $m \ge 1$, affine $m$-space $\mathrm{Spec}(K[T_1, \dots, T_m])$ is not a smooth
hyperquadric over $K$. -/
theorem not_isSmoothHyperquadricOver_mvPolynomial {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ¬ (Spec (.of (MvPolynomial (Fin m) K))).IsSmoothHyperquadricOver K n :=
  not_isSmoothHyperquadricOver_of_not_isProper K (not_isProper_mvPolynomial_of_one_le K hm) n

/-- A polarized $K$-scheme $(X, \mathcal{L})$ is a **polarized smooth $n$-dimensional hyperquadric
$(Q_n, \mathcal{O}_{Q_n}(1))$** if it is $K$-isomorphic to a smooth degree-$2$ hypersurface
$V_+(q) \subset \mathbb{P}^{n+1}_K$ pulling back $[\mathcal{O}_{\mathbb{P}^{n+1}_K}(1)]$ to
$[\mathcal{L}]$. -/
def IsPolarizedHyperquadricOver (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (L : InvertibleSheaf X) : Prop :=
  ∃ (q : MvPolynomial (Fin (n + 2)) K)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
    q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
      ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K)) ∧
        LineBundleClass.pullback (e.hom ≫ quadricHypersurfaceι K n q hq)
          (LineBundleClass.mk (projectiveSpaceTwistingOne K (n + 1))) = LineBundleClass.mk L

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver`. -/
theorem isPolarizedHyperquadricOver_def (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ)
    (L : InvertibleSheaf X) :
    X.IsPolarizedHyperquadricOver K n L =
      (∃ (q : MvPolynomial (Fin (n + 2)) K)
        (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
        q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
          ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K)) ∧
            LineBundleClass.pullback (e.hom ≫ quadricHypersurfaceι K n q hq)
              (LineBundleClass.mk (projectiveSpaceTwistingOne K (n + 1))) =
              LineBundleClass.mk L) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.IsPolarizedHyperquadricOver` by a $K$-scheme
isomorphism to a smooth degree-$2$ projective hypersurface pulling back
$[\mathcal{O}_{\mathbb{P}^{n+1}_K}(1)]$ to $[\mathcal{L}]$. -/
@[grind =]
theorem isPolarizedHyperquadricOver_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {L : InvertibleSheaf X} :
    X.IsPolarizedHyperquadricOver K n L ↔
      ∃ (q : MvPolynomial (Fin (n + 2)) K)
        (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2),
        q ≠ 0 ∧ Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) ∧
          ∃ e : X ≅ quadricHypersurface K n q hq, e.hom.IsOver (Spec (.of K)) ∧
            LineBundleClass.pullback (e.hom ≫ quadricHypersurfaceι K n q hq)
              (LineBundleClass.mk (projectiveSpaceTwistingOne K (n + 1))) =
              LineBundleClass.mk L := Iff.rfl

/-- Forgetting the polarization of a polarized smooth hyperquadric gives
`IsSmoothHyperquadricOver`. -/
theorem IsPolarizedHyperquadricOver.isSmoothHyperquadricOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {L : InvertibleSheaf X}
    (h : X.IsPolarizedHyperquadricOver K n L) : X.IsSmoothHyperquadricOver K n := by
  obtain ⟨q, hq, hq0, hsm, e, he, _⟩ := h
  exact ⟨q, hq, hq0, hsm, e, he⟩

/-- The hyperplane polarization on a polarized smooth hyperquadric is ample. -/
theorem IsPolarizedHyperquadricOver.isAmple {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {L : InvertibleSheaf X} (h : X.IsPolarizedHyperquadricOver K n L) : L.IsAmple := by
  obtain ⟨q, hq, _, _, e, _, hL⟩ := h
  rw [InvertibleSheaf.isAmple_iff, ← hL]
  exact (isAmple_projectiveSpaceTwistingOne K (n + 1)).pullback_of_isAffineHom
    (e.hom ≫ quadricHypersurfaceι K n q hq)

/-- A non-proper $K$-scheme cannot be a polarized smooth hyperquadric over $K$. -/
theorem not_isPolarizedHyperquadricOver_of_not_isProper {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hnp : ¬ IsProper (X ↘ Spec (.of K))) (n : ℕ) (L : InvertibleSheaf X) :
    ¬ X.IsPolarizedHyperquadricOver K n L :=
  fun hX ↦ not_isSmoothHyperquadricOver_of_not_isProper K hnp n hX.isSmoothHyperquadricOver

/-- For $m \ge 1$, affine $m$-space $\mathrm{Spec}(K[T_1, \dots, T_m])$ with any invertible sheaf
is not a polarized smooth hyperquadric over $K$. -/
theorem not_isPolarizedHyperquadricOver_mvPolynomial {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (L : InvertibleSheaf (Spec (.of (MvPolynomial (Fin m) K)))) :
    ¬ (Spec (.of (MvPolynomial (Fin m) K))).IsPolarizedHyperquadricOver K n L :=
  not_isPolarizedHyperquadricOver_of_not_isProper K (not_isProper_mvPolynomial_of_one_le K hm) n L

section StandardConicWitness

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem standardConic_isHomogeneous :
    (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
        MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
  have h02 : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) :
      MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X K (2 : Fin 3))
  have h1 : ((MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2).IsHomogeneous 2 := by
    simpa [sq] using
      (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul (MvPolynomial.isHomogeneous_X K (1 : Fin 3))
  exact h02.sub h1

private theorem standardConic_ne_zero :
    (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
        MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have heval := congrArg (MvPolynomial.eval ![1, 0, 1]) h
  simp at heval

private theorem smooth_standardConic
    (hq : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
      MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) K 2) :
    Smooth (quadricHypersurface K 1 (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)
      hq ↘ Spec (.of K)) := by
  have hsm : SmoothOfRelativeDimension 1
      (projectivePlaneCurve (standardConic_isHomogeneous K) ↘ Spec (.of K)) := by
    refine projectivePlaneCurve.smoothOfRelativeDimension (K := AlgebraicClosure K)
      (standardConic_isHomogeneous K) fun b hb hzero ↦ ?_
    by_contra hgrad
    push Not at hgrad
    have h0 : b 2 = 0 := by
      have hp0 := hgrad 0
      have hd0 : MvPolynomial.pderiv (0 : Fin 3)
          (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
            MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) = MvPolynomial.X 2 := by
        simp [sq]
      rw [hd0, MvPolynomial.aeval_X] at hp0
      exact hp0
    have h2 : b 0 = 0 := by
      have hp2 := hgrad 2
      have hd2 : MvPolynomial.pderiv (2 : Fin 3)
          (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
            MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) = MvPolynomial.X 0 := by
        simp [sq]
      rw [hd2, MvPolynomial.aeval_X] at hp2
      exact hp2
    have h1 : b 1 = 0 := by
      simpa [h0, h2] using hzero
    apply hb
    ext i
    fin_cases i
    · exact h2
    · exact h1
    · exact h0
  have hsm' : Smooth (projectivePlaneCurve (standardConic_isHomogeneous K) ↘ Spec (.of K)) :=
    @SmoothOfRelativeDimension.smooth 1 _ _ _ hsm
  have hideal :
      projectivePlaneCurve.ideal (standardConic_isHomogeneous K) =
        quadricHomIdeal K 1 (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) hq := by
    ext p
    simp [projectivePlaneCurve.toIdeal_ideal]
  have htransport :
      ∀ {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K)},
        I = J → Smooth (Proj I.quotientGrading ↘ Spec (.of K)) →
          Smooth (Proj J.quotientGrading ↘ Spec (.of K)) := by
    rintro I J rfl h; exact h
  exact htransport hideal hsm'

/-- Under standard Lean axioms, positive witness for `IsSmoothHyperquadricOver`: over any field
$K$ (in any
characteristic, including characteristic $2$), the smooth plane conic
$V_+(X_0 X_2 - X_1^2) \subset \mathbb{P}^2_K$ is a smooth $1$-dimensional hyperquadric over $K$. -/
theorem isSmoothHyperquadricOver_standardConic
    (hq : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
      MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) K 2) :
    (quadricHypersurface K 1 (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)
      hq).IsSmoothHyperquadricOver K 1 :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2, hq, standardConic_ne_zero K,
    smooth_standardConic K hq, Iso.refl _, ⟨by simp⟩⟩

/-- Under standard Lean axioms, positive witness for `IsPolarizedHyperquadricOver`: over any field
$K$ (in any
characteristic, including characteristic $2$), the smooth plane conic
$V_+(X_0 X_2 - X_1^2) \subset \mathbb{P}^2_K$ with its hyperplane polarization
$\iota^* \mathcal{O}_{\mathbb{P}^2_K}(1)$ is a polarized smooth $1$-dimensional hyperquadric
over $K$. -/
theorem isPolarizedHyperquadricOver_standardConic
    (hq : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
      MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) K 2) :
    (quadricHypersurface K 1 (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)
      hq).IsPolarizedHyperquadricOver K 1
      ((InvertibleSheaf.pullback (quadricHypersurfaceι K 1
        (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)
        hq)).obj (projectiveSpaceTwistingOne K 2)) :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2, hq, standardConic_ne_zero K,
    smooth_standardConic K hq, Iso.refl _, ⟨by simp⟩, by
      rw [Iso.refl_hom, Category.id_comp, LineBundleClass.pullback_mk]⟩

end StandardConicWitness

end Scheme

end AlgebraicGeometry
