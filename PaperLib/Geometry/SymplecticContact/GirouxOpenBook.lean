module

public import PaperLib.Geometry.Contact.Submanifold
public import PaperLib.Geometry.Symplectic.ProductFibration
public import PaperLib.Geometry.SymplecticFloer.ContactOpenBook.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Open Book Decompositions and Giroux Compatibility

This module develops manifold-level open book decompositions and Giroux compatibility for contact
forms on smooth odd-dimensional manifolds, proving page symplecticity, Reeb transversality,
diffeomorphism/strict-contactomorphism/positive-rescaling invariance, and the restricted-contact
Liouville boundary bridge to `PaperLib.ContactOpenBook.AbstractContactOpenBook` under standard Lean
axioms (see `PaperLib.Geometry.SymplecticContact.GirouxThreeDim` for the Hopf open book on $S^3$,
the closed-torus exact-page obstruction, and Giroux's three-dimensional open book existence
theorem):

1. **Open book decompositions and Giroux compatibility (`Contact.IsOpenBookCollar`,
   `Contact.IsOpenBookDecomposition`, `Contact.IsGirouxCompatible`)**: codimension-two smooth
   binding embeddings $i_B \colon B \hookrightarrow Y$ with radial tubular collar
   $\psi \colon B \times D^2_r \to Y$, smooth submersion $\pi \colon Y \setminus i_B(B) \to S^1$,
   positive contact restriction $i_B^* \alpha$, angular Reeb positivity $d\theta(d\pi(R_\alpha)) >
   0$ away from the binding, and normal-disk $d\alpha$-positivity ensuring page-boundary
   orientation compatibility across multi-component bindings.
2. **Page symplecticity, Reeb transversality, invariance, and Liouville bridge**: under standard
   Lean axioms, $\ker d\pi_y$ is $d\alpha_y$-symplectic with
   $T_y Y = \ker d\pi_y \oplus \mathbb{R} \cdot R_\alpha(y)$ away from $i_B(B)$; diffeomorphisms,
   strict contactomorphisms, and positive constant rescalings preserve these structures; and
   `PaperLib.ContactOpenBook.AbstractContactOpenBook` induces regular restricted-contact page
   boundaries.

## Main declarations

- `Contact.IsOpenBookCollar`, `Contact.IsOpenBookDecomposition`, `Contact.pageTangentSpace`,
  `Contact.IsGirouxCompatible`.
- `Contact.isCompl_pageTangentSpace_span_reebVectorField`,
  `Contact.nondegenerate_restrict_mextDeriv_pageTangentSpace`,
  `Contact.pageSymplecticFormAtOfPos`,
  `Contact.IsGirouxCompatible.isCompl_pageTangentSpace_span_reebVectorField`,
  `Contact.IsGirouxCompatible.nondegenerate_restrict_pageTangentSpace`,
  `Contact.IsGirouxCompatible.pageSymplecticFormAt`.
- `Contact.IsOpenBookDecomposition.diffeomorph`,
  `Contact.isOpenBookDecomposition_diffeomorph_iff`,
  `Contact.IsGirouxCompatible.strictContactomorphism`,
  `Contact.isGirouxCompatible_strictContactomorphism_iff`,
  `Contact.IsGirouxCompatible.smul`,
  `Contact.abstractContactOpenBook_restrictedContactBoundary`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Sections 4.4.2 and 7.3.
* J. B. Etnyre, *Lectures on open book decompositions and contact structures*, Clay Mathematics
  Proceedings **5**, Amer. Math. Soc., 2006, pp. 103–141.
-/

public section

noncomputable section

open Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Contact

attribute [local instance] finrank_real_complex_fact'

/-! ### 1. Open Book Decompositions, Giroux Compatibility, and Page Symplecticity -/

section OpenBookDefs

variable {E H Y F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  [TopologicalSpace B] [ChartedSpace H' B]
  [TopologicalSpace Y] [ChartedSpace H Y]

/-- A smooth partial diffeomorphism `ψ` from an open neighborhood of `B × {0}` in `B × ℂ` to `Y`
is an **open book collar** of radius `r > 0` for `(i_B, π)` if `Set.univ ×ˢ Metric.ball 0 r` lies
in `ψ.source`, `ψ (b, 0) = i_B b` for every `b : B`, and on `0 < ‖w‖ < r` the page projection
reads radially as `(π (ψ (b, w)) : ℂ) = w / ‖w‖`. -/
@[expose] def IsOpenBookCollar (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    (i_B : B → Y) (π : Y → Circle) (r : ℝ)
    (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞) : Prop :=
  0 < r ∧ Set.univ ×ˢ Metric.ball (0 : ℂ) r ⊆ ψ.source ∧
    (∀ b : B, ψ (b, 0) = i_B b) ∧
    ∀ b : B, ∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 → (π (ψ (b, w)) : ℂ) = w / ‖w‖

/-- Unapplied defining equation for `Contact.IsOpenBookCollar`. -/
theorem isOpenBookCollar_def (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    (i_B : B → Y) (π : Y → Circle) (r : ℝ)
    (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞) :
    IsOpenBookCollar J I i_B π r ψ =
      (0 < r ∧ Set.univ ×ˢ Metric.ball (0 : ℂ) r ⊆ ψ.source ∧
        (∀ b : B, ψ (b, 0) = i_B b) ∧
        ∀ b : B, ∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 → (π (ψ (b, w)) : ℂ) = w / ‖w‖) :=
  rfl

/-- Applied characterization of `Contact.IsOpenBookCollar`. -/
@[simp, grind =]
theorem isOpenBookCollar_iff {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
    {i_B : B → Y} {π : Y → Circle} {r : ℝ}
    {ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞} :
    IsOpenBookCollar J I i_B π r ψ ↔
      0 < r ∧ Set.univ ×ˢ Metric.ball (0 : ℂ) r ⊆ ψ.source ∧
        (∀ b : B, ψ (b, 0) = i_B b) ∧
        ∀ b : B, ∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 → (π (ψ (b, w)) : ℂ) = w / ‖w‖ :=
  Iff.rfl

/-- Punctured collar points `ψ (b, w)` with `0 < ‖w‖ < r` are disjoint from `Set.range i_B`. -/
theorem IsOpenBookCollar.apply_notMem_range
    {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
    {i_B : B → Y} {π : Y → Circle} {r : ℝ}
    {ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞}
    (hψ : IsOpenBookCollar J I i_B π r ψ) (b : B) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) r) (hw0 : w ≠ 0) :
    ψ (b, w) ∉ Set.range i_B := by
  rcases hψ with ⟨hr, hsrc, hzero, -⟩
  rintro ⟨b', hb'⟩
  have hbw : (b, w) ∈ ψ.source := hsrc ⟨mem_univ b, hw⟩
  have hb0 : (b', (0 : ℂ)) ∈ ψ.source := hsrc ⟨mem_univ b', mem_ball_self hr⟩
  have heq : (b', (0 : ℂ)) = (b, w) :=
    ψ.toPartialEquiv.injOn hb0 hbw ((hzero b').trans hb')
  exact hw0 (congrArg Prod.snd heq).symm

/-- The **page tangent space** `ker (mfderiv I (𝓡 1) π y)` of `π : Y → Circle` at `y : Y`. -/
@[expose] def pageTangentSpace (I : ModelWithCorners ℝ E H) (π : Y → Circle) (y : Y) :
    Submodule ℝ (TangentSpace I y) :=
  LinearMap.ker (mfderiv I (𝓡 1) π y).toLinearMap

/-- Unapplied defining equation for `Contact.pageTangentSpace`. -/
theorem pageTangentSpace_def (I : ModelWithCorners ℝ E H) (π : Y → Circle) (y : Y) :
    pageTangentSpace I π y = LinearMap.ker (mfderiv I (𝓡 1) π y).toLinearMap :=
  rfl

/-- Membership characterization for `Contact.pageTangentSpace`. -/
@[simp, grind =]
theorem mem_pageTangentSpace_iff {I : ModelWithCorners ℝ E H} {π : Y → Circle} {y : Y}
    {v : TangentSpace I y} :
    v ∈ pageTangentSpace I π y ↔ mfderiv I (𝓡 1) π y v = 0 :=
  Iff.rfl

/-- An **open book decomposition** `(i_B, π)` of a smooth manifold `Y` with binding `B` consists
of a nonempty compact codimension-two smooth embedding `i_B : B → Y` with closed image, a smooth
submersion `π : Y → Circle` on `(Set.range i_B)ᶜ`, and a radial binding collar `ψ` around `B`. -/
@[expose] def IsOpenBookDecomposition (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    (i_B : B → Y) (π : Y → Circle) : Prop :=
  IsSmoothEmbedding J I ∞ i_B ∧
    Nonempty B ∧
    CompactSpace B ∧
    IsClosed (Set.range i_B) ∧
    Module.finrank ℝ F + 2 = Module.finrank ℝ E ∧
    ContMDiffOn I (𝓡 1) ∞ π (Set.range i_B)ᶜ ∧
    (∀ y ∉ Set.range i_B, Surjective (mfderiv I (𝓡 1) π y)) ∧
    ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
      IsOpenBookCollar J I i_B π r ψ

/-- Unapplied defining equation for `Contact.IsOpenBookDecomposition`. -/
theorem isOpenBookDecomposition_def (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    (i_B : B → Y) (π : Y → Circle) :
    IsOpenBookDecomposition J I i_B π =
      (IsSmoothEmbedding J I ∞ i_B ∧
        Nonempty B ∧
        CompactSpace B ∧
        IsClosed (Set.range i_B) ∧
        Module.finrank ℝ F + 2 = Module.finrank ℝ E ∧
        ContMDiffOn I (𝓡 1) ∞ π (Set.range i_B)ᶜ ∧
        (∀ y ∉ Set.range i_B, Surjective (mfderiv I (𝓡 1) π y)) ∧
        ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
          IsOpenBookCollar J I i_B π r ψ) :=
  rfl

/-- Applied characterization of `Contact.IsOpenBookDecomposition`. -/
@[simp, grind =]
theorem isOpenBookDecomposition_iff {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
    {i_B : B → Y} {π : Y → Circle} :
    IsOpenBookDecomposition J I i_B π ↔
      IsSmoothEmbedding J I ∞ i_B ∧
        Nonempty B ∧
        CompactSpace B ∧
        IsClosed (Set.range i_B) ∧
        Module.finrank ℝ F + 2 = Module.finrank ℝ E ∧
        ContMDiffOn I (𝓡 1) ∞ π (Set.range i_B)ᶜ ∧
        (∀ y ∉ Set.range i_B, Surjective (mfderiv I (𝓡 1) π y)) ∧
        ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
          IsOpenBookCollar J I i_B π r ψ :=
  Iff.rfl

/-- **Giroux compatibility** of a smooth 1-form `α` on `Y` with an open book `(i_B, π)`:
`(i_B, π)` is an open book decomposition, `α` is a contact form on `Y`, `i_B^* α` is a contact
form on `B`, the Reeb vector field `R_α` pairs positively with `π^* dθ` everywhere away from
`Set.range i_B`, and `(i_B, π)` admits a radial binding collar `ψ` along which `dα` is positive
on the oriented normal disk `(∂_x, ∂_y)` at every `b : B` (ensuring compatibility of the contact
orientation of `B` with the page-boundary orientation across all components of `B`). -/
@[expose] def IsGirouxCompatible (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    [IsManifold J ∞ B] [IsManifold I ∞ Y]
    (α : SmoothForm I Y ℝ 1) (i_B : B → Y) (π : Y → Circle) : Prop :=
  IsOpenBookDecomposition J I i_B π ∧
    α.IsContactForm ∧
    (∃ hi_B : ContMDiff J I ∞ i_B, (SmoothForm.mpullback i_B hi_B α).IsContactForm) ∧
    (∀ y ∉ Set.range i_B,
      0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) ∧
    ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
      IsOpenBookCollar J I i_B π r ψ ∧
      ∀ b : B, 0 < mextDeriv α.1 (i_B b)
        ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)),
          mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), Complex.I)]

/-- Unapplied defining equation for `Contact.IsGirouxCompatible`. -/
theorem isGirouxCompatible_def (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H)
    [IsManifold J ∞ B] [IsManifold I ∞ Y]
    (α : SmoothForm I Y ℝ 1) (i_B : B → Y) (π : Y → Circle) :
    IsGirouxCompatible J I α i_B π =
      (IsOpenBookDecomposition J I i_B π ∧
        α.IsContactForm ∧
        (∃ hi_B : ContMDiff J I ∞ i_B, (SmoothForm.mpullback i_B hi_B α).IsContactForm) ∧
        (∀ y ∉ Set.range i_B,
          0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) ∧
        ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
          IsOpenBookCollar J I i_B π r ψ ∧
          ∀ b : B, 0 < mextDeriv α.1 (i_B b)
            ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)),
              mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), Complex.I)]) :=
  rfl

/-- Applied characterization of `Contact.IsGirouxCompatible`. -/
@[simp, grind =]
theorem isGirouxCompatible_iff {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
    [IsManifold J ∞ B] [IsManifold I ∞ Y]
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle} :
    IsGirouxCompatible J I α i_B π ↔
      IsOpenBookDecomposition J I i_B π ∧
        α.IsContactForm ∧
        (∃ hi_B : ContMDiff J I ∞ i_B, (SmoothForm.mpullback i_B hi_B α).IsContactForm) ∧
        (∀ y ∉ Set.range i_B,
          0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) ∧
        ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
          IsOpenBookCollar J I i_B π r ψ ∧
          ∀ b : B, 0 < mextDeriv α.1 (i_B b)
            ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)),
              mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), Complex.I)] :=
  Iff.rfl

namespace IsOpenBookDecomposition

variable {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
  {i_B : B → Y} {π : Y → Circle}

/-- The binding map of an open book decomposition is a smooth embedding. -/
theorem isSmoothEmbedding (h : IsOpenBookDecomposition J I i_B π) :
    IsSmoothEmbedding J I ∞ i_B := h.1

/-- The binding map of an open book decomposition is smooth (`C^∞`). -/
theorem contMDiff_binding (h : IsOpenBookDecomposition J I i_B π) :
    ContMDiff J I ∞ i_B := h.1.contMDiff

/-- The binding of an open book decomposition is nonempty. -/
theorem nonempty (h : IsOpenBookDecomposition J I i_B π) : Nonempty B := h.2.1

/-- The binding of an open book decomposition is compact. -/
theorem compactSpace (h : IsOpenBookDecomposition J I i_B π) : CompactSpace B := h.2.2.1

/-- The binding image `Set.range i_B` is closed in `Y`. -/
theorem isClosed_range (h : IsOpenBookDecomposition J I i_B π) :
    IsClosed (Set.range i_B) := h.2.2.2.1

/-- The binding has real codimension two: `finrank ℝ F + 2 = finrank ℝ E`. -/
theorem finrank_add_two (h : IsOpenBookDecomposition J I i_B π) :
    Module.finrank ℝ F + 2 = Module.finrank ℝ E := h.2.2.2.2.1

/-- Smoothness of the page projection away from the binding. -/
theorem contMDiffOn_pageProj (h : IsOpenBookDecomposition J I i_B π) :
    ContMDiffOn I (𝓡 1) ∞ π (Set.range i_B)ᶜ := h.2.2.2.2.2.1

/-- Submersivity of the page projection away from the binding. -/
theorem surjective_mfderiv_pageProj (h : IsOpenBookDecomposition J I i_B π)
    {y : Y} (hy : y ∉ Set.range i_B) :
    Surjective (mfderiv I (𝓡 1) π y) := h.2.2.2.2.2.2.1 y hy

/-- Existence of a smooth radial collar around the binding. -/
theorem exists_collar (h : IsOpenBookDecomposition J I i_B π) :
    ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
      IsOpenBookCollar J I i_B π r ψ := h.2.2.2.2.2.2.2

end IsOpenBookDecomposition

namespace IsGirouxCompatible

variable {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
  [IsManifold J ∞ B] [IsManifold I ∞ Y]
  {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}

/-- Underlying open book decomposition of a Giroux-compatible contact form. -/
theorem isOpenBookDecomposition (h : IsGirouxCompatible J I α i_B π) :
    IsOpenBookDecomposition J I i_B π := h.1

/-- Ambient contactness of a Giroux-compatible 1-form. -/
theorem isContactForm (h : IsGirouxCompatible J I α i_B π) : α.IsContactForm := h.2.1

/-- Contactness of the pulled-back 1-form `i_B^* α` on the binding `B`. -/
theorem isContactForm_mpullback_binding (h : IsGirouxCompatible J I α i_B π) :
    (SmoothForm.mpullback i_B h.isOpenBookDecomposition.contMDiff_binding α).IsContactForm := by
  obtain ⟨_, hc⟩ := h.2.2.1
  exact hc

/-- Angular positivity of the Reeb vector field away from the binding. -/
theorem circleAngularForm_mfderiv_reebVectorField_pos
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B) :
    0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)] :=
  h.2.2.2.1 y hy

/-- Existence of a binding collar with positive normal-disk `dα`. -/
theorem exists_collar_mextDeriv_pos (h : IsGirouxCompatible J I α i_B π) :
    ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I (B × ℂ) Y ∞),
      IsOpenBookCollar J I i_B π r ψ ∧
      ∀ b : B, 0 < mextDeriv α.1 (i_B b)
        ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)),
          mfderiv (J.prod 𝓘(ℝ, ℂ)) I ψ (b, 0) ((0 : TangentSpace J b), Complex.I)] :=
  h.2.2.2.2

end IsGirouxCompatible

end OpenBookDefs

/-! #### Page Symplecticity and Direct Sum Decomposition -/

section PageSymplecticity

private lemma eq_smul_of_tangentSpace_circle {z : Circle}
    {u : TangentSpace (𝓡 1) z} (hu : u ≠ 0) (w : TangentSpace (𝓡 1) z) :
    ∃ c : ℝ, w = c • u := by
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp h1 w
  exact ⟨c, hc.symm⟩

private lemma oneForm_map_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) :
    η ![0] = 0 := by
  have h := η.map_update_zero ![0] 0
  have hup : Function.update (![0] : Fin 1 → V) 0 0 = ![0] := by
    ext i; fin_cases i; rfl
  rwa [hup] at h

private lemma oneForm_map_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (c : ℝ) (v : V) :
    η ![c • v] = c * η ![v] := by
  have h := η.map_update_smul ![v] 0 c v
  have hup : Function.update (![v] : Fin 1 → V) 0 (c • v) = ![c • v] := by
    ext i; fin_cases i; rfl
  have hup' : Function.update (![v] : Fin 1 → V) 0 v = ![v] := by
    ext i; fin_cases i; rfl
  rw [hup, hup', smul_eq_mul] at h
  exact h

private lemma oneForm_map_sub {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (u v : V) :
    η ![u - v] = η ![u] - η ![v] := by
  have h := η.map_update_sub ![u] 0 u v
  have hup : Function.update (![u] : Fin 1 → V) 0 (u - v) = ![u - v] := by
    ext i; fin_cases i; rfl
  have hup₁ : Function.update (![u] : Fin 1 → V) 0 u = ![u] := by
    ext i; fin_cases i; rfl
  have hup₂ : Function.update (![u] : Fin 1 → V) 0 v = ![v] := by
    ext i; fin_cases i; rfl
  rw [hup, hup₁, hup₂] at h
  exact h

variable {E H Y F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
  [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- Whenever `0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]`, the Reeb
vector `α.reebVectorField y` does not lie in `pageTangentSpace I π y`. -/
theorem notMem_pageTangentSpace_reebVectorField
    {α : SmoothForm I Y ℝ 1} {π : Y → Circle} {y : Y}
    (hpos : 0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) :
    α.reebVectorField y ∉ pageTangentSpace I π y := by
  intro hmem
  rw [mem_pageTangentSpace_iff] at hmem
  have hzero : circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)] = 0 := by
    rw [hmem]
    exact oneForm_map_zero (circleAngularForm (π y))
  linarith

/-- **Direct-sum tangent decomposition along pages**: at any point `y` where `R_α(y)` pairs
positively with `π^* dθ`, `TangentSpace I y = pageTangentSpace I π y ⊕ ℝ ∙ α.reebVectorField y`. -/
theorem isCompl_pageTangentSpace_span_reebVectorField
    {α : SmoothForm I Y ℝ 1} {π : Y → Circle} {y : Y}
    (hpos : 0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) :
    IsCompl (pageTangentSpace I π y) (ℝ ∙ α.reebVectorField y) := by
  set R := α.reebVectorField y
  set uR := mfderiv I (𝓡 1) π y R
  have huR : uR ≠ 0 := by
    intro h0
    have hz : circleAngularForm (π y) ![uR] = 0 := by
      rw [h0]; exact oneForm_map_zero (circleAngularForm (π y))
    linarith
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    have hv_ker : v ∈ pageTangentSpace I π y := hv.1
    have hv_span : v ∈ ℝ ∙ R := hv.2
    rw [Submodule.mem_span_singleton] at hv_span
    rcases hv_span with ⟨c, rfl⟩
    rw [mem_pageTangentSpace_iff, map_smul, smul_eq_zero] at hv_ker
    rcases hv_ker with rfl | hc
    · simp
    · exact absurd hc huR
  · rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := eq_smul_of_tangentSpace_circle huR (mfderiv I (𝓡 1) π y v)
    have hmem : v - c • R ∈ pageTangentSpace I π y := by
      rw [mem_pageTangentSpace_iff, map_sub, map_smul, hc, sub_self]
    have hspan : c • R ∈ ℝ ∙ R := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    simpa [sub_add_cancel] using Submodule.add_mem_sup hmem hspan

/-- **Pointwise page symplecticity theorem**: on a finite-dimensional smooth manifold `Y`, for any
contact form `α` and circle-valued map `π : Y → Circle`, at every point `y` where
`0 < circleAngularForm (π y) ![dπ_y(R_α(y))]`, the exterior derivative
`(mextDerivₗ I 1 α).bilinFormAt y` restricts to a nondegenerate bilinear form on
`pageTangentSpace I π y`. -/
theorem nondegenerate_restrict_mextDeriv_pageTangentSpace [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {π : Y → Circle} {y : Y}
    (hpos : 0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) :
    (((mextDerivₗ I 1 α).bilinFormAt y).restrict (pageTangentSpace I π y)).Nondegenerate := by
  have hcompl := isCompl_pageTangentSpace_span_reebVectorField hpos
  have halt : (((mextDerivₗ I 1 α).bilinFormAt y).restrict (pageTangentSpace I π y)).IsAlt := by
    intro v
    change ((mextDerivₗ I 1 α).bilinFormAt y) v.1 v.1 = 0
    rw [SmoothForm.bilinFormAt_apply]
    exact SmoothBundleForm.eval₂_self (mextDerivₗ I 1 α) y v.1
  refine halt.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rintro ⟨v, hv⟩ hperp
  ext
  set R := α.reebVectorField y
  set a : ℝ := α.1 y ![v]
  set v₀ : TangentSpace I y := v - a • R
  have hv₀_ker : α.1 y ![v₀] = 0 := by
    change α.1 y ![v - a • R] = 0
    rw [oneForm_map_sub, oneForm_map_smul, hα.apply_reebVectorField y, mul_one, sub_self]
  have hv₀_orth : ∀ u : TangentSpace I y, α.1 y ![u] = 0 → mextDeriv α.1 y ![v₀, u] = 0 := by
    intro u _
    have htop : u ∈ pageTangentSpace I π y ⊔ (ℝ ∙ R) := by
      rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at htop
    rcases htop with ⟨w, hw, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    have hw0 : mextDeriv α.1 y ![v, w] = 0 := by
      have h := hperp ⟨w, hw⟩
      change (((mextDerivₗ I 1 α).bilinFormAt y) v) w = 0 at h
      rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
        mextDerivₗ_apply] at h
      exact h
    let B := (mextDerivₗ I 1 α).bilinFormAt y
    have hB : ∀ p q, mextDeriv α.1 y ![p, q] = B p q := fun p q ↦ by
      change mextDeriv α.1 y ![p, q] = ((mextDerivₗ I 1 α).bilinFormAt y) p q
      rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    have hexp : mextDeriv α.1 y ![v - a • R, w + c • R] =
        mextDeriv α.1 y ![v, w] + c * mextDeriv α.1 y ![v, R] -
          a * mextDeriv α.1 y ![R, w + c • R] := by
      simp only [hB, map_sub, LinearMap.sub_apply, map_add, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [show v₀ = v - a • R from rfl, hexp, hw0, hα.mextDeriv_reebVectorField_right y v,
      hα.mextDeriv_reebVectorField_left y (w + c • R)]
    ring
  have hv₀_eq : v₀ = 0 := (SmoothForm.isContactForm_iff.mp hα y).2 v₀ hv₀_ker hv₀_orth
  have hv_eq : v = a • R := sub_eq_zero.mp hv₀_eq
  have hbot : v ∈ pageTangentSpace I π y ⊓ (ℝ ∙ R) :=
    ⟨hv, hv_eq ▸ Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
  exact hbot

/-- The induced linear `SymplecticForm` on `pageTangentSpace I π y` at any point where `R_α(y)`
pairs positively with `π^* dθ`. -/
def pageSymplecticFormAtOfPos [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {π : Y → Circle} {y : Y}
    (hpos : 0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)]) :
    SymplecticForm (pageTangentSpace I π y) where
  toBilinForm := ((mextDerivₗ I 1 α).bilinFormAt y).restrict (pageTangentSpace I π y)
  isAlt v := by
    change ((mextDerivₗ I 1 α).bilinFormAt y) v.1 v.1 = 0
    rw [SmoothForm.bilinFormAt_apply]
    exact SmoothBundleForm.eval₂_self (mextDerivₗ I 1 α) y v.1
  nondegenerate := nondegenerate_restrict_mextDeriv_pageTangentSpace hα hpos

/-- Evaluation of `Contact.pageSymplecticFormAtOfPos`. -/
@[simp, grind =]
theorem pageSymplecticFormAtOfPos_apply [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {π : Y → Circle} {y : Y}
    (hpos : 0 < circleAngularForm (π y) ![mfderiv I (𝓡 1) π y (α.reebVectorField y)])
    (v w : pageTangentSpace I π y) :
    pageSymplecticFormAtOfPos hα hpos v w = mextDeriv α.1 y ![v.1, w.1] := by
  simp [pageSymplecticFormAtOfPos, LinearMap.BilinForm.restrict_apply,
    SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

namespace IsGirouxCompatible

/-- Off the binding, the Reeb vector field of a Giroux-compatible contact form is transverse to
the page tangent space `ker dπ_y`. -/
theorem reebVectorField_notMem_pageTangentSpace
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B) :
    α.reebVectorField y ∉ pageTangentSpace I π y :=
  notMem_pageTangentSpace_reebVectorField (h.circleAngularForm_mfderiv_reebVectorField_pos hy)

/-- Off the binding, `TangentSpace I y` decomposes as `pageTangentSpace I π y ⊕ ℝ ∙ R_α(y)`. -/
theorem isCompl_pageTangentSpace_span_reebVectorField
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B) :
    IsCompl (pageTangentSpace I π y) (ℝ ∙ α.reebVectorField y) :=
  Contact.isCompl_pageTangentSpace_span_reebVectorField
    (h.circleAngularForm_mfderiv_reebVectorField_pos hy)

/-- **Giroux page symplecticity**: off the binding, `dα_y` restricts to a nondegenerate bilinear
form on `pageTangentSpace I π y`. -/
theorem nondegenerate_restrict_pageTangentSpace [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B) :
    (((mextDerivₗ I 1 α).bilinFormAt y).restrict (pageTangentSpace I π y)).Nondegenerate :=
  nondegenerate_restrict_mextDeriv_pageTangentSpace h.isContactForm
    (h.circleAngularForm_mfderiv_reebVectorField_pos hy)

/-- The canonical linear `SymplecticForm` induced by `dα_y` on `pageTangentSpace I π y` for
`y ∉ Set.range i_B`. -/
def pageSymplecticFormAt [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B) :
    SymplecticForm (pageTangentSpace I π y) :=
  pageSymplecticFormAtOfPos h.isContactForm (h.circleAngularForm_mfderiv_reebVectorField_pos hy)

/-- Evaluation of `IsGirouxCompatible.pageSymplecticFormAt`. -/
@[simp, grind =]
theorem pageSymplecticFormAt_apply [FiniteDimensional ℝ E]
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (h : IsGirouxCompatible J I α i_B π) {y : Y} (hy : y ∉ Set.range i_B)
    (v w : pageTangentSpace I π y) :
    h.pageSymplecticFormAt hy v w = mextDeriv α.1 y ![v.1, w.1] :=
  pageSymplecticFormAtOfPos_apply h.isContactForm
    (h.circleAngularForm_mfderiv_reebVectorField_pos hy) v w

end IsGirouxCompatible

end PageSymplecticity

/-! #### Diffeomorphism, Strict Contactomorphism, and Positive-Scaling Transport -/

section TransportAndBridge

private def collarTransDiffeomorph
    {E₁ H₁ Y₁ E₂ H₂ Y₂ F H' B : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace B] [ChartedSpace H' B]
    [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁]
    [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂]
    (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I₁ (B × ℂ) Y₁ ∞) (Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂) :
    PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I₂ (B × ℂ) Y₂ ∞ where
  toFun := Φ ∘ ψ
  invFun := ψ.toPartialEquiv.symm ∘ Φ.symm
  source := ψ.source
  target := Φ.symm ⁻¹' ψ.target
  map_source' x hq := by
    change Φ.symm (Φ (ψ x)) ∈ ψ.target
    rw [Φ.symm_apply_apply]
    exact ψ.toPartialEquiv.map_source hq
  map_target' _ hy := ψ.toPartialEquiv.map_target hy
  left_inv' x hq := by
    change ψ.toPartialEquiv.symm (Φ.symm (Φ (ψ x))) = x
    rw [Φ.symm_apply_apply]
    exact ψ.toPartialEquiv.left_inv hq
  right_inv' _ hy := by
    dsimp
    rw [ψ.toPartialEquiv.right_inv hy, Φ.apply_symm_apply]
  open_source := ψ.open_source
  open_target := ψ.open_target.preimage Φ.symm.continuous
  contMDiffOn_toFun := Φ.contMDiff.comp_contMDiffOn ψ.contMDiffOn
  contMDiffOn_invFun := ψ.contMDiffOn_invFun.comp Φ.symm.contMDiff.contMDiffOn fun _ hy ↦ hy

section DiffeomorphTransport

variable {E₁ H₁ Y₁ E₂ H₂ Y₂ F H' B : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂] [IsManifold I₂ ∞ Y₂]

/-- Pushing an open book decomposition forward along a smooth diffeomorphism
`Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂`. -/
theorem IsOpenBookDecomposition.diffeomorph
    {i_B : B → Y₁} {π : Y₁ → Circle}
    (hob : IsOpenBookDecomposition J I₁ i_B π) (Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂) :
    IsOpenBookDecomposition J I₂ (Φ ∘ i_B) (π ∘ Φ.symm) := by
  have hrange : Set.range (Φ ∘ i_B) = Φ '' Set.range i_B := Set.range_comp Φ i_B
  have hcompl : (Set.range (Φ ∘ i_B))ᶜ = Φ.symm ⁻¹' (Set.range i_B)ᶜ := by
    ext y₂
    simp only [mem_compl_iff, mem_range, comp_apply, mem_preimage]
    constructor
    · rintro h ⟨b, hb⟩
      exact h ⟨b, by rw [hb, Φ.apply_symm_apply]⟩
    · rintro h ⟨b, hb⟩
      exact h ⟨b, by rw [← hb, Φ.symm_apply_apply]⟩
  have hdim_eq : Module.finrank ℝ E₁ = Module.finrank ℝ E₂ := by
    obtain ⟨b₀⟩ := hob.nonempty
    exact LinearEquiv.finrank_eq
      (Φ.mfderivToContinuousLinearEquiv (by simp) (i_B b₀)).toLinearEquiv
  refine ⟨⟨Φ.isImmersion_comp (by simp) hob.isSmoothEmbedding.isImmersion,
      Φ.toHomeomorph.isEmbedding.comp hob.isSmoothEmbedding.isEmbedding⟩,
    hob.nonempty, hob.compactSpace,
    hrange ▸ Φ.toHomeomorph.isClosedMap _ hob.isClosed_range,
    hob.finrank_add_two.trans hdim_eq, ?_, ?_, ?_⟩
  · rw [hcompl]
    exact hob.contMDiffOn_pageProj.comp Φ.symm.contMDiff.contMDiffOn (fun _ hy ↦ hy)
  · intro y₂ hy₂
    have hy₁ : Φ.symm y₂ ∉ Set.range i_B := by
      have hy₂' : y₂ ∈ (Set.range (Φ ∘ i_B))ᶜ := hy₂
      rwa [hcompl] at hy₂'
    have hmd_π : MDifferentiableAt I₁ (𝓡 1) π (Φ.symm y₂) :=
      (hob.contMDiffOn_pageProj.contMDiffAt
        (hob.isClosed_range.isOpen_compl.mem_nhds hy₁)).mdifferentiableAt (by simp)
    rw [mfderiv_comp y₂ hmd_π (Φ.symm.contMDiff.mdifferentiableAt (by simp))]
    refine (hob.surjective_mfderiv_pageProj hy₁).comp fun v ↦
      ⟨mfderiv I₁ I₂ Φ (Φ.symm y₂) v, ?_⟩
    exact Φ.symm.mfderiv_apply_mfderiv_symm_apply (by simp) y₂ v
  · obtain ⟨r, ψ, hr, hsrc, hzero, hrad⟩ := hob.exists_collar
    refine ⟨r, collarTransDiffeomorph ψ Φ, hr, hsrc, fun b ↦ ?_, fun b w hw hw0 ↦ ?_⟩
    · change Φ (ψ (b, 0)) = Φ (i_B b)
      rw [hzero b]
    · change (π (Φ.symm (Φ (ψ (b, w)))) : ℂ) = w / ‖w‖
      rw [Φ.symm_apply_apply]
      exact hrad b w hw hw0

/-- Two-way diffeomorphism invariance of `Contact.IsOpenBookDecomposition`. -/
theorem isOpenBookDecomposition_diffeomorph_iff
    [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [IsManifold I₁ ∞ Y₁]
    {i_B : B → Y₁} {π : Y₁ → Circle} (Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂) :
    IsOpenBookDecomposition J I₂ (Φ ∘ i_B) (π ∘ Φ.symm) ↔
      IsOpenBookDecomposition J I₁ i_B π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diffeomorph Φ⟩
  have h' := h.diffeomorph Φ.symm
  have hi : (⇑Φ.symm ∘ (⇑Φ ∘ i_B)) = i_B := funext fun b ↦ Φ.symm_apply_apply (i_B b)
  have hπ : ((π ∘ ⇑Φ.symm) ∘ ⇑Φ.symm.symm) = π := funext fun y ↦ by simp
  rwa [hi, hπ] at h'

/-- Transport of `Contact.IsGirouxCompatible` along a strict contactomorphism
`Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂` (`Φ^* α₂ = α₁`). -/
theorem IsGirouxCompatible.strictContactomorphism [IsManifold I₁ ∞ Y₁]
    {α₁ : SmoothForm I₁ Y₁ ℝ 1} {α₂ : SmoothForm I₂ Y₂ ℝ 1}
    {i_B : B → Y₁} {π : Y₁ → Circle}
    (hg : IsGirouxCompatible J I₁ α₁ i_B π)
    {Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂} (hΦ : Φ.IsStrictContactomorphism α₁ α₂) :
    IsGirouxCompatible J I₂ α₂ (Φ ∘ i_B) (π ∘ Φ.symm) := by
  have hob₂ := hg.isOpenBookDecomposition.diffeomorph Φ
  have hα₂ : α₂.IsContactForm := hΦ.isContactomorphism.isContactForm_iff.mp hg.isContactForm
  have hpull_eq : SmoothForm.mpullback Φ Φ.contMDiff α₂ = α₁ :=
    Diffeomorph.isStrictContactomorphism_def.mp hΦ
  refine ⟨hob₂, hα₂, ?_, ?_, ?_⟩
  · refine ⟨hob₂.contMDiff_binding, ?_⟩
    have hi₁ := hg.isOpenBookDecomposition.contMDiff_binding
    have hcomp : SmoothForm.mpullback (Φ ∘ i_B) hob₂.contMDiff_binding α₂ =
        SmoothForm.mpullback i_B hi₁ α₁ := by
      ext b v
      rw [← hpull_eq]
      simp [mfderiv_comp b (Φ.contMDiff.mdifferentiableAt (by simp))
        (hi₁.mdifferentiableAt (by simp))]
    rw [hcomp]
    exact hg.isContactForm_mpullback_binding
  · intro y₂ hy₂
    have hy₁ : Φ.symm y₂ ∉ Set.range i_B := by
      rintro ⟨b, hb⟩
      exact hy₂ ⟨b, by dsimp; rw [hb, Φ.apply_symm_apply]⟩
    have hmd_π : MDifferentiableAt I₁ (𝓡 1) π (Φ.symm y₂) :=
      (hg.isOpenBookDecomposition.contMDiffOn_pageProj.contMDiffAt
        (hg.isOpenBookDecomposition.isClosed_range.isOpen_compl.mem_nhds hy₁)).mdifferentiableAt
        (by simp)
    have hreeb : mfderiv I₂ I₁ Φ.symm y₂ (α₂.reebVectorField y₂) =
        α₁.reebVectorField (Φ.symm y₂) :=
      hΦ.symm.mfderiv_reebVectorField hg.isContactForm y₂
    rw [mfderiv_comp y₂ hmd_π (Φ.symm.contMDiff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hreeb]
    exact hg.circleAngularForm_mfderiv_reebVectorField_pos hy₁
  · obtain ⟨r, ψ, ⟨hr, hsrc, hzero, hrad⟩, hpos_d⟩ := hg.exists_collar_mextDeriv_pos
    let ψ' := collarTransDiffeomorph ψ Φ
    have hψ' : IsOpenBookCollar J I₂ (Φ ∘ i_B) (π ∘ Φ.symm) r ψ' := by
      refine ⟨hr, hsrc, fun b ↦ ?_, fun b w hw hw0 ↦ ?_⟩
      · change Φ (ψ (b, 0)) = Φ (i_B b); rw [hzero b]
      · change (π (Φ.symm (Φ (ψ (b, w)))) : ℂ) = w / ‖w‖
        rw [Φ.symm_apply_apply]; exact hrad b w hw hw0
    refine ⟨r, ψ', hψ', fun b ↦ ?_⟩
    have hb0 : (b, (0 : ℂ)) ∈ ψ.source := hsrc ⟨mem_univ b, mem_ball_self hr⟩
    have hmd_ψ : MDifferentiableAt (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) :=
      ψ.mdifferentiableAt (by simp) hb0
    have hmd_Φ : MDifferentiableAt I₁ I₂ Φ (ψ (b, 0)) := Φ.contMDiff.mdifferentiableAt (by simp)
    have hmf (u : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, 0)) :
        mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u =
          mfderiv I₁ I₂ Φ (ψ (b, 0)) (mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u) :=
      mfderiv_comp_apply (b, (0 : ℂ)) hmd_Φ hmd_ψ u
    have hdα : TauCeti.mpullback I₁ I₂ Φ (mextDeriv α₂.1) = mextDeriv α₁.1 := by
      have hsm : IsSmoothBundleForm I₂ ℝ (Bundle.Trivial Y₂ ℝ) 1 α₂.1 :=
        (isSmoothBundleForm_def 1 _).mpr (α₂.contMDiff.of_le (by simp))
      rw [mpullback_mextDeriv (Φ.contMDiff.of_le (by simp)) hsm, ← SmoothForm.coe_mpullback,
        hpull_eq]
      exact Φ.contMDiff
    have hψb0 : ψ (b, (0 : ℂ)) = i_B b := hzero b
    have hpos_b := hpos_d b
    let u₁ : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), (1 : ℂ))
    let u₂ : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), Complex.I)
    have hgoal : ∀ y₁ (hy₁ : ψ (b, (0 : ℂ)) = y₁),
        y₁ = i_B b →
        0 < mextDeriv α₂.1 (Φ y₁)
          ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₁,
            mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₂] := by
      rintro _ rfl hbi
      have h1 : mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₁ =
          mfderiv I₁ I₂ Φ (ψ (b, 0)) (mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁) := hmf u₁
      have h2 : mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₂ =
          mfderiv I₁ I₂ Φ (ψ (b, 0)) (mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂) := hmf u₂
      have hev₁ :
          (![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₁,
             mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₂] : Fin 2 → TangentSpace I₂ (Φ (ψ (b, 0)))) =
          (fun i : Fin 2 ↦ mfderiv I₁ I₂ Φ (ψ (b, 0))
            (![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁,
              mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂] i)) := by
        ext i; fin_cases i <;> [exact h1; exact h2]
      have hcomp_val : mextDeriv α₂.1 (Φ (ψ (b, 0)))
          (fun i : Fin 2 ↦ mfderiv I₁ I₂ Φ (ψ (b, 0))
            (![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁,
              mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂] i)) =
          TauCeti.mpullback I₁ I₂ Φ (mextDeriv α₂.1) (ψ (b, 0))
            ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₁,
              mfderiv (J.prod 𝓘(ℝ, ℂ)) I₁ ψ (b, 0) u₂] :=
        (TauCeti.mpullback_apply Φ (mextDeriv α₂.1) (ψ (b, 0)) _).symm
      change 0 < mextDeriv α₂.1 (Φ (ψ (b, 0)))
        ![mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₁,
          mfderiv (J.prod 𝓘(ℝ, ℂ)) I₂ ψ' (b, 0) u₂]
      rw [hev₁, hcomp_val, hdα]
      dsimp only [u₁, u₂]
      rw [hbi]
      exact hpos_b
    exact hgoal (i_B b) hψb0 rfl

/-- Two-way strict-contactomorphism invariance of `Contact.IsGirouxCompatible`. -/
theorem isGirouxCompatible_strictContactomorphism_iff
    [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [IsManifold I₁ ∞ Y₁]
    {α₁ : SmoothForm I₁ Y₁ ℝ 1} {α₂ : SmoothForm I₂ Y₂ ℝ 1}
    {i_B : B → Y₁} {π : Y₁ → Circle}
    {Φ : Y₁ ≃ₘ⟮I₁, I₂⟯ Y₂} (hΦ : Φ.IsStrictContactomorphism α₁ α₂) :
    IsGirouxCompatible J I₂ α₂ (Φ ∘ i_B) (π ∘ Φ.symm) ↔
      IsGirouxCompatible J I₁ α₁ i_B π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.strictContactomorphism hΦ⟩
  have h' := h.strictContactomorphism hΦ.symm
  have hi : (⇑Φ.symm ∘ (⇑Φ ∘ i_B)) = i_B := funext fun b ↦ Φ.symm_apply_apply (i_B b)
  have hπ : ((π ∘ ⇑Φ.symm) ∘ ⇑Φ.symm.symm) = π := funext fun y ↦ by simp
  rwa [hi, hπ] at h'

end DiffeomorphTransport

/-- Positive constant rescaling preserves `Contact.IsGirouxCompatible`. -/
theorem IsGirouxCompatible.smul
    {E H Y F H' B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {π : Y → Circle}
    (hg : IsGirouxCompatible J I α i_B π) {c : ℝ} (hc : 0 < c) :
    IsGirouxCompatible J I (c • α) i_B π := by
  refine ⟨hg.isOpenBookDecomposition,
    (SmoothForm.isContactForm_smul_iff hc.ne').mpr hg.isContactForm,
    ⟨hg.isOpenBookDecomposition.contMDiff_binding, ?_⟩, ?_, ?_⟩
  · have hmp : SmoothForm.mpullback i_B hg.isOpenBookDecomposition.contMDiff_binding (c • α) =
        c • SmoothForm.mpullback i_B hg.isOpenBookDecomposition.contMDiff_binding α := by
      ext b v; simp
    rw [hmp, SmoothForm.isContactForm_smul_iff hc.ne']
    exact hg.isContactForm_mpullback_binding
  · intro y hy
    rw [hg.isContactForm.reebVectorField_smul hc.ne' y, map_smul,
      oneForm_map_smul (circleAngularForm (π y)) c⁻¹
        (mfderiv I (𝓡 1) π y (α.reebVectorField y))]
    exact mul_pos (inv_pos.mpr hc) (hg.circleAngularForm_mfderiv_reebVectorField_pos hy)
  · obtain ⟨r, ψ, hψ, hpos_d⟩ := hg.exists_collar_mextDeriv_pos
    refine ⟨r, ψ, hψ, fun b ↦ ?_⟩
    have hce : (c • α).1 = c • α.1 := rfl
    rw [hce, mextDeriv_smul]
    exact mul_pos hc (hpos_d b)

/-! #### Bridge to `PaperLib.ContactOpenBook.AbstractContactOpenBook` -/

/-- **Bridge from `PaperLib.ContactOpenBook.AbstractContactOpenBook` to restricted-contact page
boundaries**: on a boundaryless finite-dimensional manifold `M`, any abstract contact open book
`A : PaperLib.ContactOpenBook.AbstractContactOpenBook I M σ α W` has symplectic page form `σ = dα`
preserved by the exact monodromy `A.φ` (`A.φ^* σ = σ`), fixes an open collar of `frontier W`
pointwise, and equips `frontier W` with a regular-level hypersurface structure of restricted
contact type for `(σ, α)`. -/
theorem abstractContactOpenBook_restrictedContactBoundary
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    (A : PaperLib.ContactOpenBook.AbstractContactOpenBook I M σ α W) :
    σ.IsSymplectic ∧
      SmoothForm.mpullback A.φ A.φ.contMDiff σ = σ ∧
      PaperLib.Symplectic.IsExactSymplectomorphismWith A.φ α α (-A.action) ∧
      (∀ x ∈ frontier W, A.φ x = x) ∧
      ∃ (f : M → ℝ) (c : ℝ) (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
        (hreg : IsRegularValue I 𝓘(ℝ) f c),
        W = {x | f x ≤ c} ∧ frontier W = {x | f x = c} ∧
          let _ := regularLevelChartedSpace (n := Module.finrank ℝ E - 1) hf hreg
            (by rw [Module.finrank_self])
          IsRestrictedContactType 𝓘(ℝ, Fin (Module.finrank ℝ E - 1) → ℝ) σ.1 α.1
            (Subtype.val : {x : M // f x = c} → M) :=
  ⟨A.domain.isSymplectic, A.mpullback_symplecticForm, A.isExactSymplectomorphismWith,
    fun x hx ↦ A.eq_on_collar x (A.frontier_subset_collar hx),
    A.domain.exists_isRestrictedContactType⟩

end TransportAndBridge

end Contact
