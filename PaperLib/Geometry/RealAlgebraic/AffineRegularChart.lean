/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
public import PaperLib.AlgebraicGeometry.Cohomology.ClosedProjIso
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
public import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
public import PaperLib.Geometry.RealAlgebraic.ProjectiveMatrixModel
public import PaperLib.Geometry.RealAlgebraic.RealRegularNullstellensatz

import all PaperLib.AlgebraicGeometry.Analytification.Projective
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import all PaperLib.AlgebraicGeometry.Cohomology.ClosedProjIso
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Affine Projector Charts and Regularity for Real Projective Schemes

This module bridges projective schemes over `Spec ℝ` (in particular integral closed subschemes
of `projectiveSpace ℝ M`) with their real algebraic models inside `MvPolynomial.projMatrixModel M`
under standard Lean axioms:

1. **Projective embedding bridge** (`exists_closedImmersion_projectiveSpace_of_isProjective`,
   `projQuotientClosedImmersion_eq_projQuotientGradingι`): every projective `R`-scheme admits a
   closed immersion into `projectiveSpace R M` over `Spec R`, and the two canonical closed
   immersions `Proj P.quotientGrading ⟶ projectiveSpace R N` coincide.
2. **Real projective image, open image, homeomorphism, and compactness** (`realProjectivePoint`,
   `realProjectiveImage`, `realProjectiveOpenImage`, `realProjectiveHomeomorph`,
   `isCompact_realProjectiveImage`, `realProjectiveImage_of_iso`, `realProjectiveOpenImage_of_iso`):
   embeds the real analytification of any closed subscheme of `projectiveSpace ℝ M`
   homeomorphically as a compact subset of `MvPolynomial.projMatrixModel M`.
3. **Standard chart correspondence, algebraicity, nonsingularity, and irreducibility**
   (`chart_analytification_eval`, `exists_chart_point_of_mem_zeroLocus`,
   `realProjectiveOpenImage_projQuotientGradingι_basicOpen`,
   `realProjectiveImage_projQuotientGradingι`, `isRegularMap_projMatrixChartForward_subset`,
   `isRegularMap_projMatrixChartBackward_subset`,
   `areBiregularlyIsomorphic_zeroLocus_dehomogenize_realProjectiveOpenImage_basicOpen`,
   `chart_qSpec_toScheme_eq_quotientSpecPoint`,
   `toScheme_mem_regularLocus_iff_isRegularLocalRing_projQuotientGrading`,
   `isAlgebraicSet_realProjectiveImage`, `isZariskiOpenIn_projModelChart`,
   `isNonsingular_realProjectiveImage`, `isNonsingular_realProjectiveImage_of_smooth`,
   `isZariskiIrreducible_realProjectiveImage`,
   `isZariskiIrreducible_realProjectiveImage_of_smooth`): identifies standard affine charts of
   `Proj P.quotientGrading` biregularly with affine dehomogenized zero loci, matches scheme
   regularity with quotient-localization stalk regularity, and deduces algebraicity,
   nonsingularity, and Zariski irreducibility via the prime regular-stalk real Nullstellensatz.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology HomogeneousLocalization Set

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" R:arg N:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))

universe u

namespace AlgebraicGeometry

/-! ### 1. Projective embedding bridge -/

section ProjectiveEmbeddingBridge

private noncomputable def mvPolyToQuotientBotGradedHom (R : Type u) [CommRing R] (M : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R →+*ᵍ (botHomIdeal R M).quotientGrading where
  toRingHom := Ideal.Quotient.mk (botHomIdeal R M).toIdeal
  map_mem {_ _} hx := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal R M).toIdeal hx

private noncomputable def quotientBotToMvPolyGradedHom (R : Type u) [CommRing R] (M : ℕ) :
    (botHomIdeal R M).quotientGrading →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R where
  toRingHom := (RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) R)).toRingHom
  map_mem {_ _} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    simpa [RingEquiv.quotientBot_mk] using hp

private theorem quotientBot_mvPoly_rightInverse (R : Type u) [CommRing R] (M : ℕ) :
    Function.RightInverse (mvPolyToQuotientBotGradedHom R M)
      (quotientBotToMvPolyGradedHom R M) := fun p ↦ by
  change RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) R) (Ideal.Quotient.mk ⊥ p) = p
  exact RingEquiv.quotientBot_mk p

private theorem quotientBot_mvPoly_leftInverse (R : Type u) [CommRing R] (M : ℕ) :
    Function.LeftInverse (mvPolyToQuotientBotGradedHom R M)
      (quotientBotToMvPolyGradedHom R M) := fun x ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk ⊥
    (RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) R) (Ideal.Quotient.mk ⊥ p)) =
    Ideal.Quotient.mk ⊥ p
  rw [RingEquiv.quotientBot_mk]

/-- Every projective scheme `X` over `Spec R` admits a closed immersion into `projectiveSpace R M`
over `Spec R` for some `M : ℕ`. -/
theorem exists_closedImmersion_projectiveSpace_of_isProjective
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProjective (X ↘ Spec (.of R))] :
    ∃ (M : ℕ) (i : X ⟶ projectiveSpace R M),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  obtain ⟨M, i₀, hi₀_cl, hi₀_over⟩ :=
    (isProjective_iff_exists_proj_mvPolynomial (X ↘ Spec (.of R))).mp inferInstance
  let e : Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) ≅ projectiveSpace R M :=
    Proj.mapIso (quotientBotToMvPolyGradedHom R M) (mvPolyToQuotientBotGradedHom R M)
      (quotientBot_mvPoly_rightInverse R M) (quotientBot_mvPoly_leftInverse R M)
  have he_over :
      e.hom ≫ (projectiveSpace R M ↘ Spec (.of R)) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) := by
    rw [over_projectiveSpace]
    change (Proj.mapIso (quotientBotToMvPolyGradedHom R M) (mvPolyToQuotientBotGradedHom R M)
      (quotientBot_mvPoly_rightInverse R M) (quotientBot_mvPoly_leftInverse R M)).hom ≫
      Proj.toSpecCoeff (botHomIdeal R M).quotientGrading = _
    rw [Proj.mapIso_hom]
    refine Proj.map_toSpecCoeff (botHomIdeal R M).quotientGrading
      (quotientBotToMvPolyGradedHom R M)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (quotientBot_mvPoly_rightInverse R M).surjective) fun r ↦ Subtype.ext ?_
    change RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) R)
      (Ideal.Quotient.mk ⊥ (MvPolynomial.C r)) = MvPolynomial.C r
    exact RingEquiv.quotientBot_mk (MvPolynomial.C r)
  refine ⟨M, i₀ ≫ e.hom, inferInstance, ⟨?_⟩⟩
  rw [Category.assoc, he_over, hi₀_over]

/-- The two canonical closed immersions `Proj P.quotientGrading ⟶ projectiveSpace R N` defined via
`Ideal.Quotient.factor` and `Ideal.quotientMap` coincide. -/
theorem projQuotientClosedImmersion_eq_projQuotientGradingι
    {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    projQuotientClosedImmersion P = projQuotientGradingι P := by
  change Proj.map (botToQuotientGradedHom P) _ = Proj.map (quotientBotToQuotientGradedHom P) _
  refine Proj.map_congr ?_ _ _
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

end ProjectiveEmbeddingBridge

/-! ### 2. Real projective image, open image, homeomorphism, and compactness -/

section RealProjectiveImage

private lemma analytificationMap_congr {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f g : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))]
    (h : f = g) (p : X.Analytification K) :
    f.analytificationMap p = g.analytificationMap p := by
  subst h
  rfl

/-- Ambient rank-one projector matrix in `(Fin (M + 1) × Fin (M + 1)) → ℝ` associated to a real
point of `projectiveSpace ℝ M`. -/
noncomputable def realProjectivePoint (M : ℕ) (p : (projectiveSpace ℝ M).Analytification ℝ) :
    (Fin (M + 1) × Fin (M + 1)) → ℝ :=
  (MvPolynomial.projMatrixHomeomorphProjectiveSpace M p).1

/-- Definitional formula for `AlgebraicGeometry.realProjectivePoint`. -/
theorem realProjectivePoint_def (M : ℕ) (p : (projectiveSpace ℝ M).Analytification ℝ) :
    realProjectivePoint M p = (MvPolynomial.projMatrixHomeomorphProjectiveSpace M p).1 := by rfl

/-- Every `realProjectivePoint M p` lies in `MvPolynomial.projMatrixModel M`. -/
theorem realProjectivePoint_mem (M : ℕ) (p : (projectiveSpace ℝ M).Analytification ℝ) :
    realProjectivePoint M p ∈ MvPolynomial.projMatrixModel M :=
  (MvPolynomial.projMatrixHomeomorphProjectiveSpace M p).2

/-- Action of `realProjectivePoint M` on the `k`-th standard affine chart. -/
@[simp, grind =]
theorem realProjectivePoint_chart (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    realProjectivePoint M (projectiveSpaceChartEmbedding ℝ M k w) =
      MvPolynomial.projMatrixChartForward M k w :=
  MvPolynomial.projMatrixHomeomorphProjectiveSpace_val_chart M k w

/-- `realProjectivePoint M` is injective. -/
theorem realProjectivePoint_injective (M : ℕ) : Function.Injective (realProjectivePoint M) :=
  fun _ _ h ↦ (MvPolynomial.projMatrixHomeomorphProjectiveSpace M).injective (Subtype.ext h)

/-- `realProjectivePoint M` is continuous. -/
theorem continuous_realProjectivePoint (M : ℕ) : Continuous (realProjectivePoint M) :=
  continuous_subtype_val.comp (MvPolynomial.projMatrixHomeomorphProjectiveSpace M).continuous

/-- Real projective image of a scheme morphism `i : Z ⟶ projectiveSpace ℝ M` over `Spec ℝ` inside
the ambient matrix space `(Fin (M + 1) × Fin (M + 1)) → ℝ`. -/
noncomputable def realProjectiveImage {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] :
    Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
  Set.range fun p : Z.Analytification ℝ ↦ realProjectivePoint M (i.analytificationMap p)

/-- Definitional formula for `AlgebraicGeometry.realProjectiveImage`. -/
theorem realProjectiveImage_def {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] :
    realProjectiveImage i =
      Set.range fun p : Z.Analytification ℝ ↦ realProjectivePoint M (i.analytificationMap p) := by
  rfl

/-- Membership characterization for `AlgebraicGeometry.realProjectiveImage`. -/
theorem mem_realProjectiveImage_iff {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    {i : Z ⟶ projectiveSpace ℝ M} [i.IsOver (Spec (.of ℝ))]
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} :
    A ∈ realProjectiveImage i ↔
      ∃ p : Z.Analytification ℝ, realProjectivePoint M (i.analytificationMap p) = A := by
  rfl

/-- `realProjectiveImage i` is contained in `MvPolynomial.projMatrixModel M`. -/
theorem realProjectiveImage_subset_projMatrixModel {M : ℕ} {Z : Scheme.{0}}
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] :
    realProjectiveImage i ⊆ MvPolynomial.projMatrixModel M := by
  rintro _ ⟨p, rfl⟩
  exact realProjectivePoint_mem M (i.analytificationMap p)

/-- Real projective image of a Zariski-open subscheme `V : Z.Opens` under
`i : Z ⟶ projectiveSpace ℝ M`. -/
noncomputable def realProjectiveOpenImage {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] (V : Z.Opens) :
    Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
  (fun p : Z.Analytification ℝ ↦ realProjectivePoint M (i.analytificationMap p)) ''
    {p | p.toScheme ∈ V}

/-- Definitional formula for `AlgebraicGeometry.realProjectiveOpenImage`. -/
theorem realProjectiveOpenImage_def {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] (V : Z.Opens) :
    realProjectiveOpenImage i V =
      (fun p : Z.Analytification ℝ ↦ realProjectivePoint M (i.analytificationMap p)) ''
        {p | p.toScheme ∈ V} := by
  rfl

/-- Membership characterization for `AlgebraicGeometry.realProjectiveOpenImage`. -/
theorem mem_realProjectiveOpenImage_iff {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    {i : Z ⟶ projectiveSpace ℝ M} [i.IsOver (Spec (.of ℝ))] {V : Z.Opens}
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} :
    A ∈ realProjectiveOpenImage i V ↔
      ∃ p : Z.Analytification ℝ, p.toScheme ∈ V ∧
        realProjectivePoint M (i.analytificationMap p) = A := by
  rfl

/-- The open image of `⊤ : Z.Opens` equals `realProjectiveImage i`. -/
@[simp]
theorem realProjectiveOpenImage_top {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] :
    realProjectiveOpenImage i ⊤ = realProjectiveImage i := by
  ext A
  simp [mem_realProjectiveOpenImage_iff, mem_realProjectiveImage_iff]

/-- Every `realProjectiveOpenImage i V` is contained in `realProjectiveImage i`. -/
theorem realProjectiveOpenImage_subset {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [i.IsOver (Spec (.of ℝ))] (V : Z.Opens) :
    realProjectiveOpenImage i V ⊆ realProjectiveImage i := by
  rintro _ ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

private lemma isClosedEmbedding_realProjectivePoint_comp {M : ℕ} {Z : Scheme.{0}}
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] :
    Topology.IsClosedEmbedding
      (fun p : Z.Analytification ℝ ↦ realProjectivePoint M (i.analytificationMap p)) := by
  have h1 : Topology.IsClosedEmbedding (i.analytificationMap (K := ℝ)) :=
    i.isClosedEmbedding_analytificationMap
  have h2 : Topology.IsClosedEmbedding (MvPolynomial.projMatrixHomeomorphProjectiveSpace M) :=
    (MvPolynomial.projMatrixHomeomorphProjectiveSpace M).isClosedEmbedding
  have h3 : Topology.IsClosedEmbedding
      (Subtype.val : MvPolynomial.projMatrixModel M → (Fin (M + 1) × Fin (M + 1)) → ℝ) :=
    (MvPolynomial.isAlgebraicSet_projMatrixModel M).isClosed.isClosedEmbedding_subtypeVal
  exact h3.comp (h2.comp h1)

/-- Canonical homeomorphism from `Z.Analytification ℝ` onto `realProjectiveImage i` for a closed
immersion `i : Z ⟶ projectiveSpace ℝ M` over `Spec ℝ`. -/
noncomputable def realProjectiveHomeomorph {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [i.IsOver (Spec (.of ℝ))] :
    Z.Analytification ℝ ≃ₜ realProjectiveImage i :=
  (isClosedEmbedding_realProjectivePoint_comp i).isEmbedding.toHomeomorph

/-- Evaluation of `realProjectiveHomeomorph i`. -/
@[simp, grind =]
theorem realProjectiveHomeomorph_apply {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [i.IsOver (Spec (.of ℝ))]
    (p : Z.Analytification ℝ) :
    realProjectiveHomeomorph i p =
      ⟨realProjectivePoint M (i.analytificationMap p), mem_realProjectiveImage_iff.mpr ⟨p, rfl⟩⟩ :=
  Subtype.ext (by rfl)

/-- Underlying matrix value of `realProjectiveHomeomorph i p`. -/
theorem realProjectiveHomeomorph_val_apply {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [i.IsOver (Spec (.of ℝ))]
    (p : Z.Analytification ℝ) :
    (realProjectiveHomeomorph i p : (Fin (M + 1) × Fin (M + 1)) → ℝ) =
      realProjectivePoint M (i.analytificationMap p) := by
  rfl

/-- For any closed immersion `i : Z ⟶ projectiveSpace ℝ M` over `Spec ℝ`, `realProjectiveImage i`
is compact. -/
theorem isCompact_realProjectiveImage {M : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [i.IsOver (Spec (.of ℝ))] :
    IsCompact (realProjectiveImage i) :=
  IsCompact.of_isClosed_subset (MvPolynomial.isCompact_projMatrixModel M)
    (isClosedEmbedding_realProjectivePoint_comp i).isClosed_range
    (realProjectiveImage_subset_projMatrixModel i)

/-- An isomorphism `e : Z ≅ W` over `Spec ℝ` commuting with morphisms into `projectiveSpace ℝ M`
induces the same real projective image. -/
theorem realProjectiveImage_of_iso {M : ℕ} {Z W : Scheme.{0}}
    [Scheme.Over Z (Spec (.of ℝ))] [Scheme.Over W (Spec (.of ℝ))]
    {i : Z ⟶ projectiveSpace ℝ M} [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    {j : W ⟶ projectiveSpace ℝ M} [Scheme.Hom.IsOver j (Spec (.of ℝ))]
    (e : Z ≅ W) [Scheme.Hom.IsOver e.hom (Spec (.of ℝ))] (he : e.hom ≫ j = i) :
    realProjectiveImage i = realProjectiveImage j := by
  have : Scheme.Hom.IsOver e.inv (Spec (.of ℝ)) :=
    ⟨by rw [Iso.inv_comp_eq, ← comp_over e.hom (Spec (.of ℝ))]⟩
  ext A; constructor
  · rintro ⟨p, rfl⟩
    exact ⟨e.hom.analytificationMap p, by
      dsimp only; rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr he]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨e.inv.analytificationMap q, by
      dsimp only
      rw [analytificationMap_congr he.symm, Scheme.Hom.analytificationMap_comp,
        Scheme.Iso.hom_analytificationMap_inv_analytificationMap]⟩

/-- An isomorphism `e : Z ≅ W` over `Spec ℝ` commuting with morphisms into `projectiveSpace ℝ M`
identifies the open image of `V : Z.Opens` with the open image of `e.inv ⁻¹ᵁ V`. -/
theorem realProjectiveOpenImage_of_iso {M : ℕ} {Z W : Scheme.{0}}
    [Scheme.Over Z (Spec (.of ℝ))] [Scheme.Over W (Spec (.of ℝ))]
    {i : Z ⟶ projectiveSpace ℝ M} [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    {j : W ⟶ projectiveSpace ℝ M} [Scheme.Hom.IsOver j (Spec (.of ℝ))]
    (e : Z ≅ W) [Scheme.Hom.IsOver e.hom (Spec (.of ℝ))] (he : e.hom ≫ j = i) (V : Z.Opens) :
    realProjectiveOpenImage i V = realProjectiveOpenImage j (e.inv ⁻¹ᵁ V) := by
  have : Scheme.Hom.IsOver e.inv (Spec (.of ℝ)) :=
    ⟨by rw [Iso.inv_comp_eq, ← comp_over e.hom (Spec (.of ℝ))]⟩
  ext A; constructor
  · rintro ⟨p, hpV, rfl⟩
    refine ⟨e.hom.analytificationMap p, ?_, ?_⟩
    · change e.inv (e.hom.analytificationMap p).toScheme ∈ V
      rw [Scheme.Analytification.toScheme_analytificationMap, ← Scheme.Hom.comp_apply,
        e.hom_inv_id]
      exact hpV
    · dsimp only; rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr he]
  · rintro ⟨q, hqV, rfl⟩
    refine ⟨e.inv.analytificationMap q, ?_, ?_⟩
    · change (e.inv.analytificationMap q).toScheme ∈ V
      rwa [Scheme.Analytification.toScheme_analytificationMap]
    · dsimp only
      rw [analytificationMap_congr he.symm, Scheme.Hom.analytificationMap_comp,
        Scheme.Iso.hom_analytificationMap_inv_analytificationMap]

end RealProjectiveImage

/-! ### 3. Standard charts, algebraicity, nonsingularity, and irreducibility -/

section ProjQuotientCharts

private lemma isOver_projQuotientGradingChartIsoSpec_inv {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (k : Fin (n + 1)) :
    (projQuotientGradingChartIsoSpec R I k).inv.IsOver (Spec (.of R)) :=
  ⟨by rw [Iso.inv_comp_eq, ← comp_over (projQuotientGradingChartIsoSpec R I k).hom (Spec (.of R))]⟩

private lemma isOver_specMap_algHom {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).IsOver (Spec (.of K)) :=
  ⟨by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))⟩

private lemma isOver_specMap_quotientMk {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (J : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).IsOver (Spec (.of K)) :=
  isOver_specMap_algHom (Ideal.Quotient.mkₐ K J)

/-- Functoriality of `Spec.analytificationEquivAlgHom` with respect to `Spec.map` of an algebra
homomorphism. -/
theorem analytificationEquivAlgHom_specMap {K A B : Type u} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    [Scheme.Hom.IsOver (Spec.map (CommRingCat.ofHom φ.toRingHom)) (Spec (.of K))]
    (r : (Spec (.of B)).Analytification K) :
    Spec.analytificationEquivAlgHom
        ((Spec.map (CommRingCat.ofHom φ.toRingHom)).analytificationMap r) =
      (Spec.analytificationEquivAlgHom r).comp φ := by
  ext a
  rw [Spec.analytificationEquivAlgHom_apply, Scheme.Hom.evalTop_analytificationMap,
    AlgHom.comp_apply, Spec.analytificationEquivAlgHom_apply]
  congr 1
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)
  exact congrArg (fun f : CommRingCat.of A ⟶ Γ(Spec (.of B), ⊤) ↦ f a) hnat.symm

/-- The underlying prime ideal of an affine `K`-point is the kernel of its algebra homomorphism
`A →ₐ[K] K`. -/
theorem toScheme_specAnalytification_asIdeal {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] (r : (Spec (.of A)).Analytification K) :
    r.toScheme.asIdeal = RingHom.ker (Spec.analytificationEquivAlgHom r).toRingHom := by
  have hhom :
      r.hom = Spec.map (CommRingCat.ofHom (Spec.analytificationEquivAlgHom r).toRingHom) := by
    have h1 := Spec.analytificationEquivAlgHom_symm_hom (Spec.analytificationEquivAlgHom r)
    rwa [Equiv.symm_apply_apply] at h1
  rw [Scheme.Analytification.toScheme_def, hhom]
  ext a
  change (Spec.analytificationEquivAlgHom r).toRingHom a ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  simp

private lemma isOver_resLE_projQuotientGradingι {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) :
    ((projQuotientGradingι P).resLE (projectiveSpaceBasicOpen ℝ M k)
      (Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)))
      (projQuotientGradingι_preimage_projectiveSpaceBasicOpen P k).ge).IsOver (Spec (.of ℝ)) := by
  refine ⟨?_⟩
  change _ ≫ (projectiveSpaceBasicOpen ℝ M k).ι ≫ (projectiveSpace ℝ M ↘ Spec (.of ℝ)) =
    (Proj.basicOpen P.quotientGrading _).ι ≫ (Proj P.quotientGrading ↘ Spec (.of ℝ))
  rw [Scheme.Hom.resLE_comp_ι_assoc, comp_over]

/-- Chart evaluation formulas for an `ℝ`-point on the `k`-th standard affine chart of
`Proj P.quotientGrading`. -/
theorem chart_analytification_eval {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1))
    (q : (Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) : Scheme.{0}).Analytification ℝ) :
    let J := P.toIdeal.map (TauCeti.dehomogenize k)
    let V := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
    let qSpec := (projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q
    let φ := Spec.analytificationEquivAlgHom qSpec
    let w : Fin M → ℝ := fun j ↦ φ (Ideal.Quotient.mk J (MvPolynomial.X j))
    (∀ g : MvPolynomial (Fin M) ℝ, φ (Ideal.Quotient.mk J g) = MvPolynomial.eval w g) ∧
      w ∈ MvPolynomial.zeroLocus ℝ J ∧
      (projQuotientGradingι P).analytificationMap (V.ι.analytificationMap q) =
        projectiveSpaceChartEmbedding ℝ M k w ∧
      realProjectivePoint M
          ((projQuotientGradingι P).analytificationMap (V.ι.analytificationMap q)) =
        MvPolynomial.projMatrixChartForward M k w := by
  intro J V qSpec φ w
  have heval : ∀ g : MvPolynomial (Fin M) ℝ, φ (Ideal.Quotient.mk J g) = MvPolynomial.eval w g := by
    have hcomp : φ.comp (Ideal.Quotient.mkₐ ℝ J) = MvPolynomial.aeval w :=
      MvPolynomial.algHom_ext fun j ↦ by simp [w]
    intro g
    rw [← MvPolynomial.aeval_eq_eval, ← hcomp]
    rfl
  have hw : w ∈ MvPolynomial.zeroLocus ℝ J := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    rw [MvPolynomial.aeval_eq_eval, ← heval g, Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  have : ((projQuotientGradingι P).resLE (projectiveSpaceBasicOpen ℝ M k) V
      (projQuotientGradingι_preimage_projectiveSpaceBasicOpen P k).ge).IsOver (Spec (.of ℝ)) :=
    isOver_resLE_projQuotientGradingι P k
  have : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).IsOver (Spec (.of ℝ)) :=
    isOver_specMap_quotientMk (K := ℝ) J
  have hres := projQuotientGrading_resLE_chartIso ℝ P k
  have hspec_eq :
      (projectiveSpaceChartIsoSpec ℝ M k).hom.analytificationMap
          (((projQuotientGradingι P).resLE (projectiveSpaceBasicOpen ℝ M k) V
            (projQuotientGradingι_preimage_projectiveSpaceBasicOpen P k).ge).analytificationMap q) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).analytificationMap qSpec := by
    rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr hres,
      Scheme.Hom.analytificationMap_comp]
  have hcoord :
      projectiveSpaceChartAnalytificationEquiv ℝ M k
        (((projQuotientGradingι P).resLE (projectiveSpaceBasicOpen ℝ M k) V
          (projQuotientGradingι_preimage_projectiveSpaceBasicOpen P k).ge).analytificationMap q) =
        w := by
    funext j
    change Spec.analytificationEquivAlgHom
      ((projectiveSpaceChartIsoSpec ℝ M k).hom.analytificationMap _) (MvPolynomial.X j) = w j
    rw [hspec_eq]
    have hmk := analytificationEquivAlgHom_specMap (Ideal.Quotient.mkₐ ℝ J) qSpec
    exact congrArg (fun f : MvPolynomial (Fin M) ℝ →ₐ[ℝ] ℝ ↦ f (MvPolynomial.X j)) hmk
  have hι :
      (projQuotientGradingι P).analytificationMap (V.ι.analytificationMap q) =
        projectiveSpaceChartEmbedding ℝ M k w := by
    rw [← hcoord, projectiveSpaceChartEmbedding_chartAnalytificationEquiv,
      ← Scheme.Hom.analytificationMap_comp, ← Scheme.Hom.analytificationMap_comp]
    refine analytificationMap_congr ?_ q
    rw [projectiveSpaceChartι_def, Scheme.Hom.resLE_comp_ι]
  refine ⟨heval, hw, hι, ?_⟩
  rw [hι, realProjectivePoint_chart]

/-- Every point of the affine dehomogenized zero locus lifts to an `ℝ`-point on the `k`-th
standard chart of `Proj P.quotientGrading`. -/
theorem exists_chart_point_of_mem_zeroLocus {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) {w : Fin M → ℝ}
    (hw : w ∈ MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k))) :
    let V := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
    ∃ q : (V : Scheme.{0}).Analytification ℝ,
      realProjectivePoint M
          ((projQuotientGradingι P).analytificationMap (V.ι.analytificationMap q)) =
        MvPolynomial.projMatrixChartForward M k w := by
  intro V
  let J := P.toIdeal.map (TauCeti.dehomogenize k)
  let φ : (MvPolynomial (Fin M) ℝ ⧸ J) →ₐ[ℝ] ℝ :=
    Ideal.Quotient.liftₐ J (MvPolynomial.aeval w) fun g hg ↦
      MvPolynomial.mem_zeroLocus_iff.mp hw g hg
  have : (projQuotientGradingChartIsoSpec ℝ P k).inv.IsOver (Spec (.of ℝ)) :=
    isOver_projQuotientGradingChartIsoSpec_inv P k
  let q : (V : Scheme.{0}).Analytification ℝ :=
    (projQuotientGradingChartIsoSpec ℝ P k).inv.analytificationMap
      (Spec.analytificationEquivAlgHom.symm φ)
  refine ⟨q, ?_⟩
  have hchart := chart_analytification_eval P k q
  have hqSpec :
      (projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q =
        Spec.analytificationEquivAlgHom.symm φ :=
    Scheme.Iso.hom_analytificationMap_inv_analytificationMap _ _
  have hw_eq : (fun j : Fin M ↦
      Spec.analytificationEquivAlgHom
        ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q)
        (Ideal.Quotient.mk J (MvPolynomial.X j))) = w := by
    ext j
    rw [hqSpec, Equiv.apply_symm_apply]
    change MvPolynomial.aeval w (MvPolynomial.X j) = w j
    simp
  rw [hchart.2.2.2, hw_eq]

/-- On the `k`-th standard affine chart `D₊(X_k)` of `Proj P.quotientGrading`, the open image under
`projQuotientGradingι P` is the `k`-th diagonal-nonzero chart of
`MvPolynomial.projModelZeroLocus M P`. -/
theorem realProjectiveOpenImage_projQuotientGradingι_basicOpen {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) :
    realProjectiveOpenImage (projQuotientGradingι P)
        (Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))) =
      {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0} := by
  let V := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
  let J := P.toIdeal.map (TauCeti.dehomogenize k)
  ext A
  constructor
  · rintro ⟨p, hpV, rfl⟩
    have hmem : p ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
      rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]
      exact hpV
    obtain ⟨q, rfl⟩ := hmem
    obtain ⟨_, hw, _, hpt⟩ := chart_analytification_eval P k q
    dsimp only
    rw [hpt]
    refine ⟨?_, (MvPolynomial.projMatrixChartForward_mem M k _).2⟩
    rw [MvPolynomial.projMatrixChartForward_def]
    exact (MvPolynomial.mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus
      _ k P).mp hw
  · rintro ⟨hAP, hAk⟩
    have hAm : A ∈ MvPolynomial.projMatrixModel M :=
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hAP).1
    have hw : MvPolynomial.projMatrixChartBackward M k A ∈ MvPolynomial.zeroLocus ℝ J :=
      (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem hAm hAk).mp hAP
    obtain ⟨q, hq⟩ := exists_chart_point_of_mem_zeroLocus P k hw
    refine ⟨V.ι.analytificationMap q, ?_, ?_⟩
    · have hmem : V.ι.analytificationMap q ∈ Set.range (V.ι.analytificationMap (K := ℝ)) :=
        ⟨q, rfl⟩
      rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι] at hmem
      exact hmem
    · dsimp only
      rw [hq, MvPolynomial.projMatrixChartForward_projMatrixChartBackward hAm hAk]

/-- The real projective image of `projQuotientGradingι P` equals
`MvPolynomial.projModelZeroLocus M P`. -/
theorem realProjectiveImage_projQuotientGradingι {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    realProjectiveImage (projQuotientGradingι P) = MvPolynomial.projModelZeroLocus M P := by
  ext A
  constructor
  · rintro ⟨p, rfl⟩
    have hcov : p.toScheme ∈ ⨆ k : Fin (M + 1),
        Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) := by
      rw [P.iSup_basicOpen_eq_top]
      trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    have hmem : realProjectivePoint M ((projQuotientGradingι P).analytificationMap p) ∈
        realProjectiveOpenImage (projQuotientGradingι P)
          (Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))) :=
      ⟨p, hk, rfl⟩
    rw [realProjectiveOpenImage_projQuotientGradingι_basicOpen] at hmem
    exact hmem.1
  · intro hAP
    have hAm : A ∈ MvPolynomial.projMatrixModel M :=
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hAP).1
    obtain ⟨k, hk⟩ := MvPolynomial.exists_diag_ne_zero_of_mem_projMatrixModel hAm
    have hmem : A ∈ realProjectiveOpenImage (projQuotientGradingι P)
        (Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))) := by
      rw [realProjectiveOpenImage_projQuotientGradingι_basicOpen]
      exact ⟨hAP, hk⟩
    exact realProjectiveOpenImage_subset (projQuotientGradingι P) _ hmem

private noncomputable def chartCoordPoly' (M : ℕ) (k r : Fin (M + 1)) : MvPolynomial (Fin M) ℝ :=
  k.insertNth (α := fun _ ↦ MvPolynomial (Fin M) ℝ) 1 MvPolynomial.X r

private lemma eval_chartCoordPoly' (M : ℕ) (k r : Fin (M + 1)) (w : Fin M → ℝ) :
    MvPolynomial.eval w (chartCoordPoly' M k r) = Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r :=
  Fin.succAboveCases k (by simp [chartCoordPoly']) (fun j ↦ by simp [chartCoordPoly']) r

private lemma sum_sq_insertNth_one_ne_zero' {M : ℕ} (k : Fin (M + 1)) (w : Fin M → ℝ) :
    ∑ r : Fin (M + 1), Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r ^ 2 ≠ 0 := by
  have h1 : (1 : ℝ) ≤ ∑ r : Fin (M + 1), Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r ^ 2 := by
    simpa using Finset.single_le_sum
      (f := fun r : Fin (M + 1) ↦ Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r ^ 2)
      (fun r _ ↦ sq_nonneg _) (Finset.mem_univ k)
  linarith

/-- Restriction of `MvPolynomial.projMatrixChartForward M k` to any subset `S` mapping into `T` is
a regular map. -/
theorem isRegularMap_projMatrixChartForward_subset {M : ℕ} (k : Fin (M + 1))
    {S : Set (Fin M → ℝ)} {T : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ)}
    (hST : ∀ w ∈ S, MvPolynomial.projMatrixChartForward M k w ∈ T) :
    MvPolynomial.IsRegularMap
      (fun w : S ↦ (⟨MvPolynomial.projMatrixChartForward M k w.1, hST w.1 w.2⟩ : T)) := by
  let Q : MvPolynomial (Fin M) ℝ := ∑ r : Fin (M + 1), chartCoordPoly' M k r ^ 2
  have hQ : ∀ w : S, MvPolynomial.eval w.1 Q ≠ 0 := fun w ↦ by
    simpa [Q, eval_chartCoordPoly'] using sum_sq_insertNth_one_ne_zero' k w.1
  intro p
  refine (MvPolynomial.IsRegularFunction.div_mvPolynomial
    (P := chartCoordPoly' M k p.1 * chartCoordPoly' M k p.2) hQ).congr fun w ↦ ?_
  simp [MvPolynomial.projMatrixChartForward_def, MvPolynomial.projMatrixMap_def,
    eval_chartCoordPoly', Q]

/-- Restriction of `MvPolynomial.projMatrixChartBackward M k` to any subset `T` where `A (k, k) ≠ 0`
mapping into `S` is a regular map. -/
theorem isRegularMap_projMatrixChartBackward_subset {M : ℕ} (k : Fin (M + 1))
    {T : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ)} {S : Set (Fin M → ℝ)}
    (hTk : ∀ A ∈ T, A (k, k) ≠ 0)
    (hTS : ∀ A ∈ T, MvPolynomial.projMatrixChartBackward M k A ∈ S) :
    MvPolynomial.IsRegularMap
      (fun A : T ↦ (⟨MvPolynomial.projMatrixChartBackward M k A.1, hTS A.1 A.2⟩ : S)) := by
  intro j
  refine (MvPolynomial.IsRegularFunction.div_mvPolynomial
    (P := MvPolynomial.X (k, k.succAbove j)) (Q := MvPolynomial.X (k, k))
    fun A ↦ by simpa using hTk A.1 A.2).congr fun A ↦ ?_
  simp [MvPolynomial.projMatrixChartBackward_apply]

/-- The `k`-th affine dehomogenized zero locus of `P` is biregularly isomorphic to the `k`-th
standard affine chart of `realProjectiveImage (projQuotientGradingι P)`. -/
theorem areBiregularlyIsomorphic_zeroLocus_dehomogenize_realProjectiveOpenImage_basicOpen
    {M : ℕ} (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) :
    MvPolynomial.AreBiregularlyIsomorphic
      (MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k)))
      (realProjectiveOpenImage (projQuotientGradingι P)
        (Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)))) := by
  rw [realProjectiveOpenImage_projQuotientGradingι_basicOpen]
  let S := MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k))
  let T := {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0}
  have hST : ∀ w ∈ S, MvPolynomial.projMatrixChartForward M k w ∈ T := fun w hw ↦
    ⟨by rw [MvPolynomial.projMatrixChartForward_def]
        exact (MvPolynomial.mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus
          w k P).mp hw, (MvPolynomial.projMatrixChartForward_mem M k w).2⟩
  have hTS : ∀ A ∈ T, MvPolynomial.projMatrixChartBackward M k A ∈ S := fun A hA ↦
    (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hA.1).1 hA.2).mp hA.1
  refine ⟨fun w ↦ ⟨MvPolynomial.projMatrixChartForward M k w.1, hST w.1 w.2⟩,
    fun A ↦ ⟨MvPolynomial.projMatrixChartBackward M k A.1, hTS A.1 A.2⟩,
    isRegularMap_projMatrixChartForward_subset k hST,
    isRegularMap_projMatrixChartBackward_subset k (T := T) (fun _ hA ↦ hA.2) hTS,
    funext fun w ↦ Subtype.ext
      (MvPolynomial.projMatrixChartBackward_projMatrixChartForward M k w.1),
    funext fun A ↦ Subtype.ext (MvPolynomial.projMatrixChartForward_projMatrixChartBackward
      (MvPolynomial.mem_projModelZeroLocus_iff.mp A.2.1).1 A.2.2)⟩

private lemma mem_regularLocus_iff_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [IsIso (f.stalkMap x)] :
    x ∈ X.regularLocus ↔ f x ∈ Y.regularLocus := by
  rw [Scheme.mem_regularLocus, Scheme.mem_regularLocus]
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm,
    fun _ ↦ IsRegularLocalRing.of_ringEquiv e⟩

private lemma isRegularLocalRing_quotient_atPrime_congr {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) ℝ)) {w₁ w₂ : Fin M → ℝ} (h : w₁ = w₂) :
    IsRegularLocalRing (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w₁) ⧸
      J.map (algebraMap (MvPolynomial (Fin M) ℝ)
        (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w₁)))) ↔
    IsRegularLocalRing (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w₂) ⧸
      J.map (algebraMap (MvPolynomial (Fin M) ℝ)
        (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w₂)))) := by
  subst h; rfl

/-- On the `k`-th affine chart of `Proj P.quotientGrading`, the scheme point of `qSpec` equals
the quotient-spectrum point at the vanishing ideal of its chart coordinates. -/
theorem chart_qSpec_toScheme_eq_quotientSpecPoint {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1))
    (q : (Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) : Scheme.{0}).Analytification ℝ) :
    let J := P.toIdeal.map (TauCeti.dehomogenize k)
    let qSpec := (projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q
    let w : Fin M → ℝ := fun j ↦
      Spec.analytificationEquivAlgHom qSpec (Ideal.Quotient.mk J (MvPolynomial.X j))
    ∃ hJw : J ≤ MvPolynomial.pointVanishingIdeal w,
      qSpec.toScheme = quotientSpecPoint J (MvPolynomial.pointVanishingIdeal w) hJw := by
  intro J qSpec w
  obtain ⟨heval, hw, _, _⟩ := chart_analytification_eval P k q
  have hJw : J ≤ MvPolynomial.pointVanishingIdeal w := fun g hg ↦ by
    rw [MvPolynomial.mem_pointVanishingIdeal_iff, ← MvPolynomial.aeval_eq_eval]
    exact MvPolynomial.mem_zeroLocus_iff.mp hw g hg
  refine ⟨hJw, PrimeSpectrum.ext ?_⟩
  rw [toScheme_specAnalytification_asIdeal, quotientSpecPoint_asIdeal]
  ext y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  change Spec.analytificationEquivAlgHom qSpec (Ideal.Quotient.mk J g) = 0 ↔ _
  rw [heval g]
  constructor
  · intro hg
    exact ⟨g, MvPolynomial.mem_pointVanishingIdeal_iff.mpr hg, rfl⟩
  · rintro ⟨g', hg', hgg'⟩
    have hsub : g - g' ∈ J := Ideal.Quotient.eq.mp hgg'.symm
    have hg_mem : g ∈ MvPolynomial.pointVanishingIdeal w := by
      rw [← sub_add_cancel g g']
      exact Ideal.add_mem _ (hJw hsub) hg'
    exact MvPolynomial.mem_pointVanishingIdeal_iff.mp hg_mem

private lemma mem_regularLocus_projQuotientGrading_of_chart {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1))
    (q : (Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) : Scheme.{0}).Analytification ℝ) :
    ((Proj.basicOpen P.quotientGrading
        (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))).ι.analytificationMap q).toScheme ∈
      (Proj P.quotientGrading).regularLocus ↔
      ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∈
        (Spec (.of (MvPolynomial (Fin M) ℝ ⧸
          P.toIdeal.map (TauCeti.dehomogenize k)))).regularLocus := by
  let V := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
  have h1 : (V.ι.analytificationMap q).toScheme ∈ (Proj P.quotientGrading).regularLocus ↔
      q.toScheme ∈ (V : Scheme.{0}).regularLocus := by
    rw [Scheme.Analytification.toScheme_analytificationMap]
    exact (mem_regularLocus_iff_of_isIso_stalkMap V.ι q.toScheme).symm
  have h2 : q.toScheme ∈ (V : Scheme.{0}).regularLocus ↔
      ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∈
        (Spec (.of (MvPolynomial (Fin M) ℝ ⧸
          P.toIdeal.map (TauCeti.dehomogenize k)))).regularLocus := by
    rw [Scheme.Analytification.toScheme_analytificationMap]
    exact mem_regularLocus_iff_of_isIso_stalkMap
      (projQuotientGradingChartIsoSpec ℝ P k).hom q.toScheme
  exact h1.trans h2

private lemma mem_regularLocus_of_eq_quotientSpecPoint {M : ℕ}
    {J : Ideal (MvPolynomial (Fin M) ℝ)} {x : Spec (.of (MvPolynomial (Fin M) ℝ ⧸ J))}
    {w : Fin M → ℝ} {hJw : J ≤ MvPolynomial.pointVanishingIdeal w}
    (hx : x = quotientSpecPoint J (MvPolynomial.pointVanishingIdeal w) hJw) :
    x ∈ (Spec (.of (MvPolynomial (Fin M) ℝ ⧸ J))).regularLocus ↔
      IsRegularLocalRing (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w) ⧸
        J.map (algebraMap (MvPolynomial (Fin M) ℝ)
          (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w)))) := by
  subst hx
  exact mem_regularLocus_quotientSpecPoint_iff J (MvPolynomial.pointVanishingIdeal w) hJw

private lemma quotientSpecPoint_congr_point {M : ℕ} {J : Ideal (MvPolynomial (Fin M) ℝ)}
    {x : Spec (.of (MvPolynomial (Fin M) ℝ ⧸ J))} {w₁ w₂ : Fin M → ℝ}
    (h : w₁ = w₂) (hJw : J ≤ MvPolynomial.pointVanishingIdeal w₁)
    (hx : x = quotientSpecPoint J (MvPolynomial.pointVanishingIdeal w₁) hJw) :
    ∃ hJw' : J ≤ MvPolynomial.pointVanishingIdeal w₂,
      x = quotientSpecPoint J (MvPolynomial.pointVanishingIdeal w₂) hJw' := by
  subst h; exact ⟨hJw, hx⟩

private lemma chart_qSpec_toScheme_eq_quotientSpecPoint_backward {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1))
    (q : (Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) : Scheme.{0}).Analytification ℝ) :
    ∃ hJw : P.toIdeal.map (TauCeti.dehomogenize k) ≤
        MvPolynomial.pointVanishingIdeal (MvPolynomial.projMatrixChartBackward M k
          (realProjectivePoint M ((projQuotientGradingι P).analytificationMap
            ((Proj.basicOpen P.quotientGrading
              (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))).ι.analytificationMap q)))),
      ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme =
        quotientSpecPoint (P.toIdeal.map (TauCeti.dehomogenize k))
          (MvPolynomial.pointVanishingIdeal (MvPolynomial.projMatrixChartBackward M k
            (realProjectivePoint M ((projQuotientGradingι P).analytificationMap
              ((Proj.basicOpen P.quotientGrading
                (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))).ι.analytificationMap q)))))
          hJw := by
  have hpt := (chart_analytification_eval P k q).2.2.2
  obtain ⟨hJw, hq⟩ := chart_qSpec_toScheme_eq_quotientSpecPoint P k q
  refine quotientSpecPoint_congr_point ?_ hJw hq
  rw [hpt, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]

/-- Regularity of `p.toScheme` in `Proj P.quotientGrading` on the `k`-th chart is equivalent to
regularity of the quotient localization stalk at the chart coordinates
`projMatrixChartBackward M k (realProjectivePoint M ((projQuotientGradingι P).analytificationMap
p))`. -/
theorem toScheme_mem_regularLocus_iff_isRegularLocalRing_projQuotientGrading {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) (p : (Proj P.quotientGrading).Analytification ℝ)
    (hp : p.toScheme ∈ Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))) :
    p.toScheme ∈ (Proj P.quotientGrading).regularLocus ↔
      IsRegularLocalRing
        (Localization.AtPrime
          (MvPolynomial.pointVanishingIdeal
            (MvPolynomial.projMatrixChartBackward M k
              (realProjectivePoint M ((projQuotientGradingι P).analytificationMap p)))) ⧸
          (P.toIdeal.map (TauCeti.dehomogenize k)).map
            (algebraMap (MvPolynomial (Fin M) ℝ)
              (Localization.AtPrime
                (MvPolynomial.pointVanishingIdeal
                  (MvPolynomial.projMatrixChartBackward M k
                    (realProjectivePoint M
                      ((projQuotientGradingι P).analytificationMap p))))))) := by
  have hmem : p ∈ Set.range ((Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))).ι.analytificationMap (K := ℝ)) := by
    rw [Scheme.Hom.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]
    exact hp
  obtain ⟨q, hq⟩ := hmem
  have h12 := mem_regularLocus_projQuotientGrading_of_chart P k q
  obtain ⟨hJw, hqSpec_eq⟩ := chart_qSpec_toScheme_eq_quotientSpecPoint_backward P k q
  have hmain := h12.trans (mem_regularLocus_of_eq_quotientSpecPoint hqSpec_eq)
  have hL : p.toScheme ∈ (Proj P.quotientGrading).regularLocus ↔
      ((Proj.basicOpen P.quotientGrading
        (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))).ι.analytificationMap q).toScheme ∈
        (Proj P.quotientGrading).regularLocus := by
    rw [hq]
  exact (hL.trans hmain).trans (isRegularLocalRing_quotient_atPrime_congr _ (by rw [hq]))

/-- The real projective image of an integral closed subscheme of `projectiveSpace ℝ M` over
`Spec ℝ` is a real algebraic set. -/
theorem isAlgebraicSet_realProjectiveImage {M : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] :
    MvPolynomial.IsAlgebraicSet ℝ (realProjectiveImage i) := by
  obtain ⟨P, _, e, hcomm, hover, -⟩ := exists_iso_proj_quotientGrading_over_of_isIntegral i
  have : e.hom.IsOver (Spec (.of ℝ)) := ⟨hover⟩
  rw [projQuotientClosedImmersion_eq_projQuotientGradingι] at hcomm
  rw [realProjectiveImage_of_iso e hcomm, realProjectiveImage_projQuotientGradingι]
  exact MvPolynomial.isAlgebraicSet_projModelZeroLocus M P

private lemma mk_X_ne_zero_of_nonempty {M : ℕ}
    {P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ)} (k : Fin (M + 1))
    (hne : (MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k))).Nonempty) :
    Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k) ≠ 0 := by
  intro hx
  have h1 : (1 : MvPolynomial (Fin M) ℝ) ∈ P.toIdeal.map (TauCeti.dehomogenize k) := by
    have hde : TauCeti.dehomogenize k (MvPolynomial.X k : MvPolynomial (Fin (M + 1)) ℝ) = 1 := by
      simp [TauCeti.dehomogenize_X]
    rw [← hde]; exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨w, hw⟩ := hne
  simpa using MvPolynomial.mem_zeroLocus_iff.mp hw 1 h1

private lemma isPrime_dehomogenize_of_nonempty {M : ℕ}
    {P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ)}
    [P.toIdeal.IsPrime] (k : Fin (M + 1))
    (hne : (MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k))).Nonempty) :
    (P.toIdeal.map (TauCeti.dehomogenize k)).IsPrime := by
  let J := P.toIdeal.map (TauCeti.dehomogenize k)
  let x := Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)
  have hx0 : x ≠ 0 := mk_X_ne_zero_of_nonempty k hne
  have : IsDomain (MvPolynomial (Fin (M + 1)) ℝ ⧸ P.toIdeal) :=
    Ideal.Quotient.isDomain P.toIdeal
  have hle : Submonoid.powers x ≤ nonZeroDivisors (MvPolynomial (Fin (M + 1)) ℝ ⧸ P.toIdeal) := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx0)
  have : IsDomain (Localization.Away x) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away x) hle
  have : Nontrivial (Away P.quotientGrading x) := ⟨⟨0, 1, fun h01 ↦ by
    have hval := congrArg HomogeneousLocalization.val h01
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at hval
    exact zero_ne_one hval⟩⟩
  have : NoZeroDivisors (Away P.quotientGrading x) := ⟨fun {a b} hab ↦ by
    have hval := congrArg HomogeneousLocalization.val hab
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero, mul_eq_zero] at hval
    exact hval.imp
      (fun ha ↦ HomogeneousLocalization.val_injective (Submonoid.powers x)
        (ha.trans HomogeneousLocalization.val_zero.symm))
      (fun hb ↦ HomogeneousLocalization.val_injective (Submonoid.powers x)
        (hb.trans HomogeneousLocalization.val_zero.symm))⟩
  have : IsDomain (Away P.quotientGrading x) := {}
  have : IsDomain (MvPolynomial (Fin M) ℝ ⧸ J) :=
    (P.awayEquivDehomogenize k).symm.injective.isDomain
      (P.awayEquivDehomogenize k).symm.toRingHom
  exact (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance

private lemma dehomogenize_X_notMem_of_nonempty {M : ℕ}
    {P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ)}
    [P.toIdeal.IsPrime] {j k : Fin (M + 1)}
    (hnej : (MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize j))).Nonempty)
    (hnek : (MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k))).Nonempty) :
    TauCeti.dehomogenize j (MvPolynomial.X k : MvPolynomial (Fin (M + 1)) ℝ) ∉
      P.toIdeal.map (TauCeti.dehomogenize j) := by
  let xj := Ideal.Quotient.mk P.toIdeal (MvPolynomial.X j)
  let xk := Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)
  have hxj : xj ≠ 0 := mk_X_ne_zero_of_nonempty j hnej
  have hxk : xk ≠ 0 := mk_X_ne_zero_of_nonempty k hnek
  intro hmem
  have hmem1 : xk ∈ P.quotientGrading (1 • 1) := by
    rw [one_smul]; exact P.mk_X_mem_quotientGrading k
  let a : Away P.quotientGrading xj :=
    Away.mk P.quotientGrading (P.mk_X_mem_quotientGrading j) 1 xk hmem1
  have ha0 : P.awayEquivDehomogenize j a = 0 := by
    rw [HomogeneousIdeal.awayEquivDehomogenize_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hval0 : a.val = 0 := by
    rw [(P.awayEquivDehomogenize j).injective (ha0.trans (map_zero _).symm),
      HomogeneousLocalization.val_zero]
  rw [Away.val_mk, Localization.mk_eq_mk'_apply] at hval0
  obtain ⟨⟨c, ⟨n, rfl⟩⟩, hc⟩ :=
    (IsLocalization.mk'_eq_zero_iff (S := Localization (Submonoid.powers xj)) xk _).mp hval0
  have : IsDomain (MvPolynomial (Fin (M + 1)) ℝ ⧸ P.toIdeal) := Ideal.Quotient.isDomain P.toIdeal
  exact mul_ne_zero (pow_ne_zero n hxj) hxk hc

private lemma forall_isRegularLocalRing_zeroLocus_dehomogenize {M : ℕ}
    {P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ)}
    (hreg : ∀ z : Proj P.quotientGrading, z ∈ (Proj P.quotientGrading).regularLocus)
    (k : Fin (M + 1)) :
    ∀ w ∈ MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k)),
      IsRegularLocalRing (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w) ⧸
        (P.toIdeal.map (TauCeti.dehomogenize k)).map
          (algebraMap (MvPolynomial (Fin M) ℝ)
            (Localization.AtPrime (MvPolynomial.pointVanishingIdeal w)))) := by
  intro w hw
  let V := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
  obtain ⟨q, hq⟩ := exists_chart_point_of_mem_zeroLocus P k hw
  have hpV : (V.ι.analytificationMap q).toScheme ∈ V := by
    have hmem : V.ι.analytificationMap q ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := ⟨q, rfl⟩
    rwa [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι] at hmem
  have hreg_p := (toScheme_mem_regularLocus_iff_isRegularLocalRing_projQuotientGrading P k
    (V.ι.analytificationMap q) hpV).mp (hreg _)
  have hw_eq : MvPolynomial.projMatrixChartBackward M k
      (realProjectivePoint M
        ((projQuotientGradingι P).analytificationMap (V.ι.analytificationMap q))) = w := by
    rw [hq, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]
  exact (isRegularLocalRing_quotient_atPrime_congr _ hw_eq).mp hreg_p

/-- The `k`-th affine chart locus `{A ∈ projModelZeroLocus M P | A (k, k) ≠ 0}` is Zariski-open
in `projModelZeroLocus M P`. -/
theorem isZariskiOpenIn_projModelChart {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1)) :
    MvPolynomial.IsZariskiOpenIn {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0}
      (MvPolynomial.projModelZeroLocus M P) := by
  have hsub : MvPolynomial.projModelZeroLocus M P ⊆ MvPolynomial.projMatrixModel M :=
    fun _ hA ↦ (MvPolynomial.mem_projModelZeroLocus_iff.mp hA).1
  have h := (MvPolynomial.isZariskiOpenIn_projMatrixChart M k).mono_inter hsub
  have heq : MvPolynomial.projModelZeroLocus M P ∩
      {A ∈ MvPolynomial.projMatrixModel M | A (k, k) ≠ 0} =
      {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0} := by
    ext A
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩⟩
  rwa [heq] at h

private lemma isNonsingular_projModelZeroLocus_of_isPrime {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    [P.toIdeal.IsPrime]
    (hreg : ∀ z : Proj P.quotientGrading, z ∈ (Proj P.quotientGrading).regularLocus) :
    MvPolynomial.IsNonsingular ℝ (MvPolynomial.projModelZeroLocus M P) := by
  intro x
  have hAm : x.1 ∈ MvPolynomial.projMatrixModel M :=
    (MvPolynomial.mem_projModelZeroLocus_iff.mp x.2).1
  obtain ⟨k, hk⟩ := MvPolynomial.exists_diag_ne_zero_of_mem_projMatrixModel hAm
  let Jk := P.toIdeal.map (TauCeti.dehomogenize k)
  have hw : MvPolynomial.projMatrixChartBackward M k x.1 ∈ MvPolynomial.zeroLocus ℝ Jk :=
    (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem hAm hk).mp x.2
  have : Jk.IsPrime := isPrime_dehomogenize_of_nonempty k ⟨_, hw⟩
  have hns_aff : MvPolynomial.IsNonsingular ℝ (MvPolynomial.zeroLocus ℝ Jk) :=
    MvPolynomial.isNonsingular_zeroLocus_of_isPrime_of_forall_isRegularLocalRing
      (forall_isRegularLocalRing_zeroLocus_dehomogenize hreg k)
  have hbir := areBiregularlyIsomorphic_zeroLocus_dehomogenize_realProjectiveOpenImage_basicOpen P k
  rw [realProjectiveOpenImage_projQuotientGradingι_basicOpen] at hbir
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hbir.symm
  exact (MvPolynomial.isNonsingularAt_iff_of_biregular_open (isZariskiOpenIn_projModelChart P k)
    (MvPolynomial.isZariskiOpenIn_self (MvPolynomial.zeroLocus ℝ Jk))
    hf hg hgf hfg ⟨x.1, ⟨x.2, hk⟩⟩).mpr (hns_aff _)

/-- If `Z` is an integral scheme over `Spec ℝ` all of whose points are regular and
`i : Z ⟶ projectiveSpace ℝ M` is a closed immersion over `Spec ℝ`, then `realProjectiveImage i`
is nonsingular as a real algebraic set. -/
theorem isNonsingular_realProjectiveImage {M : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] (hreg : ∀ z : Z, z ∈ Z.regularLocus) :
    MvPolynomial.IsNonsingular ℝ (realProjectiveImage i) := by
  obtain ⟨P, hP, e, hcomm, hover, -⟩ := exists_iso_proj_quotientGrading_over_of_isIntegral i
  have : P.toIdeal.IsPrime := hP
  have : e.hom.IsOver (Spec (.of ℝ)) := ⟨hover⟩
  rw [projQuotientClosedImmersion_eq_projQuotientGradingι] at hcomm
  rw [realProjectiveImage_of_iso e hcomm, realProjectiveImage_projQuotientGradingι]
  refine isNonsingular_projModelZeroLocus_of_isPrime P fun z ↦ ?_
  exact (mem_regularLocus_iff_of_isIso_stalkMap e.inv z).mpr (hreg (e.inv z))

/-- Smoothness specialization of `isNonsingular_realProjectiveImage`. -/
theorem isNonsingular_realProjectiveImage_of_smooth {M : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] [Smooth (Z ↘ Spec (.of ℝ))] :
    MvPolynomial.IsNonsingular ℝ (realProjectiveImage i) := by
  refine isNonsingular_realProjectiveImage i fun z ↦ ?_
  have hsub := Scheme.Hom.smoothLocus_subset_regularLocus (Z ↘ Spec (.of ℝ))
  have htop : (Z ↘ Spec (.of ℝ)).smoothLocus = ⊤ :=
    Scheme.Hom.smoothLocus_eq_top (Z ↘ Spec (.of ℝ))
  exact hsub (by rw [htop]; trivial)

private lemma isZariskiIrreducible_projModelZeroLocus_of_isPrime {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    [P.toIdeal.IsPrime]
    (hreg : ∀ z : Proj P.quotientGrading, z ∈ (Proj P.quotientGrading).regularLocus)
    (hne : (MvPolynomial.projModelZeroLocus M P).Nonempty) :
    MvPolynomial.IsZariskiIrreducible (MvPolynomial.projModelZeroLocus M P) := by
  classical
  let U : Fin (M + 1) → Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
    fun k ↦ {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0}
  have hUopen : ∀ k, MvPolynomial.IsZariskiOpenIn (U k) (MvPolynomial.projModelZeroLocus M P) :=
    isZariskiOpenIn_projModelChart P
  have hUirr : ∀ k, (U k).Nonempty → MvPolynomial.IsZariskiIrreducible (U k) := by
    intro k hk_ne
    obtain ⟨A, hAP, hAk⟩ := hk_ne
    have hAm := (MvPolynomial.mem_projModelZeroLocus_iff.mp hAP).1
    have hw : MvPolynomial.projMatrixChartBackward M k A ∈
        MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k)) :=
      (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem hAm hAk).mp hAP
    have : (P.toIdeal.map (TauCeti.dehomogenize k)).IsPrime :=
      isPrime_dehomogenize_of_nonempty k ⟨_, hw⟩
    have hirr_aff := MvPolynomial.isZariskiIrreducible_zeroLocus_of_isPrime_of_isRegularLocalRing hw
      (forall_isRegularLocalRing_zeroLocus_dehomogenize hreg k _ hw)
    have hbir :=
      areBiregularlyIsomorphic_zeroLocus_dehomogenize_realProjectiveOpenImage_basicOpen P k
    rw [realProjectiveOpenImage_projQuotientGradingι_basicOpen] at hbir
    exact hbir.isZariskiIrreducible_iff.mp hirr_aff
  have hinter : ∀ j k, (U j).Nonempty → (U k).Nonempty → (U j ∩ U k).Nonempty := by
    intro j k hj_ne hk_ne
    obtain ⟨Aj, hAjP, hAj⟩ := hj_ne
    obtain ⟨Ak, hAkP, hAk⟩ := hk_ne
    have hwj : MvPolynomial.projMatrixChartBackward M j Aj ∈
        MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize j)) :=
      (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem
        (MvPolynomial.mem_projModelZeroLocus_iff.mp hAjP).1 hAj).mp hAjP
    have hwk : MvPolynomial.projMatrixChartBackward M k Ak ∈
        MvPolynomial.zeroLocus ℝ (P.toIdeal.map (TauCeti.dehomogenize k)) :=
      (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem
        (MvPolynomial.mem_projModelZeroLocus_iff.mp hAkP).1 hAk).mp hAkP
    have : (P.toIdeal.map (TauCeti.dehomogenize j)).IsPrime :=
      isPrime_dehomogenize_of_nonempty j ⟨_, hwj⟩
    have hnotmem := dehomogenize_X_notMem_of_nonempty (P := P) ⟨_, hwj⟩ ⟨_, hwk⟩
    have hvan := MvPolynomial.vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing hwj
      (forall_isRegularLocalRing_zeroLocus_dehomogenize hreg j _ hwj)
    rw [← hvan, MvPolynomial.mem_vanishingIdeal_iff] at hnotmem
    push Not at hnotmem
    obtain ⟨w, hw, hne_eval⟩ := hnotmem
    rw [MvPolynomial.aeval_eq_eval, TauCeti.eval_dehomogenize, MvPolynomial.eval_X] at hne_eval
    have hmemP :
        MvPolynomial.projMatrixChartForward M j w ∈ MvPolynomial.projModelZeroLocus M P := by
      rw [MvPolynomial.projMatrixChartForward_def]
      exact (MvPolynomial.mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus
        w j P).mp hw
    refine ⟨MvPolynomial.projMatrixChartForward M j w,
      ⟨hmemP, (MvPolynomial.projMatrixChartForward_mem M j w).2⟩, ⟨hmemP, ?_⟩⟩
    rw [MvPolynomial.projMatrixChartForward_apply, MvPolynomial.projMatrixMap_apply]
    exact div_ne_zero (mul_ne_zero hne_eval hne_eval) (sum_sq_insertNth_one_ne_zero' j w)
  let S : Finset (Fin (M + 1)) := Finset.univ.filter fun k ↦ (U k).Nonempty
  have hfin : ∀ T : Finset (Fin (M + 1)), T ⊆ S → T.Nonempty →
      MvPolynomial.IsZariskiIrreducible (⋃ k ∈ T, U k) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ h; exact (Finset.not_nonempty_empty h).elim
    | insert a T haT ih =>
      intro hTS _
      have ha_ne : (U a).Nonempty := (Finset.mem_filter.mp (hTS (Finset.mem_insert_self a T))).2
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · simpa using hUirr a ha_ne
      · have ⟨b, hbT⟩ := hTne
        have hb_ne : (U b).Nonempty :=
          (Finset.mem_filter.mp (hTS (Finset.mem_insert_of_mem hbT))).2
        let Y := ⋃ k ∈ insert a T, U k
        have hYsub : Y ⊆ MvPolynomial.projModelZeroLocus M P :=
          Set.iUnion₂_subset fun k _ ↦ (hUopen k).subset
        have h1sub : U a ⊆ Y := fun A hA ↦ Set.mem_biUnion (Finset.mem_insert_self a T) hA
        have h2sub : (⋃ k ∈ T, U k) ⊆ Y := fun A hA ↦ by
          obtain ⟨k, hkT, hkA⟩ := Set.mem_iUnion₂.mp hA
          exact Set.mem_biUnion (Finset.mem_insert_of_mem hkT) hkA
        have h1open : MvPolynomial.IsZariskiOpenIn (U a) Y := by
          have h := (hUopen a).mono_inter hYsub; rwa [Set.inter_eq_right.mpr h1sub] at h
        have h2open : MvPolynomial.IsZariskiOpenIn (⋃ k ∈ T, U k) Y := by
          have hSopen : MvPolynomial.IsZariskiOpenIn (⋃ k ∈ (T : Set (Fin (M + 1))), U k)
              (MvPolynomial.projModelZeroLocus M P) :=
            MvPolynomial.IsZariskiOpenIn.biUnion (fun k _ ↦ hUopen k)
          have h := hSopen.mono_inter hYsub
          have hsub' : (⋃ k ∈ (T : Set (Fin (M + 1))), U k) ⊆ Y := by
            simpa only [Finset.mem_coe] using h2sub
          rw [Set.inter_eq_right.mpr hsub'] at h
          simpa only [Finset.mem_coe] using h
        obtain ⟨x, hx1, hx2⟩ := hinter a b ha_ne hb_ne
        refine MvPolynomial.IsZariskiIrreducible.of_isZariskiOpenIn_union h1open h2open ?_
          ⟨x, hx1, Set.mem_biUnion hbT hx2⟩ (hUirr a ha_ne)
          (ih (fun k hk ↦ hTS (Finset.mem_insert_of_mem hk)) hTne)
        intro A hA
        obtain ⟨k, hk, hAk⟩ := Set.mem_iUnion₂.mp hA
        exact (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ Or.inl hAk)
          (fun hkT ↦ Or.inr (Set.mem_biUnion hkT hAk))
  have hcov : (⋃ k ∈ S, U k) = MvPolynomial.projModelZeroLocus M P := by
    ext A; refine ⟨fun h ↦ let ⟨_, _, hk⟩ := Set.mem_iUnion₂.mp h; hk.1, fun hAP ↦ ?_⟩
    obtain ⟨k, hk⟩ := MvPolynomial.exists_diag_ne_zero_of_mem_projMatrixModel
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hAP).1
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨A, hAP, hk⟩⟩) ⟨hAP, hk⟩
  have hSne : S.Nonempty := by
    obtain ⟨A, hAP⟩ := hne
    obtain ⟨k, hk⟩ := MvPolynomial.exists_diag_ne_zero_of_mem_projMatrixModel
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hAP).1
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨A, hAP, hk⟩⟩⟩
  rw [← hcov]; exact hfin S (Finset.Subset.refl S) hSne

/-- If `Z` is an integral regular scheme over `Spec ℝ` and `i : Z ⟶ projectiveSpace ℝ M` is a
closed immersion over `Spec ℝ` with nonempty real projective image, then `realProjectiveImage i`
is Zariski-irreducible. -/
theorem isZariskiIrreducible_realProjectiveImage {M : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] (hreg : ∀ z : Z, z ∈ Z.regularLocus)
    (hne : (realProjectiveImage i).Nonempty) :
    MvPolynomial.IsZariskiIrreducible (realProjectiveImage i) := by
  obtain ⟨P, hP, e, hcomm, hover, -⟩ := exists_iso_proj_quotientGrading_over_of_isIntegral i
  have : P.toIdeal.IsPrime := hP
  have : e.hom.IsOver (Spec (.of ℝ)) := ⟨hover⟩
  rw [projQuotientClosedImmersion_eq_projQuotientGradingι] at hcomm
  rw [realProjectiveImage_of_iso e hcomm, realProjectiveImage_projQuotientGradingι] at hne ⊢
  refine isZariskiIrreducible_projModelZeroLocus_of_isPrime P (fun z ↦ ?_) hne
  exact (mem_regularLocus_iff_of_isIso_stalkMap e.inv z).mpr (hreg (e.inv z))

/-- Smoothness specialization of `isZariskiIrreducible_realProjectiveImage`. -/
theorem isZariskiIrreducible_realProjectiveImage_of_smooth {M : ℕ} {Z : Scheme.{0}}
    [IsIntegral Z] [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] [Smooth (Z ↘ Spec (.of ℝ))]
    (hne : (realProjectiveImage i).Nonempty) :
    MvPolynomial.IsZariskiIrreducible (realProjectiveImage i) := by
  refine isZariskiIrreducible_realProjectiveImage i (fun z ↦ ?_) hne
  have hsub := Scheme.Hom.smoothLocus_subset_regularLocus (Z ↘ Spec (.of ℝ))
  have htop : (Z ↘ Spec (.of ℝ)).smoothLocus = ⊤ :=
    Scheme.Hom.smoothLocus_eq_top (Z ↘ Spec (.of ℝ))
  exact hsub (by rw [htop]; trivial)

end ProjQuotientCharts

end AlgebraicGeometry
