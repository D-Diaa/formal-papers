/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.WeakContainmentOps
public import TauCeti.RepresentationTheory.Continuous.Conjugate

/-!
# Matrix-Coefficient Characterization, Infinite Amplification, and Functoriality

This module develops functorial closure properties and matrix-coefficient characterizations of
Zimmer--Fell weak containment `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained`:
restriction along continuous group homomorphisms, invariant subrepresentations, external Hilbert
tensor products `PaperLib.RepresentationTheory.FellUnitaryDualTop.outerTensorRep`,
finite-dimensional conjugate representations
`PaperLib.RepresentationTheory.FellUnitaryDualTop.conjRep`, convex-combination approximation by
unit vectors, and single-vector reduction via countable infinite amplification
`PaperLib.RepresentationTheory.FellUnitaryDualTop.infAmplification`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.outerTensorRep`: external Hilbert tensor
  product representation `π₁ boxtimes π₂` of `G₁ × G₂` on `HilbertTensor ℂ H₁ H₂` (implemented
  via `ContRepresentation.externalHilbertTensor`).
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.conjRep`: conjugate (contragredient)
  representation attached to a finite orthonormal basis.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.infAmplification`: countable infinite
  amplification `∞ · σ` acting on `lp (fun _ : ℕ ↦ H) 2`.

## Main results

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.outerTensorRep_eq_externalHilbertTensor`:
  identification of `outerTensorRep` with `ContRepresentation.externalHilbertTensor`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_restrict`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_subrepresentation`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_outerTensorRep`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_conjugate`: functoriality of
  weak containment under restriction, subrepresentations, external tensor products, and basis
  conjugation.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_preorder_directSum_tensor`:
  bundled preorder and closure properties of weak containment.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_iff_convexCombo`:
  characterization of weak containment via compact-uniform approximation by convex combinations
  of normalized diagonal matrix coefficients.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_infAmplification_iff`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_iff_single_infAmplification`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_cyclic_compactUniform_iff`:
  infinite-amplification reduction and cyclic compact-uniform equivalence.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, 2008, Appendix F.
* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Birkhäuser, 1984, Chapter 7.
* J. Dixmier, *C\*-Algebras*, North-Holland, 1977, Chapter 18.

## Tags

weak containment, matrix coefficient, infinite amplification, outer tensor product, conjugate
representation
-/

public section

universe u₁ u₂ u₃ u₄ u₅ u₆

open Filter Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped ComplexOrder InnerProductSpace

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

/-! ### Restriction and subrepresentations -/

section RestrictionAndSubrepresentations

variable {G : Type*} [Group G] {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Diagonal matrix coefficient of a representation restricted along a group homomorphism. -/
@[simp, grind =]
theorem diagMatrixCoeff_restrict {G' : Type*} [Group G'] (π : ContRepresentation ℂ G H)
    (φ : G' →* G) (ξ : H) (g' : G') :
    diagMatrixCoeff (π.restrict φ) ξ g' = diagMatrixCoeff π ξ (φ g') := by
  simp [diagMatrixCoeff_apply]

/-- Restricting a strongly continuous representation along a continuous group homomorphism
preserves strong continuity. -/
theorem isStronglyContinuousRep_restrict {G' : Type*} [Group G'] [TopologicalSpace G']
    [TopologicalSpace G] {π : ContRepresentation ℂ G H} (φ : G' →* G) (hφ : Continuous φ)
    (hc : IsStronglyContinuousRep π) : IsStronglyContinuousRep (π.restrict φ) := by
  rw [isStronglyContinuousRep_iff] at hc ⊢
  exact fun v ↦ (hc v).comp hφ

/-- Weak containment is preserved under restriction along a continuous group homomorphism. -/
theorem weaklyContained_restrict {G' : Type*} [Group G'] [TopologicalSpace G']
    [TopologicalSpace G] {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (φ : G' →* G) (hφ : Continuous φ) (h : WeaklyContained π σ) :
    WeaklyContained (π.restrict φ) (σ.restrict φ) := by
  rw [weaklyContained_iff] at h ⊢
  intro ξ K hK ε hε
  obtain ⟨n, η, hη⟩ := h ξ (φ '' K) (hK.image hφ) ε hε
  refine ⟨n, η, fun g' hg' ↦ ?_⟩
  simpa only [diagMatrixCoeff_restrict] using hη (φ g') ⟨g', hg', rfl⟩

/-- Diagonal matrix coefficient of an invariant subrepresentation equals the ambient diagonal
matrix coefficient. -/
@[simp, grind =]
theorem diagMatrixCoeff_subrepresentation (π : ContRepresentation ℂ G H) (W : Submodule ℂ H)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (ξ : W) (g : G) :
    diagMatrixCoeff (ContRepresentation.subrepresentation π W hW) ξ g =
      diagMatrixCoeff π (ξ : H) g := by
  simp [diagMatrixCoeff_apply, Submodule.coe_inner]

/-- An invariant subrepresentation of a strongly continuous representation is strongly
continuous. -/
theorem isStronglyContinuousRep_subrepresentation [TopologicalSpace G]
    {π : ContRepresentation ℂ G H} (hc : IsStronglyContinuousRep π) (W : Submodule ℂ H)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    IsStronglyContinuousRep (ContRepresentation.subrepresentation π W hW) := by
  rw [isStronglyContinuousRep_iff] at hc ⊢
  intro v
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  simpa only [Function.comp_def, ContRepresentation.coe_subrepresentation_apply] using hc (v : H)

/-- Every invariant subrepresentation is weakly contained in the ambient representation. -/
theorem weaklyContained_subrepresentation [TopologicalSpace G]
    (π : ContRepresentation ℂ G H) (W : Submodule ℂ H) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    WeaklyContained (ContRepresentation.subrepresentation π W hW) π := by
  rw [weaklyContained_iff]
  intro ξ _ _ _ hε
  exact ⟨1, fun _ ↦ (ξ : H), fun g _ ↦ by
    rw [Fin.sum_univ_one, diagMatrixCoeff_subrepresentation, sub_self, norm_zero]
    exact hε⟩

/-- Inclusion of invariant subspaces induces weak containment between the corresponding
subrepresentations. -/
theorem weaklyContained_subrepresentation_mono [TopologicalSpace G]
    (π : ContRepresentation ℂ G H) {W₁ W₂ : Submodule ℂ H}
    (hW₁ : ∀ g, ∀ v ∈ W₁, π g v ∈ W₁) (hW₂ : ∀ g, ∀ v ∈ W₂, π g v ∈ W₂) (hle : W₁ ≤ W₂) :
    WeaklyContained (ContRepresentation.subrepresentation π W₁ hW₁)
      (ContRepresentation.subrepresentation π W₂ hW₂) := by
  rw [weaklyContained_iff]
  intro ξ _ _ _ hε
  exact ⟨1, fun _ ↦ ⟨ξ.1, hle ξ.2⟩, fun g _ ↦ by
    rw [Fin.sum_univ_one, diagMatrixCoeff_subrepresentation, diagMatrixCoeff_subrepresentation,
      sub_self, norm_zero]
    exact hε⟩

/-- The subrepresentation on the full subspace `⊤` is unitarily equivalent to the ambient
representation. -/
theorem isUnitarilyEquivRep_subrepresentation_top (π : ContRepresentation ℂ G H)
    (hW : ∀ g, ∀ v ∈ (⊤ : Submodule ℂ H), π g v ∈ (⊤ : Submodule ℂ H)) :
    IsUnitarilyEquivRep (ContRepresentation.subrepresentation π ⊤ hW) π := by
  let U : (⊤ : Submodule ℂ H) ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := Submodule.topEquiv
      norm_map' := fun _ ↦ rfl }
  rw [isUnitarilyEquivRep_iff]
  exact ⟨U, fun g v ↦ ContRepresentation.coe_subrepresentation_apply g v⟩

/-- A unitary equivalence between representations restricts to a unitary equivalence between any
invariant subspace and its image. -/
theorem isUnitarilyEquivRep_subrepresentation_map {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} {U : H₁ ≃ₗᵢ[ℂ] H₂}
    (hU : ∀ (g : G) (v : H₁), U (π₁ g v) = π₂ g (U v))
    (W : Submodule ℂ H₁) (hW : ∀ g, ∀ v ∈ W, π₁ g v ∈ W) :
    let W' : Submodule ℂ H₂ := W.map U.toLinearMap
    let hW' : ∀ g, ∀ w ∈ W', π₂ g w ∈ W' := by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨π₁ g v, hW g v hv, hU g v⟩
    IsUnitarilyEquivRep (ContRepresentation.subrepresentation π₁ W hW)
      (ContRepresentation.subrepresentation π₂ W' hW') := by
  intro W' hW'
  let V : W ≃ₗᵢ[ℂ] W' :=
    { toFun := fun v ↦ ⟨U v.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨U.symm w.1, by
        rcases w.2 with ⟨v, hv, hvw⟩
        have h : U.symm w.1 = v := U.symm_apply_eq.mpr hvw.symm
        rwa [h]⟩
      left_inv := fun v ↦ Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (U.apply_symm_apply w.1)
      map_add' := fun x y ↦ Subtype.ext (map_add U x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul U c x.1)
      norm_map' := fun x ↦ by
        change ‖U x.1‖ = ‖x.1‖
        exact U.norm_map x.1 }
  rw [isUnitarilyEquivRep_iff]
  refine ⟨V, fun g v ↦ Subtype.ext ?_⟩
  change U ((ContRepresentation.subrepresentation π₁ W hW g v : W) : H₁) =
    ((ContRepresentation.subrepresentation π₂ W' hW' g (V v) : W') : H₂)
  rw [ContRepresentation.coe_subrepresentation_apply,
    ContRepresentation.coe_subrepresentation_apply]
  exact hU g v.1

end RestrictionAndSubrepresentations

/-! ### External Hilbert tensor product representations -/

section OuterTensorProduct

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
  {H₁ H₂ H₃ H₄ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]

/-- External Hilbert tensor product representation $\pi_1 \boxtimes \pi_2$ of $G_1 \times G_2$
on `HilbertTensor ℂ H₁ H₂`, implemented via `ContRepresentation.externalHilbertTensor`. -/
noncomputable def outerTensorRep
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂) :
    ContRepresentation ℂ (G₁ × G₂) (HilbertTensor ℂ H₁ H₂) :=
  π₁.externalHilbertTensor π₂

/-- Identification of `outerTensorRep` with `ContRepresentation.externalHilbertTensor`. -/
theorem outerTensorRep_eq_externalHilbertTensor
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂) :
    outerTensorRep π₁ π₂ = π₁.externalHilbertTensor π₂ := by rfl

/-- Definitional unfolding of `outerTensorRep`. -/
lemma outerTensorRep_def (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂) :
    outerTensorRep π₁ π₂ =
      tensorRep (π₁.restrict (MonoidHom.fst G₁ G₂)) (π₂.restrict (MonoidHom.snd G₁ G₂)) := by
  rw [outerTensorRep_eq_externalHilbertTensor, tensorRep_eq_hilbertTensor,
    ContRepresentation.externalHilbertTensor_def]

/-- Evaluation of `outerTensorRep π₁ π₂` at `(g₁, g₂)`. -/
@[simp, grind =]
theorem outerTensorRep_apply
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂) (g : G₁ × G₂) :
    outerTensorRep π₁ π₂ g = HilbertTensor.mapL (π₁ g.1) (π₂ g.2) :=
  ContRepresentation.externalHilbertTensor_apply π₁ π₂ g

/-- Action of `outerTensorRep π₁ π₂` on a completed elementary tensor. -/
@[grind =]
theorem outerTensorRep_apply_tmul
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂)
    (g : G₁ × G₂) (v : H₁) (w : H₂) :
    outerTensorRep π₁ π₂ g (HilbertTensor.tmul ℂ v w) =
      HilbertTensor.tmul ℂ (π₁ g.1 v) (π₂ g.2 w) :=
  ContRepresentation.externalHilbertTensor_tmul π₁ π₂ g v w

/-- Diagonal matrix coefficient of `outerTensorRep π₁ π₂` on an elementary tensor factors as the
product of the factor diagonal matrix coefficients. -/
@[simp, grind =]
theorem diagMatrixCoeff_outerTensorRep_tmul
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂)
    (v : H₁) (w : H₂) (g : G₁ × G₂) :
    diagMatrixCoeff (outerTensorRep π₁ π₂) (HilbertTensor.tmul ℂ v w) g =
      diagMatrixCoeff π₁ v g.1 * diagMatrixCoeff π₂ w g.2 := by
  simp only [diagMatrixCoeff_apply, outerTensorRep_eq_externalHilbertTensor,
    ContRepresentation.inner_externalHilbertTensor_tmul]

/-- The external Hilbert tensor product of two unitary representations is unitary. -/
theorem isUnitary_outerTensorRep
    {π₁ : ContRepresentation ℂ G₁ H₁} {π₂ : ContRepresentation ℂ G₂ H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary) :
    (outerTensorRep π₁ π₂).IsUnitary :=
  hπ₁.externalHilbertTensor hπ₂

/-- The external Hilbert tensor product of two strongly continuous unitary representations is
strongly continuous. -/
theorem isStronglyContinuousRep_outerTensorRep
    [TopologicalSpace G₁] [TopologicalSpace G₂]
    {π₁ : ContRepresentation ℂ G₁ H₁} {π₂ : ContRepresentation ℂ G₂ H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hc₁ : IsStronglyContinuousRep π₁) (hc₂ : IsStronglyContinuousRep π₂) :
    IsStronglyContinuousRep (outerTensorRep π₁ π₂) :=
  (isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mpr
    (ContRepresentation.IsStronglyContinuous.externalHilbertTensor hπ₁ hπ₂
      ((isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mp hc₁)
      ((isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mp hc₂))

/-- External Hilbert tensor products of unitary representations are monotone with respect to weak
containment. -/
theorem weaklyContained_outerTensorRep
    [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompleteSpace H₁] [CompleteSpace H₃]
    {π₁ : ContRepresentation ℂ G₁ H₁} {σ₁ : ContRepresentation ℂ G₁ H₂}
    {π₂ : ContRepresentation ℂ G₂ H₃} {σ₂ : ContRepresentation ℂ G₂ H₄}
    (hπ₁ : π₁.IsUnitary) (hσ₁ : σ₁.IsUnitary)
    (hπ₂ : π₂.IsUnitary) (hσ₂ : σ₂.IsUnitary)
    (h₁ : WeaklyContained π₁ σ₁) (h₂ : WeaklyContained π₂ σ₂) :
    WeaklyContained (outerTensorRep π₁ π₂) (outerTensorRep σ₁ σ₂) :=
  WeaklyContained.of_contRepresentation
    ((h₁.toContRepresentation hπ₁ hσ₁).externalHilbertTensor hπ₁ hπ₂
      (h₂.toContRepresentation hπ₂ hσ₂))

end OuterTensorProduct

/-! ### Conjugate and contragredient representations -/

section ConjugateRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Conjugate (contragredient) representation $\overline{\pi}$ attached to a finite orthonormal
basis $e$, given by `OrthonormalBasis.conjugate e π`. -/
noncomputable abbrev conjRep {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (π : ContRepresentation ℂ G H) : ContRepresentation ℂ G H :=
  OrthonormalBasis.conjugate e π

omit [TopologicalSpace G] in
/-- Action of the conjugate representation `conjRep e π` on a vector. -/
theorem conjRep_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (π : ContRepresentation ℂ G H) (g : G) (x : H) :
    conjRep e π g x = e.conjugation (π g (e.conjugation x)) := by
  simp [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply]

omit [TopologicalSpace G] in
/-- The conjugate representation attached to a finite orthonormal basis of a unitary
representation is unitary. -/
theorem isUnitary_conjRep {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) : (conjRep e π).IsUnitary :=
  OrthonormalBasis.isUnitary_conjugate e hπ

/-- The conjugate representation attached to a finite orthonormal basis preserves strong
continuity. -/
theorem isStronglyContinuousRep_conjRep {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    {π : ContRepresentation ℂ G H} (hc : IsStronglyContinuousRep π) :
    IsStronglyContinuousRep (conjRep e π) := by
  rw [isStronglyContinuousRep_iff] at hc ⊢
  intro v
  have hfun : (fun g : G ↦ conjRep e π g v) =
      fun g ↦ e.conjugation (π g (e.conjugation v)) := by
    ext g
    exact conjRep_apply e π g v
  rw [hfun]
  exact e.conjugation.continuous.comp (hc (e.conjugation v))

omit [TopologicalSpace G] in
/-- Diagonal matrix coefficient of `conjRep e π` at a conjugated vector is the complex conjugate
of the original diagonal matrix coefficient. -/
@[simp, grind =]
theorem diagMatrixCoeff_conjRep {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (π : ContRepresentation ℂ G H) (ξ : H) (g : G) :
    diagMatrixCoeff (conjRep e π) (e.conjugation ξ) g =
      starRingEnd ℂ (diagMatrixCoeff π ξ g) := by
  simp only [diagMatrixCoeff_apply, conjRep_apply, e.conjugation_conjugation,
    e.inner_conjugation_conjugation]

omit [TopologicalSpace G] in
/-- Diagonal matrix coefficient of `conjRep e π` at an arbitrary vector. -/
theorem diagMatrixCoeff_conjRep_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (π : ContRepresentation ℂ G H) (η : H) (g : G) :
    diagMatrixCoeff (conjRep e π) η g =
      starRingEnd ℂ (diagMatrixCoeff π (e.conjugation η) g) := by
  simpa only [e.conjugation_conjugation] using
    diagMatrixCoeff_conjRep e π (e.conjugation η) g

omit [TopologicalSpace G] in
/-- Conjugate representations defined with respect to two finite orthonormal bases of the same
space are unitarily equivalent. -/
theorem isUnitarilyEquivRep_conjugate {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H) (e₂ : OrthonormalBasis ι₂ ℂ H)
    (π : ContRepresentation ℂ G H) :
    IsUnitarilyEquivRep (OrthonormalBasis.conjugate e₁ π) (OrthonormalBasis.conjugate e₂ π) := by
  let U : H ≃ₗᵢ[ℂ] H :=
    { toFun := fun x ↦ e₂.conjugation (e₁.conjugation x)
      invFun := fun y ↦ e₁.conjugation (e₂.conjugation y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by
        rw [e₁.conjugation.map_smulₛₗ, e₂.conjugation.map_smulₛₗ, Complex.conj_conj,
          RingHom.id_apply]
      norm_map' := fun x ↦ by simp }
  rw [isUnitarilyEquivRep_iff]
  refine ⟨U, fun g v ↦ ?_⟩
  change e₂.conjugation (e₁.conjugation (conjRep e₁ π g v)) =
    conjRep e₂ π g (e₂.conjugation (e₁.conjugation v))
  rw [conjRep_apply, conjRep_apply, e₁.conjugation_conjugation, e₂.conjugation_conjugation]

/-- Weak containment is preserved under passing to finite-basis conjugate representations. -/
theorem weaklyContained_conjugate {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (h : WeaklyContained π σ) :
    WeaklyContained (OrthonormalBasis.conjugate e₁ π) (OrthonormalBasis.conjugate e₂ σ) := by
  rw [weaklyContained_iff] at h ⊢
  intro η K hK ε hε
  obtain ⟨n, ζ, hζ⟩ := h (e₁.conjugation η) K hK ε hε
  refine ⟨n, fun i ↦ e₂.conjugation (ζ i), fun g hg ↦ ?_⟩
  have hL : diagMatrixCoeff (OrthonormalBasis.conjugate e₁ π) η g =
      starRingEnd ℂ (diagMatrixCoeff π (e₁.conjugation η) g) :=
    diagMatrixCoeff_conjRep_apply e₁ π η g
  have hR : (∑ i : Fin n, diagMatrixCoeff (OrthonormalBasis.conjugate e₂ σ)
      (e₂.conjugation (ζ i)) g) =
      starRingEnd ℂ (∑ i : Fin n, diagMatrixCoeff σ (ζ i) g) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ diagMatrixCoeff_conjRep e₂ σ (ζ i) g
  rw [hL, hR, ← map_sub, Complex.norm_conj]
  exact hζ g hg

end ConjugateRepresentation

/-! ### Bundled preorder and closure summary -/

section PreorderSummary

/-- Preorder, direct-sum, tensor-product, and contragredient functoriality: weak containment
`WeaklyContained` on a topological group $G$ is reflexive and transitive, invariant under unitary
equivalence on both sides, passes to subrepresentations, and is monotone under Hilbert direct
sums, internal and external Hilbert tensor products, and finite-dimensional conjugate
representations. -/
theorem weaklyContained_preorder_directSum_tensor
    {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (∀ {H : Type u₂} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (π : ContRepresentation ℂ G H), WeaklyContained π π) ∧
    (∀ {H₁ : Type u₂} {H₂ : Type u₃} {H₃ : Type u₄}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
        {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
        {τ : ContRepresentation ℂ G H₃},
        WeaklyContained π σ → WeaklyContained σ τ → WeaklyContained π τ) ∧
    (∀ {H₁ : Type u₂} {H₂ : Type u₃} {H₃ : Type u₄}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
        {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
        {σ : ContRepresentation ℂ G H₃},
        IsUnitarilyEquivRep π₁ π₂ → (WeaklyContained π₁ σ ↔ WeaklyContained π₂ σ)) ∧
    (∀ {H₁ : Type u₂} {H₂ : Type u₃} {H₃ : Type u₄}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
        {π : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
        {σ₂ : ContRepresentation ℂ G H₃},
        IsUnitarilyEquivRep σ₁ σ₂ → (WeaklyContained π σ₁ ↔ WeaklyContained π σ₂)) ∧
    (∀ {H : Type u₂} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (π : ContRepresentation ℂ G H) (W : Submodule ℂ H)
        (hW : ∀ g, ∀ v ∈ W, π g v ∈ W),
        WeaklyContained (ContRepresentation.subrepresentation π W hW) π) ∧
    (∀ {ι : Type u₂} {H₁ : ι → Type u₃} {H₂ : ι → Type u₄}
        [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
        [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace ℂ (H₂ i)]
        (π : ∀ i, ContRepresentation ℂ G (H₁ i)) (hπ : ∀ i, (π i).IsUnitary)
        (σ : ∀ i, ContRepresentation ℂ G (H₂ i)) (hσ : ∀ i, (σ i).IsUnitary),
        (∀ i, WeaklyContained (π i) (σ i)) →
          WeaklyContained (ContRepresentation.hilbertSum π hπ)
            (ContRepresentation.hilbertSum σ hσ)) ∧
    (∀ {H₁ : Type u₂} {H₂ : Type u₃} {H₃ : Type u₄} {H₄ : Type u₅}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
        [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]
        {π₁ : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
        {π₂ : ContRepresentation ℂ G H₃} {σ₂ : ContRepresentation ℂ G H₄},
        π₁.IsUnitary → σ₁.IsUnitary → π₂.IsUnitary → σ₂.IsUnitary →
        WeaklyContained π₁ σ₁ → WeaklyContained π₂ σ₂ →
          WeaklyContained (tensorRep π₁ π₂) (tensorRep σ₁ σ₂)) ∧
    (∀ {G₂ : Type u₆} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
        {H₁ : Type u₂} {H₂ : Type u₃} {H₃ : Type u₄} {H₄ : Type u₅}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
        [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]
        {π₁ : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
        {π₂ : ContRepresentation ℂ G₂ H₃} {σ₂ : ContRepresentation ℂ G₂ H₄},
        π₁.IsUnitary → σ₁.IsUnitary → π₂.IsUnitary → σ₂.IsUnitary →
        WeaklyContained π₁ σ₁ → WeaklyContained π₂ σ₂ →
          WeaklyContained (outerTensorRep π₁ π₂) (outerTensorRep σ₁ σ₂)) ∧
    (∀ {ι₁ : Type u₂} {ι₂ : Type u₃} [Fintype ι₁] [Fintype ι₂]
        {H₁ : Type u₄} {H₂ : Type u₅}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
        {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂},
        WeaklyContained π σ →
          WeaklyContained (OrthonormalBasis.conjugate e₁ π)
            (OrthonormalBasis.conjugate e₂ σ)) :=
  ⟨fun π ↦ WeaklyContained.refl π,
   fun h₁ h₂ ↦ h₁.trans h₂,
   fun h ↦ IsUnitarilyEquivRep.weaklyContained_left_iff h,
   fun h ↦ IsUnitarilyEquivRep.weaklyContained_right_iff h,
   fun π W hW ↦ weaklyContained_subrepresentation π W hW,
   fun π hπ σ hσ h ↦ weaklyContained_hilbertSum_mono π hπ σ hσ h,
   fun hπ₁ hσ₁ hπ₂ hσ₂ h₁ h₂ ↦ weaklyContained_tensorRep hπ₁ hσ₁ hπ₂ hσ₂ h₁ h₂,
   fun hπ₁ hσ₁ hπ₂ hσ₂ h₁ h₂ ↦ weaklyContained_outerTensorRep hπ₁ hσ₁ hπ₂ hσ₂ h₁ h₂,
   fun {ι₁ ι₂} [Fintype ι₁] [Fintype ι₂] {H₁ H₂}
     [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
     [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
     e₁ e₂ {_ _} h ↦ weaklyContained_conjugate e₁ e₂ h⟩

end PreorderSummary

/-! ### Convex combinations and infinite amplification -/

section ConvexComboAndInfAmplification

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Characterization of weak containment $\pi \prec \sigma$ via compact-uniform approximation of
normalized diagonal matrix coefficients by finite convex combinations of normalized diagonal matrix
coefficients of $\sigma$. -/
theorem weaklyContained_iff_convexCombo
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) :
    WeaklyContained π σ ↔
      ∀ (ξ : H₁), ‖ξ‖ = 1 → ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (c : Fin n → ℝ) (η : Fin n → H₂),
          (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ (∀ i, ‖η i‖ = 1) ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - ∑ i, c i • diagMatrixCoeff σ (η i) g‖ < ε := by
  classical
  constructor
  -- Step 1: Forward direction — rescale a tight approximation on `{1} ∪ K`
  · intro h ξ hξ K hK ε hε
    rw [weaklyContained_iff] at h
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / 4 := min_le_right _ _
    obtain ⟨n, η, hη⟩ := h ξ (insert 1 K) (hK.insert 1) δ hδ
    let S : ℝ := ∑ i : Fin n, ‖η i‖ ^ 2
    have h_at_one : |1 - S| < δ := by
      have h1 := hη 1 (Set.mem_insert 1 K)
      have hLHS : diagMatrixCoeff π ξ 1 = (1 : ℂ) := by
        rw [diagMatrixCoeff_one, hξ, one_pow, Complex.ofReal_one]
      have hRHS : (∑ i : Fin n, diagMatrixCoeff σ (η i) 1) = (S : ℂ) := by
        simp only [diagMatrixCoeff_one, S]
        exact (Complex.ofReal_sum Finset.univ fun i : Fin n ↦ ‖η i‖ ^ 2).symm
      rw [hLHS, hRHS, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h1
      exact h1
    have hS_gt : 1 / 2 < S := by
      have hlt := (abs_lt.mp h_at_one).2
      linarith
    have hS_pos : 0 < S := by linarith
    -- Step 2: Filter nonzero vectors and normalize to form convex weights and unit vectors
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η i ≠ 0
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    let c : Fin s.card → ℝ := fun j ↦ ‖η (e j).1‖ ^ 2 / S
    let u : Fin s.card → H₂ := fun j ↦ (‖η (e j).1‖⁻¹ : ℂ) • η (e j).1
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg (sq_nonneg _) hS_pos.le
    have hsum_s : (∑ i ∈ s, ‖η i‖ ^ 2) = S := by
      refine Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ η i ≠ 0) Finset.univ) ?_
      intro i _ hi
      have h0 : η i = 0 := by simpa [s] using hi
      simp [h0]
    have hc_sum : ∑ j, c j = 1 := by
      calc ∑ j : Fin s.card, c j
          = (∑ j : Fin s.card, ‖η (e j).1‖ ^ 2) / S := by
            simp only [c, ← Finset.sum_div]
        _ = (∑ x : s, ‖η x.1‖ ^ 2) / S := by
            congr 1
            exact Fintype.sum_equiv e (fun j ↦ ‖η (e j).1‖ ^ 2) (fun x ↦ ‖η x.1‖ ^ 2)
              fun _ ↦ rfl
        _ = (∑ i ∈ s, ‖η i‖ ^ 2) / S := by
            congr 1
            exact Finset.sum_coe_sort s (fun i ↦ ‖η i‖ ^ 2)
        _ = 1 := by rw [hsum_s, div_self hS_pos.ne']
    have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ by
      have hne : η (e j).1 ≠ 0 := (Finset.mem_filter.mp (e j).2).2
      have hnpos : ‖η (e j).1‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hnpos]
    -- Step 3: Bound the renormalized approximation error uniformly on `K`
    refine ⟨s.card, c, u, hc_nonneg, hc_sum, hu_norm, fun g hg ↦ ?_⟩
    have hsum_u : (∑ j : Fin s.card, c j • diagMatrixCoeff σ (u j) g) =
        ((S⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, diagMatrixCoeff σ (η i) g := by
      have hterm : ∀ j : Fin s.card, c j • diagMatrixCoeff σ (u j) g =
          ((S⁻¹ : ℝ) : ℂ) * diagMatrixCoeff σ (η (e j).1) g := fun j ↦ by
        have hne : η (e j).1 ≠ 0 := (Finset.mem_filter.mp (e j).2).2
        have hnpos : ‖η (e j).1‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        rw [Complex.real_smul, diagMatrixCoeff_smul]
        have hinv : ‖(‖η (e j).1‖⁻¹ : ℂ)‖ ^ 2 = (‖η (e j).1‖ ^ 2)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_pow]
        rw [hinv]
        dsimp [c]
        push_cast
        have hnsq : ((‖η (e j).1‖ : ℂ) ^ 2) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 hnpos
        field_simp [hnsq]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      calc ∑ j : Fin s.card, diagMatrixCoeff σ (η (e j).1) g
          = ∑ x : s, diagMatrixCoeff σ (η x.1) g :=
            Fintype.sum_equiv e (fun j ↦ diagMatrixCoeff σ (η (e j).1) g)
              (fun x ↦ diagMatrixCoeff σ (η x.1) g) fun _ ↦ rfl
        _ = ∑ i ∈ s, diagMatrixCoeff σ (η i) g :=
            Finset.sum_coe_sort s (fun i ↦ diagMatrixCoeff σ (η i) g)
        _ = ∑ i : Fin n, diagMatrixCoeff σ (η i) g := by
            refine Finset.sum_subset
              (Finset.filter_subset (fun i : Fin n ↦ η i ≠ 0) Finset.univ) fun i _ hi ↦ ?_
            have h0 : η i = 0 := by simpa [s] using hi
            simp [h0, diagMatrixCoeff_zero]
    rw [hsum_u]
    have hsplit : diagMatrixCoeff π ξ g -
        ((S⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, diagMatrixCoeff σ (η i) g =
        ((1 - S⁻¹ : ℝ) : ℂ) * diagMatrixCoeff π ξ g +
          ((S⁻¹ : ℝ) : ℂ) * (diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g) := by
      push_cast; ring
    rw [hsplit]
    have hφ_le : ‖diagMatrixCoeff π ξ g‖ ≤ 1 := by
      simpa [hξ] using norm_diagMatrixCoeff_le hπ ξ g
    have hdiff_lt : ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < δ :=
      hη g (Set.mem_insert_of_mem 1 hg)
    have h1_bound : ‖((1 - S⁻¹ : ℝ) : ℂ) * diagMatrixCoeff π ξ g‖ ≤ |1 - S| / S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |1 - S⁻¹| = |1 - S| / S := by
        rw [show 1 - S⁻¹ = (S - 1) / S by field_simp [hS_pos.ne'], abs_div,
          abs_of_pos hS_pos, abs_sub_comm]
      rw [habs]
      calc (|1 - S| / S) * ‖diagMatrixCoeff π ξ g‖ ≤ (|1 - S| / S) * 1 := by
            gcongr
        _ = |1 - S| / S := mul_one _
    have h2_bound : ‖((S⁻¹ : ℝ) : ℂ) *
        (diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g)‖ < δ / S := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le),
        inv_mul_eq_div]
      exact div_lt_div_of_pos_right hdiff_lt hS_pos
    have hsum_lt : |1 - S| / S + δ / S < 2 * δ / S := by
      have h1_lt : |1 - S| / S < δ / S := div_lt_div_of_pos_right h_at_one hS_pos
      rw [show 2 * δ / S = δ / S + δ / S by ring]
      linarith
    have h4_le : 2 * δ / S < 4 * δ := by
      rw [div_lt_iff₀ hS_pos]
      nlinarith
    calc ‖((1 - S⁻¹ : ℝ) : ℂ) * diagMatrixCoeff π ξ g +
            ((S⁻¹ : ℝ) : ℂ) *
              (diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g)‖
        ≤ ‖((1 - S⁻¹ : ℝ) : ℂ) * diagMatrixCoeff π ξ g‖ +
            ‖((S⁻¹ : ℝ) : ℂ) *
              (diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g)‖ :=
          norm_add_le _ _
      _ < |1 - S| / S + δ / S := add_lt_add_of_le_of_lt h1_bound h2_bound
      _ < 2 * δ / S := hsum_lt
      _ < 4 * δ := h4_le
      _ ≤ ε := by linarith
  -- Step 4: Converse direction — normalize nonzero `ξ` and absorb convex weights into norms
  · intro h
    rw [weaklyContained_iff]
    intro ξ K hK ε hε
    by_cases hξ0 : ξ = 0
    · exact ⟨0, Fin.elim0, fun g _ ↦ by
        simpa [hξ0, diagMatrixCoeff_zero] using hε⟩
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      let ξ₀ : H₁ := (‖ξ‖⁻¹ : ℂ) • ξ
      have hξ₀ : ‖ξ₀‖ = 1 := by
        dsimp [ξ₀]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨n, c, η, hc_nonneg, _, _, happrox⟩ :=
        h ξ₀ hξ₀ K hK (ε / ‖ξ‖ ^ 2) (by positivity)
      let ζ : Fin n → H₂ := fun i ↦ ((‖ξ‖ * Real.sqrt (c i) : ℝ) : ℂ) • η i
      refine ⟨n, ζ, fun g hg ↦ ?_⟩
      have hξ_eq : ξ = (‖ξ‖ : ℂ) • ξ₀ := by
        simp only [ξ₀, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, one_smul]
      have hL : diagMatrixCoeff π ξ g = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * diagMatrixCoeff π ξ₀ g := by
        conv_lhs => rw [hξ_eq]
        rw [diagMatrixCoeff_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
      have hR : (∑ i : Fin n, diagMatrixCoeff σ (ζ i) g) =
          ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ∑ i : Fin n, c i • diagMatrixCoeff σ (η i) g := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.real_smul, show ζ i = ((‖ξ‖ * Real.sqrt (c i) : ℝ) : ℂ) • η i from rfl,
          diagMatrixCoeff_smul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hnorm_pos.le (Real.sqrt_nonneg _)),
          mul_pow, Real.sq_sqrt (hc_nonneg i)]
        push_cast; ring
      rw [hL, hR, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖ξ‖ ^ 2 * ‖diagMatrixCoeff π ξ₀ g - ∑ i : Fin n, c i • diagMatrixCoeff σ (η i) g‖
          < ‖ξ‖ ^ 2 * (ε / ‖ξ‖ ^ 2) := by gcongr; exact happrox g hg
        _ = ε := by field_simp [hnorm_pos.ne']

omit [TopologicalSpace G] in
/-- Diagonal matrix coefficient of a Hilbert direct sum on a finite sum of orthogonal coordinate
vectors splits as the sum of the component diagonal matrix coefficients. -/
theorem diagMatrixCoeff_hilbertSum_sum_single {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (s : Finset ι) (v : ∀ i, H i) (g : G) :
    diagMatrixCoeff (ContRepresentation.hilbertSum π hπ)
        (∑ i ∈ s, lp.single 2 i (v i)) g =
      ∑ i ∈ s, diagMatrixCoeff (π i) (v i) g := by
  simp only [diagMatrixCoeff_apply, map_sum, ContRepresentation.hilbertSum_apply_single,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · simpa only [diagMatrixCoeff_apply, ContRepresentation.hilbertSum_apply_single] using
      diagMatrixCoeff_hilbertSum_single π hπ i (v i) g
  · intro j _ hji
    rw [lp.inner_eq_tsum]
    convert tsum_zero (α := ℂ) (β := ι) using 1
    congr 1; funext k
    simp only [lp.single_apply]
    by_cases hki : k = i
    · subst hki; rw [Pi.single_eq_of_ne hji.symm, inner_zero_left]
    · rw [Pi.single_eq_of_ne hki, inner_zero_right]
  · intro hni; exact (hni hi).elim

omit [TopologicalSpace G] in
/-- Countable infinite amplification $\infty \cdot \sigma := \bigoplus_{n \in \mathbb{N}} \sigma$
of a unitary representation $\sigma$, acting on $\ell^2(\mathbb{N}, H)$. -/
noncomputable def infAmplification {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary) :
    ContRepresentation ℂ G (lp (fun _ : ℕ ↦ H) 2) :=
  ContRepresentation.hilbertSum (fun _ : ℕ ↦ σ) (fun _ ↦ hσ)

omit [TopologicalSpace G] in
/-- Definitional unfolding of `infAmplification`. -/
theorem infAmplification_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary) :
    infAmplification σ hσ = ContRepresentation.hilbertSum (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) := by
  rfl

omit [TopologicalSpace G] in
/-- Coordinate evaluation of `infAmplification σ hσ`. -/
@[simp, grind =]
theorem infAmplification_apply_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary)
    (g : G) (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    infAmplification σ hσ g x n = σ g (x n) := by
  rw [infAmplification_def, ContRepresentation.hilbertSum_apply_apply]

omit [TopologicalSpace G] in
/-- Action of `infAmplification σ hσ` on a single-coordinate `lp` vector. -/
@[simp, grind =]
theorem infAmplification_apply_single {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary) (g : G) (n : ℕ) (v : H) :
    infAmplification σ hσ g (lp.single 2 n v) = lp.single 2 n (σ g v) := by
  rw [infAmplification_def, ContRepresentation.hilbertSum_apply_single]

omit [TopologicalSpace G] in
/-- The countable infinite amplification of a unitary representation is unitary. -/
theorem isUnitary_infAmplification {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary) :
    (infAmplification σ hσ).IsUnitary :=
  ContRepresentation.isUnitary_hilbertSum _ _

/-- The countable infinite amplification of a strongly continuous unitary representation is
strongly continuous. -/
theorem isStronglyContinuousRep_infAmplification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : ContRepresentation ℂ G H} (hσ : σ.IsUnitary) (hc : IsStronglyContinuousRep σ) :
    IsStronglyContinuousRep (infAmplification σ hσ) :=
  isStronglyContinuousRep_hilbertSum (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) (fun _ ↦ hc)

omit [TopologicalSpace G] in
/-- Diagonal matrix coefficient of `infAmplification σ hσ` on a single-coordinate vector equals
the original diagonal matrix coefficient. -/
@[simp, grind =]
theorem diagMatrixCoeff_infAmplification_single {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary)
    (n : ℕ) (v : H) (g : G) :
    diagMatrixCoeff (infAmplification σ hσ) (lp.single 2 n v) g = diagMatrixCoeff σ v g := by
  rw [infAmplification_def, diagMatrixCoeff_hilbertSum_single]

omit [TopologicalSpace G] in
/-- Diagonal matrix coefficient of `infAmplification σ hσ` on a finite sum of distinct
coordinate vectors splits as the finite sum of diagonal matrix coefficients of `σ`. -/
theorem diagMatrixCoeff_infAmplification_fin_sum_single {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : ContRepresentation ℂ G H) (hσ : σ.IsUnitary)
    {n : ℕ} (v : Fin n → H) (g : G) :
    diagMatrixCoeff (infAmplification σ hσ)
        (∑ i : Fin n, lp.single 2 (i : ℕ) (v i)) g =
      ∑ i : Fin n, diagMatrixCoeff σ (v i) g := by
  let w : ℕ → H := fun k ↦ if hk : k < n then v ⟨k, hk⟩ else 0
  have hL : (∑ i : Fin n, lp.single 2 (i : ℕ) (v i)) =
      ∑ k ∈ Finset.range n, lp.single 2 k (w k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ lp.single 2 k (w k)) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, i.isLt]
  have hR : (∑ i : Fin n, diagMatrixCoeff σ (v i) g) =
      ∑ k ∈ Finset.range n, diagMatrixCoeff σ (w k) g := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ diagMatrixCoeff σ (w k) g) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, i.isLt]
  rw [hL, hR, infAmplification_def]
  exact diagMatrixCoeff_hilbertSum_sum_single (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) (Finset.range n) w g

/-- Weak containment in the countable infinite amplification `infAmplification σ hσ` is equivalent
to weak containment in `σ`. -/
theorem weaklyContained_infAmplification_iff
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) (hσ : σ.IsUnitary) :
    WeaklyContained π (infAmplification σ hσ) ↔ WeaklyContained π σ := by
  rw [infAmplification_def]
  constructor
  · intro h
    have hinf : WeaklyContained (ContRepresentation.hilbertSum (fun _ : ℕ ↦ σ) (fun _ ↦ hσ)) σ :=
      weaklyContained_hilbertSum_left (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) σ fun _ ↦
        WeaklyContained.refl σ
    exact h.trans hinf
  · intro h
    exact h.trans (weaklyContained_hilbertSum_of_mem (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) 0)

/-- Characterization of weak containment `π ≺ σ` via compact-uniform approximation of diagonal
matrix coefficients of `π` by a single diagonal matrix coefficient of `infAmplification σ hσ`. -/
theorem weaklyContained_iff_single_infAmplification
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) (hσ : σ.IsUnitary) :
    WeaklyContained π σ ↔
      ∀ (ξ : H₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ η : lp (fun _ : ℕ ↦ H₂) 2, ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) η g‖ < ε := by
  constructor
  · intro h
    rw [weaklyContained_iff] at h
    intro ξ K hK ε hε
    obtain ⟨n, v, hv⟩ := h ξ K hK ε hε
    refine ⟨∑ i : Fin n, lp.single 2 (i : ℕ) (v i), fun g hg ↦ ?_⟩
    rw [diagMatrixCoeff_infAmplification_fin_sum_single]
    exact hv g hg
  · intro hsingle
    refine (weaklyContained_infAmplification_iff π σ hσ).mp ?_
    rw [weaklyContained_iff]
    intro ξ K hK ε hε
    obtain ⟨η, hη⟩ := hsingle ξ K hK ε hε
    exact ⟨1, fun _ ↦ η, fun g hg ↦ by simpa using hη g hg⟩

/-- Cyclic compact-uniform characterization of weak containment: for a cyclic unitary
representation $(\pi, \xi)$ with $\|\xi\| = 1$ of a topological group $G$, weak containment
$\pi \prec \sigma$ is equivalent to compact-uniform approximation of $\varphi_{\pi,\xi}$ by
(i) finite sums of diagonal matrix coefficients of $\sigma$,
(ii) finite convex combinations of normalized diagonal matrix coefficients of $\sigma$, and
(iii) single normalized diagonal matrix coefficients of the infinite amplification
$\infty \cdot \sigma$. -/
theorem weaklyContained_cyclic_compactUniform_iff [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (ξ : H₁) (hξ : ‖ξ‖ = 1)
    (hcyc : (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure = ⊤) :
    (WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε) ∧
    (WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → H₂),
          (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ (∀ i, ‖u i‖ = 1) ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - ∑ i, c i • diagMatrixCoeff σ (u i) g‖ < ε) ∧
    (WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (w : lp (fun _ : ℕ ↦ H₂) 2), ‖w‖ = 1 ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) w g‖ < ε) := by
  -- Step 1: Cyclic finite-sum reduction from `weaklyContained_cyclic_iff`
  have h1 : WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε :=
    weaklyContained_cyclic_iff hπ hσ ξ hcyc
  -- Step 2: Embed convex combinations into normalized single vectors of `infAmplification`
  have h23 :
      (∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → H₂),
          (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ (∀ i, ‖u i‖ = 1) ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - ∑ i, c i • diagMatrixCoeff σ (u i) g‖ < ε) →
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (w : lp (fun _ : ℕ ↦ H₂) 2), ‖w‖ = 1 ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) w g‖ < ε := by
    intro hconv K hK ε hε
    obtain ⟨n, c, u, hc_nonneg, hc_sum, hu_norm, hu_approx⟩ := hconv K hK ε hε
    let w : lp (fun _ : ℕ ↦ H₂) 2 :=
      ∑ i : Fin n, lp.single 2 (i : ℕ) ((Real.sqrt (c i) : ℂ) • u i)
    have hw_diag : ∀ g : G, diagMatrixCoeff (infAmplification σ hσ) w g =
        ∑ i : Fin n, c i • diagMatrixCoeff σ (u i) g := fun g ↦ by
      rw [show w = ∑ i : Fin n, lp.single 2 (i : ℕ) ((Real.sqrt (c i) : ℂ) • u i) from rfl,
        diagMatrixCoeff_infAmplification_fin_sum_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.real_smul, diagMatrixCoeff_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hc_nonneg i)]
    have hw_norm : ‖w‖ = 1 := by
      have h1_eq : ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← diagMatrixCoeff_one (infAmplification σ hσ) w, hw_diag 1]
        simp only [diagMatrixCoeff_one, hu_norm, one_pow, Complex.ofReal_one, Complex.real_smul,
          mul_one]
        exact_mod_cast hc_sum
      have hsq : ‖w‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1_eq
      nlinarith [norm_nonneg w]
    exact ⟨w, hw_norm, fun g hg ↦ by simpa only [hw_diag g] using hu_approx g hg⟩
  -- Step 3: Truncate `ℓ²` vectors to finite coordinate sums of `σ`-coefficients
  have h31 :
      (∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (w : lp (fun _ : ℕ ↦ H₂) 2), ‖w‖ = 1 ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) w g‖ < ε) →
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε := by
    intro hsingle K hK ε hε
    obtain ⟨w, _, hw⟩ := hsingle K hK (ε / 2) (by positivity)
    obtain ⟨s, hs⟩ := exists_finset_hilbertSum_diag_sub_lt (fun _ : ℕ ↦ σ) (fun _ ↦ hσ) w
      (ε := ε / 2) (by positivity)
    let e : s ≃ Fin s.card := Finset.equivFin s
    refine ⟨s.card, fun i ↦ w (e.symm i).1, fun g hg ↦ ?_⟩
    have hsum_eq : (∑ i : Fin s.card, diagMatrixCoeff σ (w (e.symm i).1) g) =
        ∑ k ∈ s, diagMatrixCoeff σ (w k) g := by
      calc ∑ i : Fin s.card, diagMatrixCoeff σ (w (e.symm i).1) g
          = ∑ x : s, diagMatrixCoeff σ (w x.1) g :=
            (Fintype.sum_equiv e (fun x ↦ diagMatrixCoeff σ (w x.1) g)
              (fun i ↦ diagMatrixCoeff σ (w (e.symm i).1) g) fun x ↦ by
                rw [e.symm_apply_apply]).symm
        _ = ∑ k ∈ s, diagMatrixCoeff σ (w k) g :=
            Finset.sum_coe_sort s (fun k ↦ diagMatrixCoeff σ (w k) g)
    rw [hsum_eq]
    have h1w := hw g hg
    have h2w : ‖diagMatrixCoeff (infAmplification σ hσ) w g -
        ∑ k ∈ s, diagMatrixCoeff σ (w k) g‖ < ε / 2 := hs g
    have htri := norm_add_le
      (diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) w g)
      (diagMatrixCoeff (infAmplification σ hσ) w g - ∑ k ∈ s, diagMatrixCoeff σ (w k) g)
    rw [sub_add_sub_cancel] at htri
    linarith
  -- Step 4: Assemble the cycle of equivalences via `weaklyContained_iff_convexCombo`
  have h02 : WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → H₂),
          (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ (∀ i, ‖u i‖ = 1) ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - ∑ i, c i • diagMatrixCoeff σ (u i) g‖ < ε :=
    ⟨fun h ↦ (weaklyContained_iff_convexCombo hπ).mp h ξ hξ,
      fun hconv ↦ h1.mpr (h31 (h23 hconv))⟩
  have h03 : WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (w : lp (fun _ : ℕ ↦ H₂) 2), ‖w‖ = 1 ∧
          ∀ g ∈ K, ‖diagMatrixCoeff π ξ g - diagMatrixCoeff (infAmplification σ hσ) w g‖ < ε :=
    ⟨fun h ↦ h23 (h02.mp h), fun hsingle ↦ h1.mpr (h31 hsingle)⟩
  exact ⟨h1, h02, h03⟩

end ConvexComboAndInfAmplification

/-! ### Non-vacuity and negative sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness over arbitrary topological groups: the trivial representation is weakly
contained in itself, in its subrepresentation on `⊤`, in its infinite amplification, and under
outer tensor products and basis conjugation. -/
private theorem weaklyContained_trivial_self_and_ops_witness
    (G G₂ : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] :
    let triv := ContRepresentation.trivial ℂ G ℂ
    let triv₂ := ContRepresentation.trivial ℂ G₂ ℂ
    let e : OrthonormalBasis Unit ℂ ℂ := OrthonormalBasis.singleton Unit ℂ
    WeaklyContained triv triv ∧
      WeaklyContained (ContRepresentation.subrepresentation triv ⊤ fun _ _ _ ↦ trivial) triv ∧
      WeaklyContained (outerTensorRep triv triv₂) (outerTensorRep triv triv₂) ∧
      WeaklyContained (conjRep e triv) (conjRep e triv) ∧
      WeaklyContained triv (infAmplification triv ContRepresentation.isUnitary_trivial) := by
  intro triv triv₂ e
  refine ⟨WeaklyContained.refl triv,
    weaklyContained_subrepresentation triv ⊤ fun _ _ _ ↦ trivial,
    weaklyContained_outerTensorRep ContRepresentation.isUnitary_trivial
      ContRepresentation.isUnitary_trivial ContRepresentation.isUnitary_trivial
      ContRepresentation.isUnitary_trivial (WeaklyContained.refl triv) (WeaklyContained.refl triv₂),
    weaklyContained_conjugate e e (WeaklyContained.refl triv),
    (weaklyContained_infAmplification_iff triv triv ContRepresentation.isUnitary_trivial).mpr
      (WeaklyContained.refl triv)⟩

/-- Positive and negative sharpness witness on $G = \mathbb{Z}/2\mathbb{Z}$: both the trivial
character and the nontrivial sign character $\chi$ are weakly contained in $\chi \oplus 1$, while
neither is weakly contained in the other. -/
private theorem weaklyContained_zmodTwo_signChar_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    ∃ (signChar : ContRepresentation ℂ G ℂ) (hsign : signChar.IsUnitary),
      (∀ g : G, signChar g 1 = χ g) ∧
      WeaklyContained (ContRepresentation.trivial ℂ G ℂ)
        (ContRepresentation.hilbertSum
          (fun b : Bool ↦ if b then signChar else ContRepresentation.trivial ℂ G ℂ)
          (fun b ↦ by cases b <;> [exact ContRepresentation.isUnitary_trivial; exact hsign])) ∧
      WeaklyContained signChar
        (ContRepresentation.hilbertSum
          (fun b : Bool ↦ if b then signChar else ContRepresentation.trivial ℂ G ℂ)
          (fun b ↦ by cases b <;> [exact ContRepresentation.isUnitary_trivial; exact hsign])) ∧
      ¬ WeaklyContained signChar (ContRepresentation.trivial ℂ G ℂ) ∧
      ¬ WeaklyContained (ContRepresentation.trivial ℂ G ℂ) signChar := by
  intro G _ χ
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by dsimp [χ]; split_ifs <;> simp
  let signChar : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp [χ]
      map_mul' := fun g h ↦ by ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
  have hsign : signChar.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z ↦ by
      change ‖χ g • z‖ = ‖z‖
      rw [norm_smul, hχ_norm, one_mul]
  let fam : Bool → ContRepresentation ℂ G ℂ :=
    fun b ↦ if b then signChar else ContRepresentation.trivial ℂ G ℂ
  have hfam : ∀ b : Bool, (fam b).IsUnitary := fun b ↦ by
    cases b <;> [exact ContRepresentation.isUnitary_trivial; exact hsign]
  have hsign_apply : ∀ g (z : ℂ), signChar g z = χ g * z := fun g z ↦ by
    change (χ g • ContinuousLinearMap.id ℂ ℂ) z = χ g * z
    simp
  refine ⟨signChar, hsign, fun g ↦ by rw [hsign_apply, mul_one], ?_, ?_, ?_, ?_⟩
  · simpa [fam] using weaklyContained_hilbertSum_of_mem fam hfam false
  · simpa [fam] using weaklyContained_hilbertSum_of_mem fam hfam true
  · intro hwc
    rw [weaklyContained_iff] at hwc
    obtain ⟨n, η, hη⟩ := hwc (1 : ℂ) Set.univ Set.finite_univ.isCompact (1 / 2) (by norm_num)
    let C : ℂ := ∑ i : Fin n, ((‖η i‖ ^ 2 : ℝ) : ℂ)
    have hsum_const : ∀ g : G,
        (∑ i : Fin n, diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (η i) g) = C := fun g ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [diagMatrixCoeff_apply, inner_self_eq_norm_sq_to_K]
    have h0 : ‖(1 : ℂ) - C‖ < 1 / 2 := by
      have h := hη (1 : G) (Set.mem_univ _)
      rw [hsum_const] at h
      have hdiag : diagMatrixCoeff signChar (1 : ℂ) (1 : G) = 1 := by
        rw [diagMatrixCoeff_apply, hsign_apply]
        simp [χ]
      rwa [hdiag] at h
    have h1 : ‖(-1 : ℂ) - C‖ < 1 / 2 := by
      have h := hη (Multiplicative.ofAdd (1 : ZMod 2)) (Set.mem_univ _)
      rw [hsum_const] at h
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hdiag : diagMatrixCoeff signChar (1 : ℂ) (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
        rw [diagMatrixCoeff_apply, hsign_apply]
        simp [χ, h10]
      rwa [hdiag] at h
    have htri := norm_sub_le ((1 : ℂ) - C) ((-1 : ℂ) - C)
    rw [show ((1 : ℂ) - C) - ((-1 : ℂ) - C) = (2 : ℂ) by ring, Complex.norm_ofNat] at htri
    linarith
  · intro hwc
    rw [weaklyContained_iff] at hwc
    obtain ⟨n, η, hη⟩ := hwc (1 : ℂ) Set.univ Set.finite_univ.isCompact (1 / 2) (by norm_num)
    let C : ℂ := ∑ i : Fin n, ((‖η i‖ ^ 2 : ℝ) : ℂ)
    have hdiag_sign : ∀ g (z : ℂ), diagMatrixCoeff signChar z g = χ g * ((‖z‖ ^ 2 : ℝ) : ℂ) :=
      fun g z ↦ by
        rw [diagMatrixCoeff_apply, hsign_apply]
        change ⟪χ g * z, z⟫_ℂ = _
        rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K]
        have hre : ∃ r : ℝ, χ g = (r : ℂ) := by
          dsimp [χ]; split_ifs
          · exact ⟨1, by simp⟩
          · exact ⟨-1, by simp⟩
        rcases hre with ⟨r, hr⟩
        rw [hr, Complex.conj_ofReal]; simp
    have h0 : ‖(1 : ℂ) - C‖ < 1 / 2 := by
      have h := hη (1 : G) (Set.mem_univ _)
      have htriv : diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (1 : ℂ) (1 : G) = 1 := by
        simp [diagMatrixCoeff_apply]
      have hsum : (∑ i : Fin n, diagMatrixCoeff signChar (η i) (1 : G)) = C := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiag_sign]
        simp [χ]
      rwa [htriv, hsum] at h
    have h1 : ‖(1 : ℂ) - (-C)‖ < 1 / 2 := by
      have h := hη (Multiplicative.ofAdd (1 : ZMod 2)) (Set.mem_univ _)
      have htriv : diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (1 : ℂ)
          (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
        simp [diagMatrixCoeff_apply]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hsum : (∑ i : Fin n, diagMatrixCoeff signChar (η i)
          (Multiplicative.ofAdd (1 : ZMod 2))) = -C := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiag_sign]
        simp [χ, h10]
      rwa [htriv, hsum] at h
    have htri := norm_add_le ((1 : ℂ) - C) ((1 : ℂ) - (-C))
    rw [show ((1 : ℂ) - C) + ((1 : ℂ) - (-C)) = (2 : ℂ) by ring, Complex.norm_ofNat] at htri
    linarith

end Witnesses

end PaperLib.RepresentationTheory.FellUnitaryDualTop
