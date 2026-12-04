module

public import PaperLib.Analysis.FrameRetrieval.GroupFrame
public import PaperLib.Analysis.FrameRetrieval.Openness
public import PaperLib.Analysis.FrameRetrieval.ZariskiMeasure

import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Openness, Real-Polynomial Zariski Openness, and Full Measure for Group Frames

Euclidean openness of phase, sign, matrix recovery, and conjugate phase retrieval loci for finite
group representations, real-polynomial Zariski openness and Lebesgue full-measure dichotomies for
group-frame matrix recovery and sign retrieval, and almost-everywhere complex phase retrieval
implied by representation matrix recovery.

Note on Zariski openness: Euclidean openness holds unconditionally for all four retrieval
properties, and real-polynomial Zariski openness (being a finite union of nonvanishing sets of
multivariate real polynomials) holds unconditionally for matrix recovery and sign retrieval. In
contrast, naive real-polynomial Zariski openness fails in general for complex phase retrieval and
conjugate phase retrieval, whose complements are semialgebraic projections.

## Main declarations

- `Representation.isOpen_setOf_doesPhaseRetrieval_groupFrame`
- `Representation.isOpen_setOf_doesSignRetrieval_groupFrame`
- `Representation.isOpen_setOf_doesMatrixRecovery_groupFrame`
- `Representation.isOpen_setOf_doesConjugatePhaseRetrieval_groupFrame`
- `Representation.exists_finset_mvPolynomial_doesMatrixRecovery_groupFrame`
- `Representation.exists_finset_mvPolynomial_doesSignRetrieval_groupFrame`
- `Representation.volume_compl_doesMatrixRecovery_groupFrame_eq_zero_of_nonempty`
- `Representation.empty_or_volume_compl_doesMatrixRecovery_groupFrame_eq_zero`
- `Representation.volume_compl_doesSignRetrieval_groupFrame_eq_zero_of_nonempty`
- `Representation.empty_or_volume_compl_doesSignRetrieval_groupFrame_eq_zero`
- `Representation.RepDoesMatrixRecovery.volume_compl_doesPhaseRetrieval_groupFrame_eq_zero`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open MeasureTheory PaperLib.InnerProductSpace

namespace Representation

open InnerProductSpace

section OpennessAndZariski

variable {G X : Type*} [Group G] [Fintype X] [Finite G]

/-- The set of generating vectors `ψ` whose group frame does phase retrieval over `𝕜` is open. -/
theorem isOpen_setOf_doesPhaseRetrieval_groupFrame {𝕜 : Type*} [RCLike 𝕜]
    (π : Representation 𝕜 G (EuclideanSpace 𝕜 X)) :
    IsOpen {ψ : EuclideanSpace 𝕜 X | DoesPhaseRetrieval 𝕜 (groupFrame π ψ)} :=
  isOpen_setOf_doesPhaseRetrieval.preimage (continuous_pi fun g ↦
    (π g).continuous_of_finiteDimensional)

/-- The set of generating vectors `ψ` whose real group frame does sign retrieval is open. -/
theorem isOpen_setOf_doesSignRetrieval_groupFrame
    (π : Representation ℝ G (EuclideanSpace ℝ X)) :
    IsOpen {ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)} :=
  isOpen_setOf_doesSignRetrieval.preimage (continuous_pi fun g ↦
    (π g).continuous_of_finiteDimensional)

/-- The set of generating vectors `ψ` whose complex group frame does matrix recovery is open. -/
theorem isOpen_setOf_doesMatrixRecovery_groupFrame
    (π : Representation ℂ G (EuclideanSpace ℂ X)) :
    IsOpen {ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)} :=
  isOpen_setOf_doesMatrixRecovery.preimage (continuous_pi fun g ↦
    (π g).continuous_of_finiteDimensional)

/-- The set of real generating vectors `ψ` whose complex group frame does conjugate phase
retrieval is open whenever `π` is real-preserving. -/
theorem isOpen_setOf_doesConjugatePhaseRetrieval_groupFrame
    (π : Representation ℂ G (EuclideanSpace ℂ X)) (hreal : IsRealPreserving π) :
    IsOpen {ψ : EuclideanSpace ℝ X | DoesConjugatePhaseRetrieval (groupFrame π (ofRealVec ψ))} := by
  have hpre : {ψ : EuclideanSpace ℝ X | DoesConjugatePhaseRetrieval (groupFrame π (ofRealVec ψ))} =
      (fun ψ ↦ groupFrame (realRestriction π hreal) ψ) ⁻¹'
        {φ : G → EuclideanSpace ℝ X | DoesConjugatePhaseRetrieval (fun g ↦ ofRealVec (φ g))} := by
    ext ψ; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [groupFrame_realRestriction]
  rw [hpre]
  exact isOpen_setOf_doesConjugatePhaseRetrieval.preimage
    (continuous_pi fun g ↦ (realRestriction π hreal g).continuous_of_finiteDimensional)

private noncomputable def complexGroupCoordPoly [DecidableEq X]
    (π : Representation ℂ G (EuclideanSpace ℂ X)) (p : G × (X ⊕ X)) :
    MvPolynomial (X ⊕ X) ℝ :=
  let M := Matrix.toEuclideanLin.symm (π p.1)
  match p.2 with
  | Sum.inl x => ∑ y : X, (MvPolynomial.C (M x y).re * MvPolynomial.X (Sum.inl y) -
      MvPolynomial.C (M x y).im * MvPolynomial.X (Sum.inr y))
  | Sum.inr x => ∑ y : X, (MvPolynomial.C (M x y).im * MvPolynomial.X (Sum.inl y) +
      MvPolynomial.C (M x y).re * MvPolynomial.X (Sum.inr y))

omit [Finite G] in
private lemma eval_complexGroupCoordPoly [DecidableEq X]
    (π : Representation ℂ G (EuclideanSpace ℂ X)) (ψ : EuclideanSpace ℂ X) (p : G × (X ⊕ X)) :
    MvPolynomial.eval (fun q ↦ Sum.elim (fun x ↦ (ψ x).re) (fun x ↦ (ψ x).im) q)
        (complexGroupCoordPoly π p) =
      Sum.elim (fun x ↦ (π p.1 ψ x).re) (fun x ↦ (π p.1 ψ x).im) p.2 := by
  rcases p with ⟨g, x | x⟩
  · have hψ : π g ψ x = ∑ y : X, Matrix.toEuclideanLin.symm (π g) x y * ψ y := by
      conv_lhs => rw [← Matrix.toEuclideanLin.apply_symm_apply (π g)]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply]
    simp only [complexGroupCoordPoly, map_sum, map_sub, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hψ, Complex.re_sum, Complex.mul_re]
  · have hψ : π g ψ x = ∑ y : X, Matrix.toEuclideanLin.symm (π g) x y * ψ y := by
      conv_lhs => rw [← Matrix.toEuclideanLin.apply_symm_apply (π g)]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply]
    simp only [complexGroupCoordPoly, map_sum, map_add, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hψ, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Real-polynomial Zariski openness of matrix recovery for group frames**: the locus of vectors
`ψ : EuclideanSpace ℂ X` whose group frame `groupFrame π ψ` does matrix recovery is a finite
union of nonvanishing loci of multivariate real polynomials in `(Re ψ, Im ψ)`. -/
theorem exists_finset_mvPolynomial_doesMatrixRecovery_groupFrame
    (π : Representation ℂ G (EuclideanSpace ℂ X)) :
    ∃ S : Finset (MvPolynomial (X ⊕ X) ℝ),
      {ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)} =
        ⋃ P ∈ S, {ψ | MvPolynomial.eval
          (fun p ↦ Sum.elim (fun x ↦ (ψ x).re) (fun x ↦ (ψ x).im) p) P ≠ 0} := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_mvPolynomial_doesMatrixRecovery (X := X) (I := G)
  refine ⟨S₀.image (MvPolynomial.bind₁ (complexGroupCoordPoly π)), ?_⟩
  ext ψ
  have hmem : groupFrame π ψ ∈ {Ψ : G → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ} ↔
      ∃ P ∈ S₀, MvPolynomial.eval
        (fun p ↦ Sum.elim (fun x ↦ (groupFrame π ψ p.1 x).re)
          (fun x ↦ (groupFrame π ψ p.1 x).im) p.2) P ≠ 0 := by rw [hS₀]; simp [Set.mem_iUnion]
  have hev (P : MvPolynomial (G × (X ⊕ X)) ℝ) :
      MvPolynomial.eval (fun p ↦ Sum.elim (fun x ↦ (ψ x).re) (fun x ↦ (ψ x).im) p)
          (MvPolynomial.bind₁ (complexGroupCoordPoly π) P) =
        MvPolynomial.eval (fun p ↦ Sum.elim (fun x ↦ (groupFrame π ψ p.1 x).re)
          (fun x ↦ (groupFrame π ψ p.1 x).im) p.2) P := by
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ _ P) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    simp_rw [show ∀ q, MvPolynomial.eval₂Hom (RingHom.id ℝ)
        (fun p ↦ Sum.elim (fun x ↦ (ψ x).re) (fun x ↦ (ψ x).im) p)
        (complexGroupCoordPoly π q) =
      Sum.elim (fun x ↦ (groupFrame π ψ q.1 x).re)
        (fun x ↦ (groupFrame π ψ q.1 x).im) q.2 from
      fun q ↦ eval_complexGroupCoordPoly π ψ q]; rfl
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_image] at hmem ⊢
  exact ⟨fun h ↦ let ⟨P, hP, hne⟩ := hmem.mp h; ⟨_, ⟨P, hP, rfl⟩, by rwa [hev]⟩,
    fun ⟨_, ⟨P, hP, rfl⟩, hQ⟩ ↦ hmem.mpr ⟨P, hP, by rwa [← hev]⟩⟩

private noncomputable def realGroupCoordPoly [DecidableEq X]
    (π : Representation ℝ G (EuclideanSpace ℝ X)) (p : G × X) : MvPolynomial X ℝ :=
  let M := Matrix.toEuclideanLin.symm (π p.1)
  ∑ y : X, MvPolynomial.C (M p.2 y) * MvPolynomial.X y

omit [Finite G] in
private lemma eval_realGroupCoordPoly [DecidableEq X]
    (π : Representation ℝ G (EuclideanSpace ℝ X)) (ψ : EuclideanSpace ℝ X) (p : G × X) :
    MvPolynomial.eval (fun x ↦ ψ x) (realGroupCoordPoly π p) = π p.1 ψ p.2 := by
  have hψ : π p.1 ψ p.2 = ∑ y : X, Matrix.toEuclideanLin.symm (π p.1) p.2 y * ψ y := by
    conv_lhs => rw [← Matrix.toEuclideanLin.apply_symm_apply (π p.1)]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply]
  simp only [realGroupCoordPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hψ]

/-- **Real-polynomial Zariski openness of sign retrieval for group frames**: the locus of vectors
`ψ : EuclideanSpace ℝ X` whose group frame `groupFrame π ψ` does sign retrieval is a finite union
of nonvanishing loci of multivariate real polynomials. -/
theorem exists_finset_mvPolynomial_doesSignRetrieval_groupFrame
    (π : Representation ℝ G (EuclideanSpace ℝ X)) :
    ∃ S : Finset (MvPolynomial X ℝ),
      {ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)} =
        ⋃ P ∈ S, {ψ | MvPolynomial.eval (fun x ↦ ψ x) P ≠ 0} := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_mvPolynomial_doesSignRetrieval (X := X) (I := G)
  refine ⟨S₀.image (MvPolynomial.bind₁ (realGroupCoordPoly π)), ?_⟩
  ext ψ
  have hmem : groupFrame π ψ ∈ {φ : G → EuclideanSpace ℝ X | DoesSignRetrieval φ} ↔
      ∃ P ∈ S₀, MvPolynomial.eval (fun p : G × X ↦ groupFrame π ψ p.1 p.2) P ≠ 0 := by
    rw [hS₀]; simp [Set.mem_iUnion]
  have hev (P : MvPolynomial (G × X) ℝ) :
      MvPolynomial.eval (fun x ↦ ψ x) (MvPolynomial.bind₁ (realGroupCoordPoly π) P) =
        MvPolynomial.eval (fun p : G × X ↦ groupFrame π ψ p.1 p.2) P := by
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ _ P) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    simp_rw [show ∀ q : G × X, MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun x ↦ ψ x)
        (realGroupCoordPoly π q) = groupFrame π ψ q.1 q.2 from
      fun q ↦ eval_realGroupCoordPoly π ψ q]; rfl
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_image] at hmem ⊢
  exact ⟨fun h ↦ let ⟨P, hP, hne⟩ := hmem.mp h; ⟨_, ⟨P, hP, rfl⟩, by rwa [hev]⟩,
    fun ⟨_, ⟨P, hP, rfl⟩, hQ⟩ ↦ hmem.mpr ⟨P, hP, by rwa [← hev]⟩⟩

private noncomputable def complexVecEquiv : EuclideanSpace ℂ X ≃ᵐ (X ⊕ X → ℝ) :=
  ((MeasurableEquiv.toLp 2 (X → ℂ)).symm.trans
    (TauCeti.complexToRealEuclidean X).toHomeomorph.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (X ⊕ X → ℝ)).symm

private lemma complexVecEquiv_apply (ψ : EuclideanSpace ℂ X) (p : X ⊕ X) :
    complexVecEquiv ψ p = Sum.elim (fun x ↦ (ψ x).re) (fun x ↦ (ψ x).im) p := by
  rcases p with x | x <;>
    change ((TauCeti.complexToRealEuclidean X) (ψ.ofLp)).ofLp _ = _ <;>
    simp [TauCeti.complexToRealEuclidean_apply]

private lemma measurePreserving_complexVecEquiv :
    MeasurePreserving (complexVecEquiv (X := X)) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (X ⊕ X)).comp
    ((TauCeti.volume_preserving_complexToRealEuclidean (ι := X)).comp
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : X ↦ ℂ)))

private noncomputable def realVecEquiv : EuclideanSpace ℝ X ≃ᵐ (X → ℝ) :=
  (MeasurableEquiv.toLp 2 (X → ℝ)).symm

private lemma measurePreserving_realVecEquiv :
    MeasurePreserving (realVecEquiv (X := X)) volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp X

private lemma volume_compl_eq_zero_of_eq_iUnion_mvPoly {E ι : Type*} [MeasureSpace E] [Fintype ι]
    (e : E ≃ᵐ (ι → ℝ)) (he : MeasurePreserving e volume volume) {U : Set E}
    {S : Finset (MvPolynomial ι ℝ)} (hU : U = ⋃ P ∈ S, {x : E | MvPolynomial.eval (e x) P ≠ 0})
    (hne : U.Nonempty) : volume Uᶜ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; rw [hU] at hx₀
  obtain ⟨P, hPS, hP⟩ := by simpa [Set.mem_iUnion] using hx₀
  refine measure_mono_null (t := e ⁻¹' {y | MvPolynomial.eval y P = 0}) (fun x hx ↦ ?_) (by
    rw [he.measure_preimage_equiv]
    exact MvPolynomial.volume_setOfPred_eval_eq_zero P fun h0 ↦ hP (by simp [h0]))
  rw [Set.mem_compl_iff, hU] at hx
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hx
  exact hx P hPS

/-- If some generating vector `ψ` yields matrix recovery for `π`, then the complement has
Lebesgue measure zero. -/
theorem volume_compl_doesMatrixRecovery_groupFrame_eq_zero_of_nonempty
    (π : Representation ℂ G (EuclideanSpace ℂ X))
    (hne : {ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)}.Nonempty) :
    volume ({ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)}ᶜ) = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_mvPolynomial_doesMatrixRecovery_groupFrame π
  exact volume_compl_eq_zero_of_eq_iUnion_mvPoly complexVecEquiv measurePreserving_complexVecEquiv
    (S := S) (by simp_rw [show ∀ ψ : EuclideanSpace ℂ X, complexVecEquiv ψ = _ from
      fun ψ ↦ funext (complexVecEquiv_apply ψ)]; exact hS) hne

/-- Full-measure dichotomy for group-frame matrix recovery: either no generating vector succeeds,
or the failing set has Lebesgue measure zero. -/
theorem empty_or_volume_compl_doesMatrixRecovery_groupFrame_eq_zero
    (π : Representation ℂ G (EuclideanSpace ℂ X)) :
    {ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)} = ∅ ∨
      volume ({ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)}ᶜ) = 0 :=
  (Set.eq_empty_or_nonempty _).imp_right
    (volume_compl_doesMatrixRecovery_groupFrame_eq_zero_of_nonempty π)

/-- If some generating vector `ψ` yields sign retrieval for `π`, then the complement has
Lebesgue measure zero. -/
theorem volume_compl_doesSignRetrieval_groupFrame_eq_zero_of_nonempty
    (π : Representation ℝ G (EuclideanSpace ℝ X))
    (hne : {ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)}.Nonempty) :
    volume ({ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)}ᶜ) = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_mvPolynomial_doesSignRetrieval_groupFrame π
  exact volume_compl_eq_zero_of_eq_iUnion_mvPoly realVecEquiv measurePreserving_realVecEquiv
    (S := S) (by simp_rw [show ∀ ψ : EuclideanSpace ℝ X, realVecEquiv ψ = fun x ↦ ψ x from
      fun _ ↦ rfl]; exact hS) hne

/-- Full-measure dichotomy for group-frame sign retrieval: either no generating vector succeeds, or
the failing set has Lebesgue measure zero. -/
theorem empty_or_volume_compl_doesSignRetrieval_groupFrame_eq_zero
    (π : Representation ℝ G (EuclideanSpace ℝ X)) :
    {ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)} = ∅ ∨
      volume ({ψ : EuclideanSpace ℝ X | DoesSignRetrieval (groupFrame π ψ)}ᶜ) = 0 :=
  (Set.eq_empty_or_nonempty _).imp_right
    (volume_compl_doesSignRetrieval_groupFrame_eq_zero_of_nonempty π)

/-- Whenever `π` does matrix recovery, almost every generating vector `ψ : EuclideanSpace ℂ X`
generates a complex phase-retrieving group frame. -/
theorem RepDoesMatrixRecovery.volume_compl_doesPhaseRetrieval_groupFrame_eq_zero
    {π : Representation ℂ G (EuclideanSpace ℂ X)} (h : RepDoesMatrixRecovery π) :
    volume {ψ : EuclideanSpace ℂ X | ¬ DoesPhaseRetrieval ℂ (groupFrame π ψ)} = 0 := by
  obtain ⟨ψ₀, hψ₀⟩ := h
  refine measure_mono_null (t := {ψ : EuclideanSpace ℂ X | DoesMatrixRecovery (groupFrame π ψ)}ᶜ)
    (fun ψ (hfail : ¬ DoesPhaseRetrieval ℂ (groupFrame π ψ))
      (hmr : DoesMatrixRecovery (groupFrame π ψ)) ↦ hfail hmr.doesPhaseRetrieval)
    (volume_compl_doesMatrixRecovery_groupFrame_eq_zero_of_nonempty π ⟨ψ₀, hψ₀⟩)

end OpennessAndZariski

end Representation
