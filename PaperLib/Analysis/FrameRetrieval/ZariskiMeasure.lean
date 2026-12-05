module

public import PaperLib.Analysis.FrameRetrieval.Basic
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Real-Polynomial Zariski Openness and Full Lebesgue Measure for Frame Retrieval

Multivariate real-polynomial Zariski characterizations and full-Lebesgue-measure dichotomies for
finite-dimensional complex matrix recovery and real sign retrieval, together with concrete full-
measure witnesses on `(Fin 2 → ℝ)^3` and `(Fin 2 → ℂ)^4`.

## Main declarations

- `InnerProductSpace.exists_finset_mvPolynomial_doesMatrixRecovery`
- `InnerProductSpace.volume_compl_doesMatrixRecovery_eq_zero_of_nonempty`
- `InnerProductSpace.empty_or_volume_compl_doesMatrixRecovery_eq_zero`
- `InnerProductSpace.exists_finset_mvPolynomial_doesSignRetrieval`
- `InnerProductSpace.volume_compl_doesSignRetrieval_eq_zero_of_nonempty`
- `InnerProductSpace.empty_or_volume_compl_doesSignRetrieval_eq_zero`
- `InnerProductSpace.volume_compl_doesSignRetrieval_finTwo_finThree`
- `InnerProductSpace.volume_compl_doesMatrixRecovery_finTwo_finFour`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open MeasureTheory

namespace InnerProductSpace

section ZariskiAndMeasure

variable {X I : Type*}

private noncomputable def realFrameEquiv : (I → EuclideanSpace ℝ X) ≃ᵐ (I × X → ℝ) :=
  ((MeasurableEquiv.piCongrRight fun _ : I ↦ (MeasurableEquiv.toLp 2 (X → ℝ)).symm).trans
    (MeasurableEquiv.piCurry fun (_ : I) (_ : X) ↦ ℝ).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.sigmaEquivProd I X))

private lemma measurePreserving_realFrameEquiv [Fintype X] [Fintype I] :
    MeasurePreserving (realFrameEquiv (X := X) (I := I)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      (Equiv.sigmaEquivProd I X)) volume volume := by
    simpa [volume_pi] using measurePreserving_piCongrLeft
      (fun _ : I × X ↦ (volume : Measure ℝ)) (Equiv.sigmaEquivProd I X)
  exact h1.comp ((TauCeti.measurePreserving_piCurry (fun (_ : I) (_ : X) ↦
    (volume : Measure ℝ))).symm.comp (volume_preserving_pi fun _ : I ↦
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp X))

private noncomputable def complexFrameEquiv [Fintype X] :
    (I → EuclideanSpace ℂ X) ≃ᵐ (I × (X ⊕ X) → ℝ) :=
  ((MeasurableEquiv.piCongrRight fun _ : I ↦ ((MeasurableEquiv.toLp 2 (X → ℂ)).symm.trans
    (TauCeti.complexToRealEuclidean X).toHomeomorph.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (X ⊕ X → ℝ)).symm).trans (MeasurableEquiv.piCurry fun (_ : I)
    (_ : X ⊕ X) ↦ ℝ).symm).trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
    (Equiv.sigmaEquivProd I (X ⊕ X)))

private lemma complexFrameEquiv_apply [Fintype X] (Ψ : I → EuclideanSpace ℂ X) (p : I × (X ⊕ X)) :
    complexFrameEquiv Ψ p = Sum.elim (fun x ↦ (Ψ p.1 x).re) (fun x ↦ (Ψ p.1 x).im) p.2 := by
  rcases p with ⟨i, x | x⟩ <;>
    change ((TauCeti.complexToRealEuclidean X) ((Ψ i).ofLp)).ofLp _ = _ <;>
    simp [TauCeti.complexToRealEuclidean_apply]

private lemma measurePreserving_complexFrameEquiv [Fintype X] [Fintype I] :
    MeasurePreserving (complexFrameEquiv (X := X) (I := I)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      (Equiv.sigmaEquivProd I (X ⊕ X))) volume volume := by
    simpa [volume_pi] using measurePreserving_piCongrLeft
      (fun _ : I × (X ⊕ X) ↦ (volume : Measure ℝ)) (Equiv.sigmaEquivProd I (X ⊕ X))
  exact h1.comp ((TauCeti.measurePreserving_piCurry (fun (_ : I) (_ : X ⊕ X) ↦
    (volume : Measure ℝ))).symm.comp (volume_preserving_pi fun _ : I ↦
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (X ⊕ X)).comp
        ((TauCeti.volume_preserving_complexToRealEuclidean (ι := X)).comp
          (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : X ↦ ℂ)))))

private noncomputable def rePartHom : ℂ →+ ℝ := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩

private noncomputable def imPartHom : ℂ →+ ℝ := ⟨⟨Complex.im, Complex.zero_im⟩, Complex.add_im⟩

private noncomputable def mvPolyComplexPart {ι : Type*} (f : ℂ →+ ℝ) (Q : MvPolynomial ι ℂ) :
    MvPolynomial ι ℝ := ∑ m ∈ Q.support, MvPolynomial.monomial m (f (Q.coeff m))

private lemma mvPoly_eval_complex_ne_zero_iff {ι : Type*} [Finite ι]
    (Q : MvPolynomial ι ℂ) (x : ι → ℝ) : MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q ≠ 0 ↔
      MvPolynomial.eval x (mvPolyComplexPart rePartHom Q) ≠ 0 ∨
      MvPolynomial.eval x (mvPolyComplexPart imPartHom Q) ≠ 0 := by
  have hev (f : ℂ →+ ℝ) (hf : ∀ (a : ℂ) (r : ℝ), f (a * (r : ℂ)) = f a * r) :
      f (MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q) =
        MvPolynomial.eval x (mvPolyComplexPart f Q) := by
    let _ := Fintype.ofFinite ι; rw [MvPolynomial.eval_eq', map_sum]
    simp only [mvPolyComplexPart, map_sum, MvPolynomial.eval_monomial]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show (∏ i : ι, (x i : ℂ) ^ m i) = ((∏ i : ι, x i ^ m i : ℝ) : ℂ) by
        simp [Complex.ofReal_prod], hf, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _
        (fun _ _ ↦ pow_zero _)]
  rw [← hev rePartHom (fun _ _ ↦ by simp [rePartHom, Complex.mul_re]),
    ← hev imPartHom (fun _ _ ↦ by simp [imPartHom, Complex.mul_im])]
  exact (Complex.ext_iff.trans (by simp [rePartHom, imPartHom])).not.trans not_and_or

private lemma volume_compl_eq_zero_of_eq_iUnion_mvPoly {E ι : Type*} [MeasureSpace E] [Fintype ι]
    (e : E ≃ᵐ (ι → ℝ)) (he : MeasurePreserving e volume volume) {U : Set E}
    {S : Finset (MvPolynomial ι ℝ)} (hU : U = ⋃ P ∈ S, {x : E | MvPolynomial.eval (e x) P ≠ 0})
    (hne : U.Nonempty) : volume Uᶜ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; rw [hU] at hx₀
  obtain ⟨P, hPS, hP⟩ := by simpa [Set.mem_iUnion] using hx₀
  refine measure_mono_null (t := e ⁻¹' {y | MvPolynomial.eval y P = 0}) (fun x hx ↦ ?_)
    (by rw [he.measure_preimage_equiv]
        exact MvPolynomial.volume_setOfPred_eval_eq_zero P (fun h0 ↦ hP (by simp [h0])))
  rw [Set.mem_compl_iff, hU] at hx
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hx
  exact hx P hPS

private noncomputable def matrixRecoveryDetPoly [Fintype X] [DecidableEq X] (f : (X × X) ↪ I) :
    MvPolynomial (I × (X ⊕ X)) ℂ := (Matrix.of fun p q : X × X ↦
  (MvPolynomial.X (f q, Sum.inl p.1) + MvPolynomial.C Complex.I * MvPolynomial.X (f q, Sum.inr p.1))
  * (MvPolynomial.X (f q, Sum.inl p.2) -
    MvPolynomial.C Complex.I * MvPolynomial.X (f q, Sum.inr p.2))).det

private lemma outerProdDet_ne_zero_iff_mvPoly [Fintype X] [DecidableEq X] [Finite I]
    (f : (X × X) ↪ I) (Ψ : I → EuclideanSpace ℂ X) :
    ((outerProdMatrix Ψ).submatrix id f).det ≠ 0 ↔
      MvPolynomial.eval (fun p ↦ Sum.elim (fun x ↦ (Ψ p.1 x).re) (fun x ↦ (Ψ p.1 x).im) p.2)
        (mvPolyComplexPart rePartHom (matrixRecoveryDetPoly f)) ≠ 0 ∨
      MvPolynomial.eval (fun p ↦ Sum.elim (fun x ↦ (Ψ p.1 x).re) (fun x ↦ (Ψ p.1 x).im) p.2)
        (mvPolyComplexPart imPartHom (matrixRecoveryDetPoly f)) ≠ 0 := by
  rw [← show MvPolynomial.eval (fun p : I × (X ⊕ X) ↦
      ((Sum.elim (fun x ↦ (Ψ p.1 x).re) (fun x ↦ (Ψ p.1 x).im) p.2 : ℝ) : ℂ))
      (matrixRecoveryDetPoly f) = ((outerProdMatrix Ψ).submatrix id f).det by
    rw [matrixRecoveryDetPoly, RingHom.map_det]; congr 1; ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, outerProdMatrix_apply, map_mul, map_add, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Sum.elim_inl, Sum.elim_inr]
    rw [show ((Ψ (f q) p.1).re : ℂ) + Complex.I * ((Ψ (f q) p.1).im : ℂ) = Ψ (f q) p.1 by
      rw [mul_comm Complex.I]; exact Complex.re_add_im _, show ((Ψ (f q) p.2).re : ℂ) -
      Complex.I * ((Ψ (f q) p.2).im : ℂ) = star (Ψ (f q) p.2) by apply Complex.ext <;> simp]]
  exact mvPoly_eval_complex_ne_zero_iff (matrixRecoveryDetPoly f) _

/-- **Polynomial Zariski openness of matrix recovery**: the set of complex frames doing matrix
recovery is a finite union of nonvanishing loci of real multivariate polynomials. -/
theorem exists_finset_mvPolynomial_doesMatrixRecovery [Fintype X] [Finite I] :
    ∃ S : Finset (MvPolynomial (I × (X ⊕ X)) ℝ),
      {Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ} = ⋃ P ∈ S, {Ψ | MvPolynomial.eval
          (fun p ↦ Sum.elim (fun x ↦ (Ψ p.1 x).re) (fun x ↦ (Ψ p.1 x).im) p.2) P ≠ 0} := by
  let _ := Fintype.ofFinite I
  classical
  refine ⟨Finset.univ.biUnion fun f : (X × X) ↪ I ↦
    {mvPolyComplexPart rePartHom (matrixRecoveryDetPoly f),
      mvPolyComplexPart imPartHom (matrixRecoveryDetPoly f)}, ?_⟩
  ext Ψ; rw [Set.mem_ofPred_eq, doesMatrixRecovery_iff_exists_det_ne_zero]
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨f, hf⟩ ↦ (outerProdDet_ne_zero_iff_mvPoly f Ψ).mp hf |>.elim
    (fun h ↦ ⟨_, ⟨f, Or.inl rfl⟩, h⟩) (fun h ↦ ⟨_, ⟨f, Or.inr rfl⟩, h⟩),
    fun ⟨_, hf, hP⟩ ↦ by rcases hf with ⟨f, rfl | rfl⟩ <;>
      exact ⟨f, (outerProdDet_ne_zero_iff_mvPoly f Ψ).mpr (by tauto)⟩⟩

/-- If some family in `I → EuclideanSpace ℂ X` does matrix recovery, the complement has measure
zero. -/
theorem volume_compl_doesMatrixRecovery_eq_zero_of_nonempty [Fintype X] [Fintype I]
    (hne : {Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ}.Nonempty) :
    volume ({Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ}ᶜ) = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_mvPolynomial_doesMatrixRecovery (X := X) (I := I)
  exact volume_compl_eq_zero_of_eq_iUnion_mvPoly complexFrameEquiv
    measurePreserving_complexFrameEquiv (S := S) (by
      simp_rw [show ∀ Ψ : I → EuclideanSpace ℂ X, complexFrameEquiv Ψ = _ from
        fun Ψ ↦ funext (complexFrameEquiv_apply Ψ)]; exact hS) hne

/-- Full-measure dichotomy for matrix recovery: empty or full Lebesgue measure. -/
theorem empty_or_volume_compl_doesMatrixRecovery_eq_zero [Fintype X] [Fintype I] :
    {Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ} = ∅ ∨
      volume ({Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ}ᶜ) = 0 :=
  (Set.eq_empty_or_nonempty _).imp_right volume_compl_doesMatrixRecovery_eq_zero_of_nonempty

private noncomputable def spanFinsetDetPoly [Fintype X] [DecidableEq X] (T : Finset I) (f : X ↪ T) :
    MvPolynomial (I × X) ℝ := (Matrix.of fun x y : X ↦ MvPolynomial.X ((f y).1, x)).det

/-- **Polynomial Zariski openness of sign retrieval**: the set of real frames doing sign retrieval
is a finite union of nonvanishing loci of multivariate real polynomials. -/
theorem exists_finset_mvPolynomial_doesSignRetrieval [Fintype X] [Finite I] :
    ∃ S : Finset (MvPolynomial (I × X) ℝ), {φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ} =
      ⋃ P ∈ S, {φ | MvPolynomial.eval (fun p ↦ φ p.1 p.2) P ≠ 0} := by
  let _ := Fintype.ofFinite I
  classical
  let F (S : Finset I) := (X ↪ S) ⊕ (X ↪ (Sᶜ : Finset I))
  let polyOf (S : Finset I) : F S → MvPolynomial (I × X) ℝ :=
    Sum.elim (spanFinsetDetPoly S) (spanFinsetDetPoly Sᶜ)
  refine ⟨Finset.univ.image fun c : ∀ S : Finset I, F S ↦ ∏ S : Finset I, polyOf S (c S), ?_⟩
  ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_image,
    Finset.mem_univ, true_and]
  rw [doesSignRetrieval_iff_hasComplementProperty, hasComplementProperty_iff_finset]
  simp only [span_finset_eq_top_iff]
  have hev (T : Finset I) (f : X ↪ T) : MvPolynomial.eval (fun p : I × X ↦ φ p.1 p.2)
      (spanFinsetDetPoly T f) = (spanFinsetSubmatrix T f φ).det := by
    rw [spanFinsetDetPoly, RingHom.map_det]; congr 1; ext x y; simp [spanFinsetSubmatrix_apply]
  simp_rw [show ∀ S : Finset I, ((∃ f : X ↪ S, (spanFinsetSubmatrix S f φ).det ≠ 0) ∨
      (∃ f : X ↪ (Sᶜ : Finset I), (spanFinsetSubmatrix Sᶜ f φ).det ≠ 0)) ↔
      ∃ u : F S, MvPolynomial.eval (fun p ↦ φ p.1 p.2) (polyOf S u) ≠ 0 from fun S ↦
    ⟨by rintro (⟨f, hf⟩ | ⟨f, hf⟩) <;> [exact ⟨Sum.inl f, by simpa [polyOf, hev] using hf⟩;
          exact ⟨Sum.inr f, by simpa [polyOf, hev] using hf⟩],
     by rintro ⟨f | f, hf⟩ <;> [exact Or.inl ⟨f, by simpa [polyOf, hev] using hf⟩;
          exact Or.inr ⟨f, by simpa [polyOf, hev] using hf⟩]⟩]
  exact ⟨fun h ↦ by choose c hc using h; exact ⟨_, ⟨c, rfl⟩, by
    rw [map_prod, Finset.prod_ne_zero_iff]; exact fun S _ ↦ hc S⟩, fun ⟨_, ⟨c, rfl⟩, hP⟩ S ↦
    ⟨c S, (Finset.prod_ne_zero_iff.mp (by simpa [map_prod] using hP)) S (Finset.mem_univ S)⟩⟩

/-- If some family in `I → EuclideanSpace ℝ X` does sign retrieval, the complement has measure 0. -/
theorem volume_compl_doesSignRetrieval_eq_zero_of_nonempty [Fintype X] [Fintype I]
    (hne : {φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ}.Nonempty) :
    volume ({φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ}ᶜ) = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_mvPolynomial_doesSignRetrieval (X := X) (I := I)
  exact volume_compl_eq_zero_of_eq_iUnion_mvPoly realFrameEquiv measurePreserving_realFrameEquiv
    (S := S) (by simp_rw [show ∀ φ : I → EuclideanSpace ℝ X, realFrameEquiv φ = fun p ↦ φ p.1 p.2
      from fun _ ↦ rfl]; exact hS) hne

/-- Full-measure dichotomy for sign retrieval: empty or full Lebesgue measure. -/
theorem empty_or_volume_compl_doesSignRetrieval_eq_zero [Fintype X] [Fintype I] :
    {φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ} = ∅ ∨
      volume ({φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ}ᶜ) = 0 :=
  (Set.eq_empty_or_nonempty _).imp_right volume_compl_doesSignRetrieval_eq_zero_of_nonempty

end ZariskiAndMeasure

/-- In `Fin 3 → EuclideanSpace ℝ (Fin 2)`, almost every 3-vector frame does sign retrieval. -/
theorem volume_compl_doesSignRetrieval_finTwo_finThree :
    volume ({φ : Fin 3 → EuclideanSpace ℝ (Fin 2) | DoesSignRetrieval φ}ᶜ) = 0 :=
  volume_compl_doesSignRetrieval_eq_zero_of_nonempty
    ⟨_, doesSignRetrieval_finTwoSignRetrievalWitness⟩

/-- In `Fin 4 → EuclideanSpace ℂ (Fin 2)`, almost every 4-vector complex family does matrix
recovery. -/
theorem volume_compl_doesMatrixRecovery_finTwo_finFour :
    volume ({Ψ : Fin 4 → EuclideanSpace ℂ (Fin 2) | DoesMatrixRecovery Ψ}ᶜ) = 0 :=
  volume_compl_doesMatrixRecovery_eq_zero_of_nonempty
    ⟨_, doesMatrixRecovery_finTwoMatrixRecoveryWitness⟩

end InnerProductSpace
