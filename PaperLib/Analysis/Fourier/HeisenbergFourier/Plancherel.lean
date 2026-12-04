module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.FourierTransform

import PaperLib.Analysis.FockSpace.OrthogonalBergman
import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weyl Transform and Plancherel Theorems on `CRHeisenberg n`

This module develops the Weyl transform $W_\lambda(h)$ on the Bargmann–Fock Hilbert space
`PaperLib.CRHeisenberg.bargmannSpace lam n`, its relation to the Heisenberg group Fourier transform
`PaperLib.CRHeisenberg.heisenbergFourierTransform`, the exact Weyl Plancherel theorem for
$h \in L^1(\mathbb{C}^n) \cap L^2(\mathbb{C}^n)$, and the exact Heisenberg Plancherel theorem
for $f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$, together with a concrete Gaussian witness
on `CRHeisenberg 1`.

All results in this module are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.CRHeisenberg.measurePreserving_homeomorphProd`: the coordinate homeomorphism
  `CRHeisenberg n ≃ₜ EuclideanSpace ℂ (Fin n) × ℝ` transports Haar measure to product Lebesgue
  measure.
- `PaperLib.CRHeisenberg.weylTransform`, `PaperLib.CRHeisenberg.weylTransform_apply`,
  `PaperLib.CRHeisenberg.opNorm_weylTransform_le`, `PaperLib.CRHeisenberg.weylTransform_zero`,
  `PaperLib.CRHeisenberg.weylTransform_congr_ae`, `PaperLib.CRHeisenberg.weylTransform_add`,
  `PaperLib.CRHeisenberg.weylTransform_smul`: the Weyl transform operator and its basic norm and
  linearity API.
- `PaperLib.CRHeisenberg.heisenbergFourierTransform_eq_weylTransform`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_prod`: factorization of the Heisenberg group
  Fourier
  transform through the vertical Fourier integral and the Weyl transform, and the separable
  product formula.
- `PaperLib.CRHeisenberg.isHilbertSchmidt_weylTransform`,
  `PaperLib.CRHeisenberg.hilbertSchmidtNorm_sq_weylTransform`: exact Weyl Plancherel theorem on
  $L^1(\mathbb{C}^n) \cap L^2(\mathbb{C}^n)$ for every $n \in \mathbb{N}$ and $\lambda \ne 0$.
- `PaperLib.CRHeisenberg.ae_isHilbertSchmidt_heisenbergFourierTransform`,
  `PaperLib.CRHeisenberg.aestronglyMeasurable_hilbertSchmidtNorm_heisenbergFourierTransform`,
  `PaperLib.CRHeisenberg.integrable_hilbertSchmidtNorm_sq_heisenbergFourierTransform`,
  `PaperLib.CRHeisenberg.heisenberg_plancherel`,
  `PaperLib.CRHeisenberg.heisenberg_plancherel_of_one_le`: the exact Heisenberg Plancherel
  theorem on
  $L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$ for every $n \in \mathbb{N}$.
- `PaperLib.CRHeisenberg.heisenberg_plancherel_gaussian_one`: concrete non-vacuity witness
  evaluating
  both sides of the Heisenberg Plancherel identity on a Gaussian kernel on `CRHeisenberg 1`.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace PaperLib.CRHeisenberg

/-! ### 1. Product Haar Measure and Complex–Real Volume Preservation -/

section MeasurePreservingCoords

private def complexToRealEuclid (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun j ↦ (z j).re) (fun j ↦ (z j).im))
  invFun x := WithLp.toLp 2 fun j ↦ ⟨x (Sum.inl j), x (Sum.inr j)⟩
  left_inv z := by ext j; apply Complex.ext <;> simp
  right_inv x := by ext (j | j) <;> simp
  map_add' z w := by ext (j | j) <;> simp
  map_smul' r z := by ext (j | j) <;> simp [Complex.real_smul]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (z j).re ^ 2 + (z j).im ^ 2 = ‖z j‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

private lemma finrank_real_euclideanComplex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [(complexToRealEuclid n).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_fin]
  omega

private def complexToProdReImEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
  (complexToRealEuclid n).toHomeomorph.toMeasurableEquiv.trans <|
    (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ))

private lemma measurePreserving_complexToProdReIm (n : ℕ) :
    MeasurePreserving (complexToProdReImEquiv n) volume volume := by
  change MeasurePreserving
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)) ∘
      (WithLp.ofLp ∘ (complexToRealEuclid n))) volume volume
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
    ((PiLp.volume_preserving_ofLp (Fin n ⊕ Fin n)).comp (complexToRealEuclid n).measurePreserving)

private def piComplexToProdReImEquiv (n : ℕ) :
    (Fin n → ℂ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ Complex.measurableEquivRealProd).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))

private lemma measurePreserving_piComplexToProdReIm (n : ℕ) :
    MeasurePreserving (piComplexToProdReImEquiv n) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).comp
    (volume_preserving_pi fun _ : Fin n ↦ Complex.volume_preserving_equiv_real_prod)

private lemma measurePreserving_ofLp_complex (n : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)) volume volume := by
  have hcomp : (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)) =
      (piComplexToProdReImEquiv n).symm ∘ complexToProdReImEquiv n := by
    ext z j
    change z j = Complex.measurableEquivRealProd.symm ((z j).re, (z j).im)
    apply Complex.ext <;> rfl
  rw [hcomp]
  exact (measurePreserving_piComplexToProdReIm n).symm.comp (measurePreserving_complexToProdReIm n)

private def piCoordsToProdEquiv (n : ℕ) :
    (Fin (2 * n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans <|
      MeasurableEquiv.prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))
        (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))

private lemma measurePreserving_piCoordsToProd (n : ℕ) :
    MeasurePreserving (piCoordsToProdEquiv n) volume volume :=
  ((volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).prod
    (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))).comp <|
    (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm

/-- The coordinate homeomorphism `CRHeisenberg.homeomorphProd n` preserves measure from
`HomogeneousGroup.haarMeasure (CRHeisenberg n)` to the product Lebesgue measure on
`EuclideanSpace ℂ (Fin n) × ℝ`. -/
theorem measurePreserving_homeomorphProd (n : ℕ) :
    MeasurePreserving (homeomorphProd n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) := by
  let e : (Fin (2 * n + 1) → ℝ) ≃ᵐ EuclideanSpace ℂ (Fin n) × ℝ :=
    (piCoordsToProdEquiv n).trans
      ((complexToProdReImEquiv n).symm.prodCongr (MeasurableEquiv.refl ℝ))
  have he_mp : MeasurePreserving e volume
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (((measurePreserving_complexToProdReIm n).symm).prod (MeasurePreserving.id volume)).comp
      (measurePreserving_piCoordsToProd n)
  have hcomp : (homeomorphProd n) ∘ (coords n).symm = e := by
    funext u
    apply Prod.ext
    · ext j; apply Complex.ext <;> rfl
    · rfl
  refine ⟨(homeomorphProd n).continuous.measurable, ?_⟩
  rw [HomogeneousGroup.haarMeasure_def]
  change Measure.map (homeomorphProd n) (Measure.map (coords n).symm volume) = _
  rw [Measure.map_map (homeomorphProd n).continuous.measurable
      (coords n).symm.continuous.measurable,
    hcomp, he_mp.map_eq]

private lemma measurePreserving_homeomorphProd_symm (n : ℕ) :
    MeasurePreserving (homeomorphProd n).symm
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  (measurePreserving_homeomorphProd n).symm (homeomorphProd n).toMeasurableEquiv

end MeasurePreservingCoords

/-! ### 2. The Weyl Transform and Factorization of the Heisenberg Fourier Transform -/

section WeylTransform

private lemma bargmannRep_eq_exp_smul_zero (lam : ℝ) (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (t : ℝ) :
    bargmannRep lam n ⟨z, t⟩ =
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • bargmannRep lam n ⟨z, 0⟩ := by
  by_cases hlam : lam = 0
  · subst hlam; simp [bargmannRep_zero]
  · have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    apply ContinuousLinearMap.ext; intro F
    ext ζ
    rw [bargmannRep_apply hlam, smul_apply, MultiBargmannFockSpace.smul_apply,
      bargmannRep_apply hlam]
    simp

private lemma integrable_smul_bargmannRep_horiz {lam : ℝ} {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : Integrable h volume) (v : bargmannSpace lam n) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ h z • bargmannRep lam n ⟨z, 0⟩ v) volume := by
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ bargmannRep lam n ⟨z, 0⟩ v) :=
    ((bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply v).comp
      ((homeomorphProd n).symm.continuous.comp (continuous_id.prodMk continuous_const))
  refine (hh.norm.mul_const ‖v‖).mono' (hh.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [norm_smul, norm_bargmannRep_apply]

/-- The **Weyl transform**
$W_\lambda(h) = \int_{\mathbb{C}^n} h(z)\,\Pi_\lambda(z, 0)\,dz
\in \mathcal{B}(\mathcal{H}_{|\lambda|})$ for `h : EuclideanSpace ℂ (Fin n) → ℂ`
(totalized to `0` when `h` is not integrable). -/
def weylTransform (lam : ℝ) (n : ℕ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n := by
  classical
  exact if hh : Integrable h volume then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ z : EuclideanSpace ℂ (Fin n), h z • bargmannRep lam n ⟨z, 0⟩ v
        map_add' := fun u v ↦ by
          simp_rw [map_add, smul_add]
          exact integral_add (integrable_smul_bargmannRep_horiz hh u)
            (integrable_smul_bargmannRep_horiz hh v)
        map_smul' := fun c v ↦ by
          simp_rw [map_smul, smul_comm (h _) c, RingHom.id_apply]
          exact integral_smul c _ }
      (∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖)
      fun v ↦ (norm_integral_le_integral_norm _).trans_eq <|
        (integral_congr_ae (.of_forall fun z ↦ by rw [norm_smul, norm_bargmannRep_apply])).trans
          (integral_mul_const _ _)
  else 0

/-- Pointwise evaluation of `PaperLib.CRHeisenberg.weylTransform` on integrable functions. -/
theorem weylTransform_apply {lam : ℝ} {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : Integrable h volume) (v : bargmannSpace lam n) :
    weylTransform lam n h v =
      ∫ z : EuclideanSpace ℂ (Fin n), h z • bargmannRep lam n ⟨z, 0⟩ v := by
  classical
  simp only [weylTransform, hh, ↓reduceDIte]
  rfl

/-- Operator-norm bound `‖weylTransform lam n h‖ ≤ ∫ z, ‖h z‖`. -/
theorem opNorm_weylTransform_le (lam : ℝ) (n : ℕ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    ‖weylTransform lam n h‖ ≤ ∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖ := by
  classical
  rw [weylTransform]
  split_ifs
  · exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _
  · rw [norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Zero-function evaluation of `PaperLib.CRHeisenberg.weylTransform`. -/
@[simp]
theorem weylTransform_zero (lam : ℝ) (n : ℕ) : weylTransform lam n 0 = 0 := by
  apply ContinuousLinearMap.ext; intro v
  rw [weylTransform_apply (integrable_zero _ _ _) v]
  simp

/-- Almost-everywhere congruence of `PaperLib.CRHeisenberg.weylTransform`. -/
theorem weylTransform_congr_ae (lam : ℝ) (n : ℕ) {h₁ h₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh₁ : Integrable h₁ volume) (heq : h₁ =ᵐ[volume] h₂) :
    weylTransform lam n h₁ = weylTransform lam n h₂ := by
  apply ContinuousLinearMap.ext; intro v
  rw [weylTransform_apply hh₁ v, weylTransform_apply (hh₁.congr heq) v]
  exact integral_congr_ae (heq.mono fun _ hz ↦ by dsimp only; rw [hz])

/-- Additivity of `PaperLib.CRHeisenberg.weylTransform`. -/
theorem weylTransform_add (lam : ℝ) (n : ℕ) {h₁ h₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh₁ : Integrable h₁ volume) (hh₂ : Integrable h₂ volume) :
    weylTransform lam n (fun z ↦ h₁ z + h₂ z) =
      weylTransform lam n h₁ + weylTransform lam n h₂ := by
  have hadd : Integrable (fun z ↦ h₁ z + h₂ z) volume := hh₁.add hh₂
  apply ContinuousLinearMap.ext; intro v
  rw [add_apply, weylTransform_apply hadd v,
    weylTransform_apply hh₁ v, weylTransform_apply hh₂ v]
  simp_rw [add_smul]
  exact integral_add (integrable_smul_bargmannRep_horiz hh₁ v)
    (integrable_smul_bargmannRep_horiz hh₂ v)

/-- Complex scalar homogeneity of `PaperLib.CRHeisenberg.weylTransform`. -/
theorem weylTransform_smul (lam : ℝ) (n : ℕ) (c : ℂ) {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : Integrable h volume) :
    weylTransform lam n (fun z ↦ c * h z) = c • weylTransform lam n h := by
  apply ContinuousLinearMap.ext; intro v
  rw [smul_apply, weylTransform_apply (hh.const_mul c) v,
    weylTransform_apply hh v]
  simp_rw [mul_smul]
  exact integral_smul c _

private lemma integrable_vertFourierIntegrand {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        f ⟨p.1, p.2⟩ * Complex.exp (Complex.I * (lam : ℂ) * (p.2 : ℂ)))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) := by
  have hf_prod : Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ f ⟨p.1, p.2⟩)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) :=
    (measurePreserving_homeomorphProd_symm n).integrable_comp_of_integrable hf
  have hphase_cont : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
      Complex.exp (Complex.I * (lam : ℂ) * (p.2 : ℂ))) := by
    fun_prop
  refine hf_prod.norm.mono' (hf_prod.aestronglyMeasurable.mul hphase_cont.aestronglyMeasurable)
    (.of_forall fun p ↦ ?_)
  have hnorm : ‖Complex.exp (Complex.I * (lam : ℂ) * (p.2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [norm_mul, hnorm, mul_one]

/-- Factorization of `PaperLib.CRHeisenberg.heisenbergFourierTransform` through the vertical Fourier
integral and `PaperLib.CRHeisenberg.weylTransform`. -/
theorem heisenbergFourierTransform_eq_weylTransform (lam : ℝ) (n : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n f =
      weylTransform lam n
        (fun z ↦ ∫ t : ℝ, f ⟨z, t⟩ * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
  have hh_int : Integrable
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∫ t : ℝ, f ⟨z, t⟩ * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) volume :=
    (integrable_vertFourierIntegrand lam hf).integral_prod_left
  apply ContinuousLinearMap.ext; intro v
  rw [heisenbergFourierTransform_apply hf v, weylTransform_apply hh_int v]
  have hf_v : Integrable (fun p : CRHeisenberg n ↦ f p • bargmannRep lam n p v)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
    have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
    have hcont := (bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply v
    refine (hf.norm.mul_const ‖v‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [norm_smul, norm_bargmannRep_apply]
  have hprod_v : Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
      f ⟨p.1, p.2⟩ • bargmannRep lam n ⟨p.1, p.2⟩ v)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) :=
    (measurePreserving_homeomorphProd_symm n).integrable_comp_of_integrable hf_v
  have hmp_eq : (∫ p : CRHeisenberg n, f p • bargmannRep lam n p v
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ p : EuclideanSpace ℂ (Fin n) × ℝ, f ⟨p.1, p.2⟩ • bargmannRep lam n ⟨p.1, p.2⟩ v
        ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) :=
    ((measurePreserving_homeomorphProd_symm n).integral_comp'
      (f := (homeomorphProd n).symm.toMeasurableEquiv)
      (g := fun p : CRHeisenberg n ↦ f p • bargmannRep lam n p v)).symm
  rw [hmp_eq, integral_prod _ hprod_v]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← integral_smul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [bargmannRep_eq_exp_smul_zero, smul_apply, smul_smul]

/-- Separable product formula for `PaperLib.CRHeisenberg.heisenbergFourierTransform`: on a tensor
product
`fun x ↦ φ x.horiz * ψ x.vert`, the Heisenberg Fourier transform factors as the vertical Fourier
integral of `ψ` times `weylTransform lam n φ`. -/
theorem heisenbergFourierTransform_prod (lam : ℝ) (n : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} {ψ : ℝ → ℂ}
    (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    heisenbergFourierTransform lam n (fun x ↦ φ x.horiz * ψ x.vert) =
      (∫ t : ℝ, ψ t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) •
        weylTransform lam n φ := by
  have hf_int : Integrable (fun x : CRHeisenberg n ↦ φ x.horiz * ψ x.vert)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    (measurePreserving_homeomorphProd n).integrable_comp_of_integrable (hφ.mul_prod hψ)
  rw [heisenbergFourierTransform_eq_weylTransform lam n hf_int]
  have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∫ t : ℝ, (φ z * ψ t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) =
      fun z ↦ (∫ t : ℝ, ψ t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) * φ z := by
    ext z
    have hmul : (fun t : ℝ ↦ (φ z * ψ t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) =
        fun t ↦ φ z * (ψ t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
      ext t; ring
    rw [hmul, integral_const_mul, mul_comm]
  rw [hfun, weylTransform_smul lam n _ hφ]

end WeylTransform

/-! ### 3. Reproducing-Kernel Representation and Exact Weyl Plancherel Theorem -/

section WeylPlancherel

private lemma enorm_sq_bargmann_eq_lintegral {α : ℝ} {n : ℕ}
    (F : MultiBargmannFockSpace α n) :
    ‖F‖ₑ ^ 2 = ∫⁻ ζ : Fin n → ℂ, ‖F ζ‖ₑ ^ 2 ∂gaussianPiMeasure α n := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg F) 2,
    MultiBargmannFockSpace.norm_sq_eq_integral,
    ofReal_integral_eq_lintegral_ofReal F.integrable_norm_sq (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ζ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

private lemma tsum_enorm_sq_repr {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (v : bargmannSpace lam n) :
    ∑' β : Fin n → ℕ, ‖(bargmannBasis lam hlam n).repr v β‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
  let b := bargmannBasis lam hlam n
  let x := b.repr v
  have hsum : HasSum (fun β : Fin n → ℕ ↦ ‖x β‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x
  have hnorm : ‖x‖ = ‖v‖ := b.repr.norm_map v
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg v) 2, ← hnorm, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  exact tsum_congr fun β ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

private lemma hilbertSchmidtEnergy_eq_double_lintegral {lam : ℝ} (hlam : lam ≠ 0)
    [Fact (0 < 2 * |lam|)] {n : ℕ} (T : bargmannSpace lam n →L[ℂ] bargmannSpace lam n) :
    T.hilbertSchmidtEnergy (bargmannBasis lam hlam n) =
      ∫⁻ ζ : Fin n → ℂ, ∫⁻ w : Fin n → ℂ,
        ‖T (bargmannKernel (2 * |lam|) ζ) w‖ₑ ^ 2
          ∂gaussianPiMeasure (2 * |lam|) n ∂gaussianPiMeasure (2 * |lam|) n := by
  let b := bargmannBasis lam hlam n
  rw [← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint T b b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [enorm_sq_bargmann_eq_lintegral]
  rw [← lintegral_tsum fun β ↦
    ((ContinuousLinearMap.adjoint T (b β)).continuous.eNorm.measurable.pow_const 2).aemeasurable]
  refine lintegral_congr fun ζ ↦ ?_
  rw [← enorm_sq_bargmann_eq_lintegral, ← tsum_enorm_sq_repr hlam]
  refine tsum_congr fun β ↦ ?_
  have hinner : ContinuousLinearMap.adjoint T (b β) ζ =
      conj (b.repr (T (bargmannKernel (2 * |lam|) ζ)) β) := by
    rw [← inner_bargmannKernel ζ, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, b.repr_apply_apply]
  rw [hinner, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]

private def horizSignEquiv (lam : ℝ) (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ if 0 < lam then -conj (z j) else z j
  invFun z := WithLp.toLp 2 fun j ↦ if 0 < lam then -conj (z j) else z j
  left_inv z := by ext j; by_cases h : 0 < lam <;> simp [h]
  right_inv z := by ext j; by_cases h : 0 < lam <;> simp [h]
  map_add' u v := by ext j; by_cases h : 0 < lam <;> simp [h, add_comm]
  map_smul' r z := by ext j; by_cases h : 0 < lam <;> simp [h, Complex.real_smul]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 0 < lam <;> simp [h]

private lemma weylTransform_bargmannKernel_apply {lam : ℝ} (hlam : lam ≠ 0)
    [Fact (0 < 2 * |lam|)] {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : Integrable h volume)
    (ζ w : Fin n → ℂ) :
    weylTransform lam n h (bargmannKernel (2 * |lam|) ζ) w =
      Complex.exp (((2 * |lam| : ℝ) : ℂ) * ∑ j : Fin n, conj (ζ j) * w j) *
        ∫ u : EuclideanSpace ℂ (Fin n),
          h (horizSignEquiv lam n u) *
            Complex.exp
              ((((2 * |lam| : ℝ) : ℂ) * ∑ j : Fin n, (conj (u j) * w j - conj (ζ j) * u j)) -
                ((|lam| : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) := by
  rw [← inner_bargmannKernel w (weylTransform lam n h (bargmannKernel (2 * |lam|) ζ)),
    weylTransform_apply hh (bargmannKernel (2 * |lam|) ζ)]
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (innerSL ℂ (bargmannKernel (2 * |lam|) w))
    (integrable_smul_bargmannRep_horiz hh (bargmannKernel (2 * |lam|) ζ))
  rw [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  simp_rw [innerSL_apply_apply, inner_smul_right, inner_bargmannKernel w]
  rw [← (horizSignEquiv lam n).measurePreserving.integral_comp'
    (f := (horizSignEquiv lam n).toHomeomorph.toMeasurableEquiv), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph]
  rw [bargmannRep_apply hlam, bargmannKernel_apply]
  have hu_inv_pt : ∀ j : Fin n,
      (if 0 < lam then -conj (horizSignEquiv lam n u j) else horizSignEquiv lam n u j) = u j :=
    fun j ↦ by by_cases hpos : 0 < lam <;> simp [horizSignEquiv, hpos]
  have hu_norm : (∑ j : Fin n, ‖horizSignEquiv lam n u j‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpos : 0 < lam <;> simp [horizSignEquiv, hpos]
  simp_rw [hu_inv_pt, hu_norm]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hsub_sum : (∑ j : Fin n, conj (ζ j) * (w - fun j ↦ u j) j) =
      (∑ j : Fin n, conj (ζ j) * w j) - ∑ j : Fin n, conj (ζ j) * u j := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub_sum]
  simp only [Finset.sum_sub_distrib]
  ring

private def diagRotLIE (n : ℕ) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) where
  toFun p := WithLp.toLp 2
    (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2),
      ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2))
  invFun p := WithLp.toLp 2
    (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2),
      ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2))
  left_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ((Real.sqrt 2)⁻¹ : ℝ) •
          (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2) +
            ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2)) = p.ofLp.1
      rw [← smul_add, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two,
        add_add_sub_cancel, ← two_smul ℝ, smul_smul]
      norm_num
    · change ((Real.sqrt 2)⁻¹ : ℝ) •
          (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2) -
            ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2)) = p.ofLp.2
      rw [← smul_sub, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two,
        add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
      norm_num
  right_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ((Real.sqrt 2)⁻¹ : ℝ) •
          (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2) +
            ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2)) = p.ofLp.1
      rw [← smul_add, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two,
        add_add_sub_cancel, ← two_smul ℝ, smul_smul]
      norm_num
    · change ((Real.sqrt 2)⁻¹ : ℝ) •
          (((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2) -
            ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2)) = p.ofLp.2
      rw [← smul_sub, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two,
        add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
      norm_num
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ((Real.sqrt 2)⁻¹ : ℝ) • ((p.ofLp.1 + q.ofLp.1) + (p.ofLp.2 + q.ofLp.2)) =
          ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2) +
            ((Real.sqrt 2)⁻¹ : ℝ) • (q.ofLp.1 + q.ofLp.2)
      rw [← smul_add]; congr 1; abel
    · change ((Real.sqrt 2)⁻¹ : ℝ) • ((p.ofLp.1 + q.ofLp.1) - (p.ofLp.2 + q.ofLp.2)) =
          ((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2) +
            ((Real.sqrt 2)⁻¹ : ℝ) • (q.ofLp.1 - q.ofLp.2)
      rw [← smul_add]; congr 1; abel
  map_smul' r p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
      simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        ← smul_add, ← smul_sub, smul_comm r]
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 + p.ofLp.2)‖ ^ 2 +
        ‖((Real.sqrt 2)⁻¹ : ℝ) • (p.ofLp.1 - p.ofLp.2)‖ ^ 2 =
      ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      inv_pow, Real.sq_sqrt zero_le_two, ← mul_add,
      parallelogram_law_with_norm ℝ p.ofLp.1 p.ofLp.2]
    ring

private def diagRotMeasEquiv (n : ℕ) :
    (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) ≃ᵐ
      (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) :=
  (MeasurableEquiv.toLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))).trans <|
    (diagRotLIE n).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))).symm

private lemma diagRotMeasEquiv_apply (n : ℕ) (a b : EuclideanSpace ℂ (Fin n)) :
    diagRotMeasEquiv n (a, b) =
      (((Real.sqrt 2)⁻¹ : ℝ) • (a + b), ((Real.sqrt 2)⁻¹ : ℝ) • (a - b)) := rfl

private lemma measurePreserving_diagRot (n : ℕ) :
    MeasurePreserving (diagRotMeasEquiv n) volume volume :=
  (WithLp.volume_preserving_ofLp _ _).comp
    ((diagRotLIE n).measurePreserving.comp (WithLp.volume_preserving_toLp _ _))

private def mulILIE (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun a := Complex.I • a
  invFun a := (-Complex.I) • a
  left_inv a := by dsimp only; rw [smul_smul]; simp
  right_inv a := by dsimp only; rw [smul_smul]; simp
  map_add' _ _ := smul_add _ _ _
  map_smul' r a := by rw [RingHom.id_apply, smul_comm]
  norm_map' a := by change ‖Complex.I • a‖ = ‖a‖; rw [norm_smul, Complex.norm_I, one_mul]

private lemma real_inner_mulI {n : ℕ} (u a : EuclideanSpace ℂ (Fin n)) :
    ⟪u, Complex.I • a⟫_ℝ = -∑ j : Fin n, (conj (u j) * a j).im := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

private lemma weyl_kernel_modulus_eq {lam : ℝ} (hlam : lam ≠ 0) [Fact (0 < 2 * |lam|)] {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : Integrable h volume)
    (a b : EuclideanSpace ℂ (Fin n)) :
    Real.exp (-|lam| * (‖((Real.sqrt 2)⁻¹ : ℝ) • (a + b)‖ ^ 2 +
        ‖((Real.sqrt 2)⁻¹ : ℝ) • (a - b)‖ ^ 2)) *
        ‖weylTransform lam n h
          (bargmannKernel (2 * |lam|) (WithLp.ofLp (((Real.sqrt 2)⁻¹ : ℝ) • (a - b))))
          (WithLp.ofLp (((Real.sqrt 2)⁻¹ : ℝ) • (a + b)))‖ =
      (2 * Real.pi) ^ n *
        ‖bochnerFourier
          (fun u : EuclideanSpace ℂ (Fin n) ↦
            h (horizSignEquiv lam n u) *
              Complex.exp (-((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ)))
          ((Real.sqrt 2 * (2 * |lam|)) • (Complex.I • a))‖ := by
  set α : ℝ := 2 * |lam|
  set w : EuclideanSpace ℂ (Fin n) := ((Real.sqrt 2)⁻¹ : ℝ) • (a + b)
  set ζ : EuclideanSpace ℂ (Fin n) := ((Real.sqrt 2)⁻¹ : ℝ) • (a - b)
  set G : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦
    h (horizSignEquiv lam n u) *
      Complex.exp (-((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ))
  rw [weylTransform_bargmannKernel_apply hlam hh, norm_mul, Complex.norm_exp, ← mul_assoc,
    ← Real.exp_add]
  have hpref : -|lam| * (‖w‖ ^ 2 + ‖ζ‖ ^ 2) +
      (((α : ℂ) * ∑ j : Fin n, conj (ζ j) * w j).re) = -α * ‖b‖ ^ 2 := by
    have hre : (((α : ℂ) * ∑ j : Fin n, conj (ζ j) * w j).re) =
        α * ∑ j : Fin n, (conj (ζ j) * w j).re := by
      simp [Complex.mul_re, Complex.re_sum]
    have hdiff : w - ζ = (Real.sqrt 2 : ℝ) • b := by
      dsimp [w, ζ]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
      congr 1
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    have hnorm_diff : ‖w - ζ‖ ^ 2 = 2 * ‖b‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt zero_le_two]
    have hnorm_expand : ‖w‖ ^ 2 + ‖ζ‖ ^ 2 - 2 * ∑ j : Fin n, (conj (ζ j) * w j).re =
        ‖w - ζ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]
    change -|lam| * (‖w‖ ^ 2 + ‖ζ‖ ^ 2) + (2 * |lam|) * ∑ j : Fin n, (conj (ζ j) * w j).re =
      -(2 * |lam|) * ‖b‖ ^ 2
    linear_combination -|lam| * hnorm_expand - |lam| * hnorm_diff
  rw [hpref]
  have hpull : Real.exp (-α * ‖b‖ ^ 2) * ‖∫ u : EuclideanSpace ℂ (Fin n),
        h (horizSignEquiv lam n u) *
          Complex.exp (((α : ℂ) * ∑ j : Fin n, (conj (u j) * w j - conj (ζ j) * u j)) -
            ((|lam| : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ))‖ =
      ‖∫ u : EuclideanSpace ℂ (Fin n),
        Complex.exp (-(⟪u, (Real.sqrt 2 * α) • (Complex.I • a)⟫_ℝ : ℂ) * Complex.I) • G u‖ := by
    rw [← Real.norm_of_nonneg (Real.exp_nonneg _), ← Complex.norm_real, ← norm_mul,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [G]
    rw [smul_eq_mul, Complex.ofReal_exp, mul_left_comm (Complex.exp _),
      mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    rw [real_inner_smul_right, real_inner_mulI]
    have hcoord : ∀ j : Fin n,
        (α : ℂ) * (conj (u j) * w j - conj (ζ j) * u j) -
          ((|lam| : ℝ) : ℂ) * ((‖u j‖ ^ 2 : ℝ) : ℂ) +
          ((-(α * ‖b j‖ ^ 2) : ℝ) : ℂ) =
        ((|lam| : ℝ) : ℂ) * (-((‖u j - (Real.sqrt 2 : ℝ) • b j‖ ^ 2 : ℝ) : ℂ)) +
          (((Real.sqrt 2 * α) * (conj (u j) * a j).im : ℝ) : ℂ) * Complex.I := fun j ↦ by
      have hwj : w j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a j + b j) := by
        simp [w, Complex.real_smul, mul_add]
      have hζj : ζ j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a j - b j) := by
        simp [ζ, Complex.real_smul, mul_sub]
      have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hne]; exact (Real.sq_sqrt zero_le_two).symm
      rw [hwj, hζj]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.real_smul]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        rw [hinv_eq]
        dsimp [α]
        ring_nf
        rw [Real.sq_sqrt zero_le_two]
        ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero, mul_one]
        rw [hinv_eq]
        dsimp [α]
        ring
    have hsum_lhs :
        ((-α * ‖b‖ ^ 2 : ℝ) : ℂ) +
          ((α : ℂ) * ∑ j : Fin n, (conj (u j) * w j - conj (ζ j) * u j) -
            ((|lam| : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j : Fin n,
          ((α : ℂ) * (conj (u j) * w j - conj (ζ j) * u j) -
            ((|lam| : ℝ) : ℂ) * ((‖u j‖ ^ 2 : ℝ) : ℂ) +
            ((-(α * ‖b j‖ ^ 2) : ℝ) : ℂ)) := by
      simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have hsum_rhs :
        -(((Real.sqrt 2 * α) * -∑ j : Fin n, (conj (u j) * a j).im : ℝ) : ℂ) * Complex.I +
          -((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin n,
          (((|lam| : ℝ) : ℂ) * (-((‖u j - (Real.sqrt 2 : ℝ) • b j‖ ^ 2 : ℝ) : ℂ)) +
            (((Real.sqrt 2 * α) * (conj (u j) * a j).im : ℝ) : ℂ) * Complex.I) := by
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hsum_lhs, hsum_rhs]
    exact Finset.sum_congr rfl fun j _ ↦ hcoord j
  rw [hpull, bochnerFourier_def, finrank_real_euclideanComplex n, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hcancel : (2 * Real.pi) ^ n * (2 * Real.pi) ^ (-((2 * n : ℕ) : ℝ) / 2) = 1 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_add hpi]
    have hexp : (n : ℝ) + -((2 * n : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
    rw [hexp, Real.rpow_zero]
  rw [← mul_assoc ((2 * Real.pi) ^ n), hcancel, one_mul]

private lemma lintegral_gaussian_euclidean {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (∫⁻ b : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (Real.exp (-c * ‖b‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / c) ^ n) := by
  have : Fact (0 < c) := ⟨hc⟩
  have h1 : (∫ w : Fin n → ℂ, (1 : ℝ) ∂gaussianPiMeasure c n) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, gaussianPiMeasure_univ hc n,
      ENNReal.toReal_one]
  rw [integral_gaussianPiMeasure hc, smul_eq_mul] at h1
  have hpi : (∫ w : Fin n → ℂ, Real.exp (-c * ∑ j : Fin n, ‖w j‖ ^ 2)) = (Real.pi / c) ^ n := by
    have hcp : (c / Real.pi) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero hc.ne' Real.pi_pos.ne')
    have hmul : (c / Real.pi) ^ n *
        ∫ w : Fin n → ℂ, Real.exp (-c * ∑ j : Fin n, ‖w j‖ ^ 2) = 1 := by
      simpa using h1
    have hinv : (c / Real.pi) ^ n * (Real.pi / c) ^ n = 1 := by
      rw [← mul_pow]; field_simp [hc.ne', Real.pi_pos.ne']; simp
    exact mul_left_cancel₀ hcp (hmul.trans hinv.symm)
  have hint_pi : Integrable (fun w : Fin n → ℂ ↦ Real.exp (-c * ∑ j : Fin n, ‖w j‖ ^ 2))
      volume := by
    simpa using (integrable_gaussianPiMeasure_iff (F := fun _ : Fin n → ℂ ↦ (1 : ℝ)) hc).mp
      (integrable_const (1 : ℝ) (μ := gaussianPiMeasure c n))
  rw [← hpi, ofReal_integral_eq_lintegral_ofReal hint_pi (.of_forall fun _ ↦ Real.exp_nonneg _),
    ← (measurePreserving_ofLp_complex n).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding]
  exact lintegral_congr fun b ↦ by simp only [EuclideanSpace.norm_sq_eq]

private lemma weyl_inner_a_lintegral {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {hTilde : EuclideanSpace ℂ (Fin n) → ℂ} (hh1 : Integrable hTilde volume)
    (hh2 : MemLp hTilde 2 volume) (b : EuclideanSpace ℂ (Fin n)) :
    (∫⁻ a : EuclideanSpace ℂ (Fin n),
        ENNReal.ofReal ((2 * Real.pi) ^ n *
          ‖bochnerFourier (fun u : EuclideanSpace ℂ (Fin n) ↦ hTilde u *
              Complex.exp (-((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ)))
            ((Real.sqrt 2 * (2 * |lam|)) • (Complex.I • a))‖) ^ 2) =
      ENNReal.ofReal ((2 * Real.pi ^ 2 / (2 * |lam|) ^ 2) ^ n) *
        ∫⁻ u : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * |lam|) * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2)) := by
  set α : ℝ := 2 * |lam|
  have hα : 0 < α := by dsimp [α]; positivity
  let G : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦ hTilde u *
    Complex.exp (-((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ))
  have hG_norm : ∀ u : EuclideanSpace ℂ (Fin n),
      ‖G u‖ = ‖hTilde u‖ * Real.exp (-|lam| * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2) := fun u ↦ by
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hG_le : ∀ u : EuclideanSpace ℂ (Fin n), ‖G u‖ ≤ ‖hTilde u‖ := fun u ↦ by
    rw [hG_norm]
    have hexp_le : Real.exp (-|lam| * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg lam, sq_nonneg ‖u - (Real.sqrt 2 : ℝ) • b‖])
    nlinarith [norm_nonneg (hTilde u)]
  have hG_meas : AEStronglyMeasurable G volume :=
    hh1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hG1 : Integrable G volume := hh1.norm.mono' hG_meas (.of_forall hG_le)
  have hG2 : MemLp G 2 volume := hh2.norm.mono' hG_meas (.of_forall hG_le)
  have hBF2 : MemLp (bochnerFourier G) 2 volume := hG1.memLp_bochnerFourier_two hG2
  have hBF_sq : Integrable (fun ξ : EuclideanSpace ℂ (Fin n) ↦ ‖bochnerFourier G ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hBF2.aestronglyMeasurable).mp hBF2
  have hG_sq : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖G u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hG_meas).mp hG2
  let c : ℝ := Real.sqrt 2 * α
  have hc : 0 < c := by dsimp [c]; positivity
  have hcomp_int : Integrable (fun a : EuclideanSpace ℂ (Fin n) ↦
      ‖bochnerFourier G (c • (Complex.I • a))‖ ^ 2) volume :=
    (mulILIE n).measurePreserving.integrable_comp_of_integrable (hBF_sq.comp_smul hc.ne')
  have hcomp_eval : (∫ a : EuclideanSpace ℂ (Fin n),
      ‖bochnerFourier G (c • (Complex.I • a))‖ ^ 2) =
      (2 * α ^ 2)⁻¹ ^ n * ∫ u : EuclideanSpace ℂ (Fin n), ‖G u‖ ^ 2 := by
    have hrot := (mulILIE n).measurePreserving.integral_comp'
      (f := (mulILIE n).toHomeomorph.toMeasurableEquiv)
      (g := fun y : EuclideanSpace ℂ (Fin n) ↦ ‖bochnerFourier G (c • y)‖ ^ 2)
    dsimp only [mulILIE, Homeomorph.toMeasurableEquiv_coe,
      LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hrot
    rw [hrot, Measure.integral_comp_smul volume (fun ξ ↦ ‖bochnerFourier G ξ‖ ^ 2) c,
      finrank_real_euclideanComplex n, hG1.integral_norm_sq_bochnerFourier_eq hG2, smul_eq_mul]
    congr 1
    have hc2 : c ^ 2 = 2 * α ^ 2 := by dsimp [c]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [pow_mul, hc2, abs_of_pos (inv_pos.mpr (pow_pos (by positivity) n)), inv_pow]
  have hscale_int : Integrable (fun a : EuclideanSpace ℂ (Fin n) ↦
      ((2 * Real.pi) ^ n * ‖bochnerFourier G (c • (Complex.I • a))‖) ^ 2) volume := by
    have hfn : (fun a : EuclideanSpace ℂ (Fin n) ↦
          ((2 * Real.pi) ^ n * ‖bochnerFourier G (c • (Complex.I • a))‖) ^ 2) =
        fun a ↦ ((2 * Real.pi) ^ n) ^ 2 * ‖bochnerFourier G (c • (Complex.I • a))‖ ^ 2 := by
      ext a; ring
    rw [hfn]; exact hcomp_int.const_mul _
  have hlhs_eq : (∫⁻ a : EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal ((2 * Real.pi) ^ n * ‖bochnerFourier G (c • (Complex.I • a))‖) ^ 2) =
      ENNReal.ofReal (∫ a : EuclideanSpace ℂ (Fin n),
        ((2 * Real.pi) ^ n * ‖bochnerFourier G (c • (Complex.I • a))‖) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hscale_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun a ↦ by rw [ENNReal.ofReal_pow (by positivity) 2]
  rw [hlhs_eq]
  have hmul_pull : (∫ a : EuclideanSpace ℂ (Fin n),
      ((2 * Real.pi) ^ n * ‖bochnerFourier G (c • (Complex.I • a))‖) ^ 2) =
      ((2 * Real.pi) ^ n) ^ 2 *
        ∫ a : EuclideanSpace ℂ (Fin n), ‖bochnerFourier G (c • (Complex.I • a))‖ ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hmul_pull, hcomp_eval, ← mul_assoc]
  have hconst_eq : ((2 * Real.pi) ^ n) ^ 2 * (2 * α ^ 2)⁻¹ ^ n = (2 * Real.pi ^ 2 / α ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
    congr 1
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    field_simp [hα2]
  rw [hconst_eq, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hG_sq (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  rw [hG_norm u, mul_pow, ← Real.exp_nat_mul, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  congr 3; dsimp [α]; ring

private lemma hilbertSchmidtEnergy_weylTransform {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    (weylTransform lam n h).hilbertSchmidtEnergy (bargmannBasis lam hlam n) =
      ENNReal.ofReal ((Real.pi / (2 * |lam|)) ^ n * ∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖ ^ 2) := by
  set α : ℝ := 2 * |lam|
  have hα : 0 < α := by dsimp [α]; positivity
  have : Fact (0 < 2 * |lam|) := ⟨hα⟩
  let hTilde : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦ h (horizSignEquiv lam n u)
  have hh1_tilde : Integrable hTilde volume :=
    (horizSignEquiv lam n).measurePreserving.integrable_comp_of_integrable hh1
  have hh2_tilde : MemLp hTilde 2 volume :=
    hh2.comp_measurePreserving (horizSignEquiv lam n).measurePreserving
  let h₀ : EuclideanSpace ℂ (Fin n) → ℂ := hh1_tilde.aestronglyMeasurable.mk hTilde
  have hh₀_sm : StronglyMeasurable h₀ := hh1_tilde.aestronglyMeasurable.stronglyMeasurable_mk
  have hh₀_ae : hTilde =ᵐ[volume] h₀ := hh1_tilde.aestronglyMeasurable.ae_eq_mk
  let K_op : (Fin n → ℂ) × (Fin n → ℂ) → ℂ := fun p ↦
    weylTransform lam n h (bargmannKernel (2 * |lam|) p.1) p.2
  have hK_sm : StronglyMeasurable K_op := by
    have hK_eq : K_op = fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        Complex.exp ((α : ℂ) * ∑ j : Fin n, conj (p.1 j) * p.2 j) *
          ∫ u : EuclideanSpace ℂ (Fin n), h₀ u *
            Complex.exp (((α : ℂ) * ∑ j : Fin n, (conj (u j) * p.2 j - conj (p.1 j) * u j)) -
              ((|lam| : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) := by
      ext ⟨ζ, w⟩
      dsimp only [K_op]
      rw [weylTransform_bargmannKernel_apply hlam hh1]
      congr 1
      refine integral_congr_ae (hh₀_ae.mono fun u hu ↦ ?_)
      dsimp only [hTilde] at hu
      dsimp only [α]
      rw [hu]
    rw [hK_eq]
    refine (Continuous.stronglyMeasurable (by fun_prop)).mul ?_
    refine StronglyMeasurable.integral_prod_right ?_
    exact (hh₀_sm.comp_measurable measurable_snd).mul (Continuous.stronglyMeasurable (by fun_prop))
  have hK_meas : Measurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ ‖K_op p‖ₑ ^ 2) :=
    hK_sm.measurable.eNorm.pow_const 2
  have hdens_meas : Measurable (fun z : Fin n → ℂ ↦
      ENNReal.ofReal ((α / Real.pi) ^ n * Real.exp (-α * ∑ i : Fin n, ‖z i‖ ^ 2))) := by
    fun_prop
  have hexp_meas : Measurable (fun z : Fin n → ℂ ↦
      ENNReal.ofReal (Real.exp (-α * ∑ i : Fin n, ‖z i‖ ^ 2))) := by
    fun_prop
  rw [hilbertSchmidtEnergy_eq_double_lintegral hlam (weylTransform lam n h)]
  change (∫⁻ ζ : Fin n → ℂ, ∫⁻ w : Fin n → ℂ, ‖K_op (ζ, w)‖ₑ ^ 2
    ∂gaussianPiMeasure α n ∂gaussianPiMeasure α n) = _
  -- Rewrite the double `gaussianPiMeasure` lintegral as weighted Lebesgue lintegral on `E × E`
  have hinner_eq : ∀ ζ : Fin n → ℂ,
      (∫⁻ w : Fin n → ℂ, ‖K_op (ζ, w)‖ₑ ^ 2 ∂gaussianPiMeasure α n) =
        ENNReal.ofReal ((α / Real.pi) ^ n) *
          ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2 := by
    intro ζ
    have hKζ_meas : Measurable (fun w : Fin n → ℂ ↦ ‖K_op (ζ, w)‖ₑ ^ 2) :=
      hK_meas.comp (measurable_const.prodMk measurable_id)
    rw [gaussianPiMeasure_eq_withDensity hα n,
      lintegral_withDensity_eq_lintegral_mul volume hdens_meas hKζ_meas]
    have hmul_meas : Measurable (fun w : Fin n → ℂ ↦
        ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) :=
      hexp_meas.mul hKζ_meas
    rw [← lintegral_const_mul _ hmul_meas]
    refine lintegral_congr fun w ↦ ?_
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (by positivity : 0 ≤ (α / Real.pi) ^ n), mul_assoc]
  have houter_eq :
      (∫⁻ ζ : Fin n → ℂ, ∫⁻ w : Fin n → ℂ, ‖K_op (ζ, w)‖ₑ ^ 2
        ∂gaussianPiMeasure α n ∂gaussianPiMeasure α n) =
      ENNReal.ofReal ((α / Real.pi) ^ (2 * n)) *
        ∫⁻ p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
          ENNReal.ofReal (Real.exp (-|lam| * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
            ‖K_op (WithLp.ofLp p.2, WithLp.ofLp p.1)‖) ^ 2 := by
    simp_rw [hinner_eq]
    have hprod_meas : Measurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖p.2 j‖ ^ 2)) * ‖K_op p‖ₑ ^ 2) :=
      (hexp_meas.comp measurable_snd).mul hK_meas
    have houter_meas : Measurable (fun ζ : Fin n → ℂ ↦
        ENNReal.ofReal ((α / Real.pi) ^ n) *
          ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) :=
      measurable_const.mul (Measurable.lintegral_prod_right' hprod_meas)
    rw [gaussianPiMeasure_eq_withDensity hα n,
      lintegral_withDensity_eq_lintegral_mul volume hdens_meas houter_meas]
    have hstep : ∀ ζ : Fin n → ℂ,
        ENNReal.ofReal ((α / Real.pi) ^ n * Real.exp (-α * ∑ i : Fin n, ‖ζ i‖ ^ 2)) *
          (ENNReal.ofReal ((α / Real.pi) ^ n) *
            ∫⁻ w : Fin n → ℂ,
              ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) =
        ENNReal.ofReal ((α / Real.pi) ^ (2 * n)) *
          ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖ζ j‖ ^ 2)) *
              (ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) := by
      intro ζ
      have hKζ_meas : Measurable (fun w : Fin n → ℂ ↦ ‖K_op (ζ, w)‖ₑ ^ 2) :=
        hK_meas.comp (measurable_const.prodMk measurable_id)
      have hmul_meas : Measurable (fun w : Fin n → ℂ ↦
          ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) :=
        hexp_meas.mul hKζ_meas
      rw [ENNReal.ofReal_mul (by positivity), lintegral_const_mul _ hmul_meas,
        show (α / Real.pi) ^ (2 * n) = (α / Real.pi) ^ n * (α / Real.pi) ^ n by
          rw [← pow_add, two_mul],
        ENNReal.ofReal_mul (by positivity)]
      ring
    have hcongr_outer :
        (∫⁻ ζ : Fin n → ℂ,
            ((fun z : Fin n → ℂ ↦
                ENNReal.ofReal ((α / Real.pi) ^ n * Real.exp (-α * ∑ i : Fin n, ‖z i‖ ^ 2))) *
              fun ζ ↦ ENNReal.ofReal ((α / Real.pi) ^ n) *
                ∫⁻ w : Fin n → ℂ,
                  ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) *
                    ‖K_op (ζ, w)‖ₑ ^ 2) ζ) =
        ENNReal.ofReal ((α / Real.pi) ^ (2 * n)) *
          ∫⁻ ζ : Fin n → ℂ, ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖ζ j‖ ^ 2)) *
              (ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2) := by
      simp_rw [Pi.mul_apply, hstep]
      have hdouble_meas : Measurable (fun ζ : Fin n → ℂ ↦
          ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖ζ j‖ ^ 2)) *
              (ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2)) :=
        Measurable.lintegral_prod_right' ((hexp_meas.comp measurable_fst).mul hprod_meas)
      exact lintegral_const_mul _ hdouble_meas
    rw [hcongr_outer]
    congr 1
    have hprod_pi :
        (∫⁻ ζ : Fin n → ℂ, ∫⁻ w : Fin n → ℂ,
            ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖ζ j‖ ^ 2)) *
              (ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖w j‖ ^ 2)) * ‖K_op (ζ, w)‖ₑ ^ 2)) =
        ∫⁻ q : (Fin n → ℂ) × (Fin n → ℂ),
          ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖q.2 j‖ ^ 2)) *
            (ENNReal.ofReal (Real.exp (-α * ∑ j : Fin n, ‖q.1 j‖ ^ 2)) *
              ‖K_op (q.2, q.1)‖ₑ ^ 2) := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm]
      exact (((hexp_meas.comp measurable_snd).mul
        ((hexp_meas.comp measurable_fst).mul (hK_meas.comp measurable_swap)))).aemeasurable
    rw [hprod_pi]
    have hmp_prod : MeasurePreserving
        (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
          (WithLp.ofLp p.1, WithLp.ofLp p.2)) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (measurePreserving_ofLp_complex n).prod (measurePreserving_ofLp_complex n)
    have hemb : MeasurableEmbedding
        (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
          (WithLp.ofLp p.1, WithLp.ofLp p.2)) :=
      ((MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm).measurableEmbedding
    rw [← hmp_prod.lintegral_comp_emb hemb]
    refine lintegral_congr fun p ↦ ?_
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _) 2, ← Real.exp_nat_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    simp only [EuclideanSpace.norm_sq_eq, Nat.cast_ofNat]
    dsimp [α]; ring_nf
  rw [houter_eq, ← (measurePreserving_diagRot n).lintegral_comp_emb
    (diagRotMeasEquiv n).measurableEmbedding]
  -- Apply `diagRotMeasEquiv`, split via `lintegral_prod_symm`, and apply `weyl_inner_a_lintegral`
  have hrot_meas : Measurable (fun ab : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-|lam| *
        (‖(diagRotMeasEquiv n ab).1‖ ^ 2 + ‖(diagRotMeasEquiv n ab).2‖ ^ 2)) *
        ‖K_op (WithLp.ofLp (diagRotMeasEquiv n ab).2,
          WithLp.ofLp (diagRotMeasEquiv n ab).1)‖) ^ 2) := by
    refine (ENNReal.measurable_ofReal.comp ?_).pow_const 2
    refine (Real.continuous_exp.measurable.comp ?_).mul ?_
    · exact measurable_const.mul
        ((continuous_norm.measurable.comp (measurable_fst.comp (diagRotMeasEquiv n).measurable)
          |>.pow_const 2).add
        (continuous_norm.measurable.comp (measurable_snd.comp (diagRotMeasEquiv n).measurable)
          |>.pow_const 2))
    · exact hK_sm.measurable.norm.comp
        (((PiLp.continuous_ofLp 2 _).measurable.comp
            (measurable_snd.comp (diagRotMeasEquiv n).measurable)).prodMk
          ((PiLp.continuous_ofLp 2 _).measurable.comp
            (measurable_fst.comp (diagRotMeasEquiv n).measurable)))
  have hrot_eq :
      (∫⁻ ab : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
          ENNReal.ofReal (Real.exp (-|lam| *
            (‖(diagRotMeasEquiv n ab).1‖ ^ 2 + ‖(diagRotMeasEquiv n ab).2‖ ^ 2)) *
            ‖K_op (WithLp.ofLp (diagRotMeasEquiv n ab).2,
              WithLp.ofLp (diagRotMeasEquiv n ab).1)‖) ^ 2) =
      ∫⁻ b : EuclideanSpace ℂ (Fin n), ∫⁻ a : EuclideanSpace ℂ (Fin n),
        ENNReal.ofReal ((2 * Real.pi) ^ n *
          ‖bochnerFourier (fun u : EuclideanSpace ℂ (Fin n) ↦ hTilde u *
              Complex.exp (-((|lam| : ℝ) : ℂ) * ((‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2 : ℝ) : ℂ)))
            ((Real.sqrt 2 * (2 * |lam|)) • (Complex.I • a))‖) ^ 2 := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hrot_meas.aemeasurable]
    refine lintegral_congr fun b ↦ lintegral_congr fun a ↦ ?_
    rw [diagRotMeasEquiv_apply]
    exact congrArg (fun x ↦ ENNReal.ofReal x ^ 2) (weyl_kernel_modulus_eq hlam hh1 a b)
  rw [hrot_eq]
  simp_rw [weyl_inner_a_lintegral hlam hh1_tilde hh2_tilde]
  change ENNReal.ofReal ((α / Real.pi) ^ (2 * n)) *
      ∫⁻ b : EuclideanSpace ℂ (Fin n),
        ENNReal.ofReal ((2 * Real.pi ^ 2 / α ^ 2) ^ n) *
          ∫⁻ u : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2)) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Tonelli swap between `b` and `u`, then Gaussian integral over `b`
  have htonelli :
      (∫⁻ b : EuclideanSpace ℂ (Fin n), ∫⁻ u : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2))) =
      ∫⁻ u : EuclideanSpace ℂ (Fin n), ∫⁻ b : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2)) := by
    refine lintegral_lintegral_swap ?_
    have h1 : AEMeasurable (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        ‖hTilde p.2‖ₑ ^ 2) (volume.prod volume) :=
      (hh1_tilde.aestronglyMeasurable.eNorm.pow_const 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have h2 : AEMeasurable (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-α * ‖p.2 - (Real.sqrt 2 : ℝ) • p.1‖ ^ 2)))
        (volume.prod volume) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (by fun_prop))).aemeasurable
    exact h1.mul h2
  rw [htonelli]
  have hb_eval : ∀ u : EuclideanSpace ℂ (Fin n),
      (∫⁻ b : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2))) =
        ‖hTilde u‖ₑ ^ 2 * ENNReal.ofReal ((Real.pi / (2 * α)) ^ n) := by
    intro u
    have hmb : Measurable (fun b : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2))) := by
      fun_prop
    rw [lintegral_const_mul _ hmb]
    congr 1
    rw [← lintegral_add_right_eq_self
      (fun b : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-α * ‖u - (Real.sqrt 2 : ℝ) • b‖ ^ 2)))
      (((Real.sqrt 2)⁻¹ : ℝ) • u)]
    have hshift : ∀ b : EuclideanSpace ℂ (Fin n),
        -α * ‖u - (Real.sqrt 2 : ℝ) • (b + ((Real.sqrt 2)⁻¹ : ℝ) • u)‖ ^ 2 =
          -(2 * α) * ‖b‖ ^ 2 := fun b ↦ by
      have harg : u - (Real.sqrt 2 : ℝ) • (b + ((Real.sqrt 2)⁻¹ : ℝ) • u) =
          -((Real.sqrt 2 : ℝ) • b) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
      rw [harg, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt zero_le_two]
      ring
    simp_rw [hshift]
    exact lintegral_gaussian_euclidean (by positivity) n
  simp_rw [hb_eval]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hnorm_tilde : (∫⁻ u : EuclideanSpace ℂ (Fin n), ‖hTilde u‖ₑ ^ 2) =
      ENNReal.ofReal (∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖ ^ 2) := by
    have hsq_int : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖h z‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hh2.aestronglyMeasurable).mp hh2
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _),
      ← (horizSignEquiv lam n).measurePreserving.lintegral_comp_emb
        (horizSignEquiv lam n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖h z‖ ^ 2))]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [hTilde, Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph]
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [hnorm_tilde, ← mul_assoc,
    mul_comm (ENNReal.ofReal (∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖ ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; congr 1
  rw [show (α / Real.pi) ^ (2 * n) = ((α / Real.pi) ^ 2) ^ n by rw [pow_mul],
    ← mul_pow, ← mul_pow]
  congr 1
  have hα_def : 2 * |lam| = α := rfl
  rw [hα_def]
  field_simp [hα.ne', Real.pi_pos.ne']

/-- **Weyl Plancherel Theorem (Hilbert–Schmidt property)**: for every `n : ℕ`, `lam ≠ 0`, and
`h ∈ L¹(ℂⁿ) ∩ L²(ℂⁿ)`, the Weyl transform `weylTransform lam n h` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_weylTransform {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    (weylTransform lam n h).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _
      (bargmannBasis lam hlam n),
    hilbertSchmidtEnergy_weylTransform hlam hh1 hh2]
  exact ENNReal.ofReal_ne_top

/-- **Weyl Plancherel Theorem (exact norm identity)**: for every `n : ℕ`, `lam ≠ 0`, and
`h ∈ L¹(ℂⁿ) ∩ L²(ℂⁿ)`,
`‖weylTransform lam n h‖_{HS} ^ 2 = (π / (2 * |lam|)) ^ n * ∫ z, ‖h z‖ ^ 2`. -/
theorem hilbertSchmidtNorm_sq_weylTransform {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    (weylTransform lam n h).hilbertSchmidtNorm ^ 2 =
      (Real.pi / (2 * |lam|)) ^ n * ∫ z : EuclideanSpace ℂ (Fin n), ‖h z‖ ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ (bargmannBasis lam hlam n),
    hilbertSchmidtEnergy_weylTransform hlam hh1 hh2,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]

end WeylPlancherel

/-! ### 4. Exact Heisenberg Plancherel Theorem -/

section HeisenbergPlancherel

private lemma vertFourier_eq_sqrt_two_pi_bochnerFourier (g : ℝ → ℂ) (lam : ℝ) :
    (∫ t : ℝ, g t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier g (-lam) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one, Complex.real_smul, ← mul_assoc]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hcancel : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi_pos]; norm_num
  rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

private lemma heisenberg_vertFourier_data {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ∃ φ : ℝ → ℝ≥0∞,
      Measurable φ ∧
      (∫⁻ lam : ℝ, φ lam) = ENNReal.ofReal (2 * Real.pi *
        ∫ x : CRHeisenberg n, ‖f x‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
      (∀ᵐ lam : ℝ ∂volume,
        φ lam < ∞ ∧
        (heisenbergFourierTransform lam n f).IsHilbertSchmidt ∧
        (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 =
          (Real.pi / (2 * |lam|)) ^ n * (φ lam).toReal ∧
        (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n =
          (Real.pi / 2) ^ n * (φ lam).toReal) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let h : ℝ → EuclideanSpace ℂ (Fin n) → ℂ := fun lam z ↦
    ∫ t : ℝ, f ⟨z, t⟩ * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
  have hf1_prod : Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ f ⟨p.1, p.2⟩)
      (volume.prod volume) :=
    (measurePreserving_homeomorphProd_symm n).integrable_comp_of_integrable hf1
  have hf2_sq : Integrable (fun x : CRHeisenberg n ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  have hf2_prod_sq : Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ ‖f ⟨p.1, p.2⟩‖ ^ 2)
      (volume.prod volume) :=
    (measurePreserving_homeomorphProd_symm n).integrable_comp_of_integrable hf2_sq
  let f₀ : EuclideanSpace ℂ (Fin n) × ℝ → ℂ :=
    hf1_prod.aestronglyMeasurable.mk (fun p ↦ f ⟨p.1, p.2⟩)
  have hf₀_sm : StronglyMeasurable f₀ := hf1_prod.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ f ⟨p.1, p.2⟩) =ᵐ[volume.prod volume] f₀ :=
    hf1_prod.aestronglyMeasurable.ae_eq_mk
  let H : ℝ → EuclideanSpace ℂ (Fin n) → ℂ := fun lam z ↦
    ∫ t : ℝ, f₀ (z, t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
  have hH_sm : StronglyMeasurable (uncurry H) := by
    refine StronglyMeasurable.integral_prod_right ?_
    have hf₀_comp : StronglyMeasurable
        (fun q : (ℝ × EuclideanSpace ℂ (Fin n)) × ℝ ↦ f₀ (q.1.2, q.2)) :=
      hf₀_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact hf₀_comp.mul (Continuous.stronglyMeasurable (by fun_prop))
  have h_ae_z : ∀ᵐ z : EuclideanSpace ℂ (Fin n) ∂volume, ∀ᵐ t : ℝ ∂volume, f ⟨z, t⟩ = f₀ (z, t) :=
    Measure.ae_ae_of_ae_prod hf₀_ae
  have hH_ae : ∀ lam : ℝ, h lam =ᵐ[volume] H lam := fun lam ↦
    h_ae_z.mono fun z hz ↦ integral_congr_ae (hz.mono fun t ht ↦ by dsimp only; rw [ht])
  let φ : ℝ → ℝ≥0∞ := fun lam ↦ ∫⁻ z : EuclideanSpace ℂ (Fin n), ‖H lam z‖ₑ ^ 2
  have hφ_meas : Measurable φ :=
    Measurable.lintegral_prod_right' (hH_sm.measurable.eNorm.pow_const 2)
  have hlint : (∫⁻ lam : ℝ, φ lam) =
      ENNReal.ofReal (2 * Real.pi * ∫ x : CRHeisenberg n, ‖f x‖ ^ 2 ∂μ) := by
    dsimp only [φ]
    rw [lintegral_lintegral_swap (hH_sm.measurable.eNorm.pow_const 2).aemeasurable]
    have hinner_z : ∀ᵐ z : EuclideanSpace ℂ (Fin n) ∂volume,
        (∫⁻ lam : ℝ, ‖H lam z‖ₑ ^ 2) =
          ENNReal.ofReal (2 * Real.pi * ∫ t : ℝ, ‖f ⟨z, t⟩‖ ^ 2) := by
      filter_upwards [h_ae_z, hf1_prod.prod_right_ae, hf2_prod_sq.prod_right_ae]
        with z hz hz1 hz2
      have hHz_eq : ∀ lam : ℝ, H lam z =
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier (fun t : ℝ ↦ f ⟨z, t⟩) (-lam) :=
        fun lam ↦ by
          have hEq : H lam z =
              ∫ t : ℝ, f ⟨z, t⟩ * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) :=
            (integral_congr_ae (hz.mono fun t ht ↦ by rw [ht])).symm
          rw [hEq, vertFourier_eq_sqrt_two_pi_bochnerFourier]
      have hz_mem : MemLp (fun t : ℝ ↦ f ⟨z, t⟩) 2 volume :=
        (memLp_two_iff_integrable_sq_norm hz1.aestronglyMeasurable).mpr hz2
      have hBF2 := hz1.memLp_bochnerFourier_two hz_mem
      have hBF_sq : Integrable (fun ξ : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ f ⟨z, t⟩) ξ‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hBF2.aestronglyMeasurable).mp hBF2
      have hHz_sq_fn : (fun lam : ℝ ↦ ‖H lam z‖ ^ 2) =
          fun lam ↦ (2 * Real.pi) * ‖bochnerFourier (fun t : ℝ ↦ f ⟨z, t⟩) (-lam)‖ ^ 2 := by
        ext lam
        rw [hHz_eq lam, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity)]
      have hHz_sq_int : Integrable (fun lam : ℝ ↦ ‖H lam z‖ ^ 2) volume := by
        rw [hHz_sq_fn]; exact hBF_sq.comp_neg.const_mul (2 * Real.pi)
      have hHz_int_val : ∫ lam : ℝ, ‖H lam z‖ ^ 2 = 2 * Real.pi * ∫ t : ℝ, ‖f ⟨z, t⟩‖ ^ 2 := by
        rw [hHz_sq_fn, integral_const_mul,
          integral_neg_eq_self (fun ξ : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ f ⟨z, t⟩) ξ‖ ^ 2) volume,
          hz1.integral_norm_sq_bochnerFourier_eq hz_mem]
      rw [← hHz_int_val,
        ofReal_integral_eq_lintegral_ofReal hHz_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun lam ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    rw [lintegral_congr_ae hinner_z]
    have hint_inner : Integrable
        (fun z : EuclideanSpace ℂ (Fin n) ↦ 2 * Real.pi * ∫ t : ℝ, ‖f ⟨z, t⟩‖ ^ 2) volume :=
      hf2_prod_sq.integral_prod_left.const_mul (2 * Real.pi)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inner
        (.of_forall fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
      integral_const_mul, ← integral_prod _ hf2_prod_sq]
    congr 2
    exact (measurePreserving_homeomorphProd_symm n).integral_comp'
      (f := (homeomorphProd n).symm.toMeasurableEquiv) (g := fun x : CRHeisenberg n ↦ ‖f x‖ ^ 2)
  have hfin : ∀ᵐ lam : ℝ ∂volume, φ lam < ∞ := ae_lt_top hφ_meas (hlint ▸ ENNReal.ofReal_ne_top)
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by
    rw [ae_iff]
    have hset : {lam : ℝ | ¬ lam ≠ 0} = {0} := by ext lam; simp
    rw [hset]; exact measure_singleton 0
  refine ⟨φ, hφ_meas, hlint, ?_⟩
  filter_upwards [hfin, hne0] with lam hlam_fin hlam_ne
  have hh1 : Integrable (h lam) volume :=
    (integrable_vertFourierIntegrand lam hf1).integral_prod_left
  have hh_sq_int : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖h lam z‖ ^ 2) volume := by
    refine ⟨hh1.aestronglyMeasurable.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (∫⁻ z : EuclideanSpace ℂ (Fin n), ‖‖h lam z‖ ^ 2‖ₑ) = φ lam := by
      refine lintegral_congr_ae ((hH_ae lam).mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      rw [hz, Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    rw [hcongr]; exact hlam_fin
  have hh2 : MemLp (h lam) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hh1.aestronglyMeasurable).mpr hh_sq_int
  have hφ_toReal : (φ lam).toReal = ∫ z : EuclideanSpace ℂ (Fin n), ‖h lam z‖ ^ 2 := by
    have hcongr : φ lam = ENNReal.ofReal (∫ z : EuclideanSpace ℂ (Fin n), ‖h lam z‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae ((hH_ae lam).mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      rw [hz, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    rw [hcongr, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hF_eq : heisenbergFourierTransform lam n f = weylTransform lam n (h lam) :=
    heisenbergFourierTransform_eq_weylTransform lam n hf1
  have hHS : (heisenbergFourierTransform lam n f).IsHilbertSchmidt := by
    rw [hF_eq]; exact isHilbertSchmidt_weylTransform hlam_ne hh1 hh2
  have hnorm_sq : (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 =
      (Real.pi / (2 * |lam|)) ^ n * (φ lam).toReal := by
    rw [hF_eq, hilbertSchmidtNorm_sq_weylTransform hlam_ne hh1 hh2, hφ_toReal]
  have hweighted : (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n =
      (Real.pi / 2) ^ n * (φ lam).toReal := by
    rw [hnorm_sq, mul_right_comm, ← mul_pow]
    congr 2
    have habs_ne : |lam| ≠ 0 := abs_ne_zero.mpr hlam_ne
    field_simp [habs_ne]
  exact ⟨hlam_fin, hHS, hnorm_sq, hweighted⟩

/-- Almost-everywhere Hilbert–Schmidt property of
`PaperLib.CRHeisenberg.heisenbergFourierTransform` for
$f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$. -/
theorem ae_isHilbertSchmidt_heisenbergFourierTransform {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ∀ᵐ lam : ℝ ∂volume, (heisenbergFourierTransform lam n f).IsHilbertSchmidt := by
  obtain ⟨_, _, _, hae⟩ := heisenberg_vertFourier_data hf1 hf2
  exact hae.mono fun _ h ↦ h.2.1

/-- Almost-everywhere strong measurability of
`lam ↦ (heisenbergFourierTransform lam n f).hilbertSchmidtNorm` for
$f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$. -/
theorem aestronglyMeasurable_hilbertSchmidtNorm_heisenbergFourierTransform {n : ℕ}
    {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    AEStronglyMeasurable (fun lam : ℝ ↦ (heisenbergFourierTransform lam n f).hilbertSchmidtNorm)
      volume := by
  obtain ⟨φ, hφ_meas, _, hae⟩ := heisenberg_vertFourier_data hf1 hf2
  have hg_meas : Measurable (fun lam : ℝ ↦
      Real.sqrt ((Real.pi / (2 * |lam|)) ^ n * (φ lam).toReal)) :=
    Real.continuous_sqrt.measurable.comp
      (((measurable_const.div (measurable_const.mul continuous_abs.measurable)).pow_const n).mul
        hφ_meas.ennreal_toReal)
  refine hg_meas.aestronglyMeasurable.congr (hae.mono fun lam h ↦ ?_)
  dsimp only
  rw [← h.2.2.1, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]

/-- Integrability of the Plancherel integrand
`lam ↦ (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n` for
$f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$. -/
theorem integrable_hilbertSchmidtNorm_sq_heisenbergFourierTransform {n : ℕ}
    {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable
      (fun lam : ℝ ↦ (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n)
      volume := by
  obtain ⟨φ, hφ_meas, hlint, hae⟩ := heisenberg_vertFourier_data hf1 hf2
  have hφ_int : Integrable (fun lam : ℝ ↦ (φ lam).toReal) volume := by
    refine ⟨hφ_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (∫⁻ lam : ℝ, ‖(φ lam).toReal‖ₑ) = ∫⁻ lam : ℝ, φ lam := by
      refine lintegral_congr_ae (hae.mono fun lam h ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.1.ne]
    rw [hcongr, hlint]
    exact ENNReal.ofReal_lt_top
  exact (hφ_int.const_mul ((Real.pi / 2) ^ n)).congr (hae.mono fun _ h ↦ h.2.2.2.symm)

/-- **Heisenberg Plancherel Theorem**: for every `n : ℕ` and
$f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$,
$$\int_{\mathbb{H}^n} \|f(x)\|^2 \, dx = \frac{2^n}{2 \pi^{n+1}} \int_{\mathbb{R}}
\|\mathcal{F}(f)(\lambda)\|_{\mathrm{HS}}^2 \, |\lambda|^n \, d\lambda.$$ -/
theorem heisenberg_plancherel {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ∫ x : CRHeisenberg n, ‖f x‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ((2 : ℝ) ^ n / (2 * Real.pi ^ (n + 1))) *
        ∫ lam : ℝ, (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n := by
  obtain ⟨φ, hφ_meas, hlint, hae⟩ := heisenberg_vertFourier_data hf1 hf2
  have hφ_int : Integrable (fun lam : ℝ ↦ (φ lam).toReal) volume := by
    refine ⟨hφ_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (∫⁻ lam : ℝ, ‖(φ lam).toReal‖ₑ) = ∫⁻ lam : ℝ, φ lam := by
      refine lintegral_congr_ae (hae.mono fun lam h ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.1.ne]
    rw [hcongr, hlint]
    exact ENNReal.ofReal_lt_top
  have hφ_eval : (∫ lam : ℝ, (φ lam).toReal) =
      2 * Real.pi * ∫ x : CRHeisenberg n, ‖f x‖ ^ 2
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
    have hofReal : ENNReal.ofReal (∫ lam : ℝ, (φ lam).toReal) =
        ENNReal.ofReal (2 * Real.pi * ∫ x : CRHeisenberg n, ‖f x‖ ^ 2
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        ← hlint]
      refine lintegral_congr_ae (hae.mono fun lam h ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_toReal h.1.ne]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hofReal
  rw [integral_congr_ae (hae.mono fun _ h ↦ h.2.2.2), integral_const_mul, hφ_eval,
    ← mul_assoc, ← mul_assoc]
  have hconst :
      ((2 : ℝ) ^ n / (2 * Real.pi ^ (n + 1))) * (Real.pi / 2) ^ n * (2 * Real.pi) = 1 := by
    rw [div_pow, pow_succ]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hpi : Real.pi ^ n ≠ 0 := by positivity
    field_simp [h2, hpi, Real.pi_pos.ne']
  rw [hconst, one_mul]

/-- **Heisenberg Plancherel Theorem (`1 ≤ n` form)**: for `1 ≤ n` and
$f \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$,
$$\int_{\mathbb{H}^n} \|f(x)\|^2 \, dx = \frac{2^{n-1}}{\pi^{n+1}} \int_{\mathbb{R}}
\|\mathcal{F}(f)(\lambda)\|_{\mathrm{HS}}^2 \, |\lambda|^n \, d\lambda.$$ -/
theorem heisenberg_plancherel_of_one_le {n : ℕ} (hn : 1 ≤ n) {f : CRHeisenberg n → ℂ}
    (hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ∫ x : CRHeisenberg n, ‖f x‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ((2 : ℝ) ^ (n - 1) / Real.pi ^ (n + 1)) *
        ∫ lam : ℝ, (heisenbergFourierTransform lam n f).hilbertSchmidtNorm ^ 2 * |lam| ^ n := by
  rw [heisenberg_plancherel hf1 hf2]
  congr 1
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  rw [hpow]
  have hpi : Real.pi ^ (n + 1) ≠ 0 := by positivity
  field_simp [hpi]

end HeisenbergPlancherel

/-! ### 5. Concrete Non-Vacuity Witness on `CRHeisenberg 1` -/

section GaussianWitness

/-- Concrete intended-domain non-vacuity witness for the Heisenberg Plancherel theorem on
`CRHeisenberg 1`: the Gaussian `f(z, t) = exp (-(‖z‖ ^ 2 + t ^ 2))` belongs to
$L^1(\mathbb{H}^1) \cap L^2(\mathbb{H}^1)$, has strictly positive squared $L^2$ norm
$(\pi / 2) \sqrt{\pi / 2}$, and satisfies the Plancherel identity with both sides equal to
$(\pi / 2) \sqrt{\pi / 2}$. -/
theorem heisenberg_plancherel_gaussian_one :
    let f : CRHeisenberg 1 → ℂ := fun x ↦
      Complex.exp (-((‖x.horiz‖ ^ 2 + x.vert ^ 2 : ℝ) : ℂ))
    Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ∧
    MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ∧
    0 < ∫ x : CRHeisenberg 1, ‖f x‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) ∧
    ∫ x : CRHeisenberg 1, ‖f x‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) =
      (Real.pi / 2) * Real.sqrt (Real.pi / 2) ∧
    ((2 : ℝ) ^ 1 / (2 * Real.pi ^ (1 + 1))) *
      ∫ lam : ℝ, (heisenbergFourierTransform lam 1 f).hilbertSchmidtNorm ^ 2 * |lam| ^ 1 =
      (Real.pi / 2) * Real.sqrt (Real.pi / 2) := by
  let φ : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ))
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (-((t ^ 2 : ℝ) : ℂ))
  let f : CRHeisenberg 1 → ℂ := fun x ↦ Complex.exp (-((‖x.horiz‖ ^ 2 + x.vert ^ 2 : ℝ) : ℂ))
  have hf_eq : f = fun x ↦ φ x.horiz * ψ x.vert := by
    ext x; simp only [f, φ, ψ, ← Complex.exp_add]; congr 1; push_cast; ring
  have hgauss_C : ∀ {c : ℝ}, 0 < c →
      Integrable (fun z : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-c * ‖z‖ ^ 2)) volume ∧
      (∫ z : EuclideanSpace ℂ (Fin 1), Real.exp (-c * ‖z‖ ^ 2)) = Real.pi / c := by
    intro c hc
    have : Fact (0 < c) := ⟨hc⟩
    have hpi_int : Integrable (fun w : Fin 1 → ℂ ↦ Real.exp (-c * ∑ j : Fin 1, ‖w j‖ ^ 2))
        volume := by
      simpa using (integrable_gaussianPiMeasure_iff (F := fun _ : Fin 1 → ℂ ↦ (1 : ℝ)) hc).mp
        (integrable_const (1 : ℝ) (μ := gaussianPiMeasure c 1))
    have hE_int : Integrable (fun z : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-c * ‖z‖ ^ 2)) volume :=
      ((measurePreserving_ofLp_complex 1).integrable_comp_of_integrable hpi_int).congr
        (.of_forall fun z ↦ by simp [EuclideanSpace.norm_sq_eq])
    refine ⟨hE_int, ?_⟩
    have hl := lintegral_gaussian_euclidean hc 1
    rw [← ofReal_integral_eq_lintegral_ofReal hE_int (.of_forall fun _ ↦ Real.exp_nonneg _),
      pow_one] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (by positivity)).mp hl
  have hφ_int : Integrable φ volume := by
    refine (hgauss_C zero_lt_one).1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun z ↦ ?_)
    dsimp only [φ]
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    simp
  have hψ_int : Integrable ψ volume := by
    refine (integrable_exp_neg_mul_sq zero_lt_one).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
    dsimp only [ψ]
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    simp
  have hf1 : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) := by
    rw [hf_eq]
    exact (measurePreserving_homeomorphProd 1).integrable_comp_of_integrable
      (hφ_int.mul_prod hψ_int)
  have hφ_sq : Integrable (fun z : EuclideanSpace ℂ (Fin 1) ↦ ‖φ z‖ ^ 2) volume ∧
      (∫ z : EuclideanSpace ℂ (Fin 1), ‖φ z‖ ^ 2) = Real.pi / 2 := by
    have hfn : (fun z : EuclideanSpace ℂ (Fin 1) ↦ ‖φ z‖ ^ 2) =
        fun z ↦ Real.exp (-2 * ‖z‖ ^ 2) := by
      ext z
      dsimp only [φ]
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hfn]; exact hgauss_C zero_lt_two
  have hψ_sq : Integrable (fun t : ℝ ↦ ‖ψ t‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖ψ t‖ ^ 2) = Real.sqrt (Real.pi / 2) := by
    have hfn : (fun t : ℝ ↦ ‖ψ t‖ ^ 2) = fun t ↦ Real.exp (-2 * t ^ 2) := by
      ext t
      dsimp only [ψ]
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hfn]; exact ⟨integrable_exp_neg_mul_sq zero_lt_two, integral_gaussian 2⟩
  have hf_sq_int : Integrable (fun x : CRHeisenberg 1 ↦ ‖f x‖ ^ 2)
      (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) := by
    have hcomp := (measurePreserving_homeomorphProd 1).integrable_comp_of_integrable
      (hφ_sq.1.mul_prod hψ_sq.1)
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, homeomorphProd_apply]
    rw [hf_eq, norm_mul, mul_pow]
  have hf2 : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) :=
    (memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable).mpr hf_sq_int
  have hL2_val : ∫ x : CRHeisenberg 1, ‖f x‖ ^ 2
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) =
      (Real.pi / 2) * Real.sqrt (Real.pi / 2) := by
    rw [← (measurePreserving_homeomorphProd_symm 1).integral_comp'
      (f := (homeomorphProd 1).symm.toMeasurableEquiv)]
    simp only [Homeomorph.toMeasurableEquiv_coe]
    have hfn : (fun p : EuclideanSpace ℂ (Fin 1) × ℝ ↦ ‖f ((homeomorphProd 1).symm p)‖ ^ 2) =
        fun p ↦ ‖φ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 := by
      ext p; simp [hf_eq, mul_pow]
    rw [hfn, integral_prod_mul (fun z ↦ ‖φ z‖ ^ 2) (fun t ↦ ‖ψ t‖ ^ 2), hφ_sq.2, hψ_sq.2]
  refine ⟨hf1, hf2, ?_, hL2_val, ?_⟩
  · rw [hL2_val]; positivity
  · rw [← heisenberg_plancherel hf1 hf2, hL2_val]

end GaussianWitness

end PaperLib.CRHeisenberg
