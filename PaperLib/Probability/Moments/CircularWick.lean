module

public import PaperLib.Probability.Distributions.WickComplex
public import PaperLib.Probability.Moments.Isserlis
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Arbitrary-Order Circular Wick Formula and Finite-Index Isserlis Bridges

This module establishes the arbitrary-order circularly symmetric complex Wick (permanent) formula
for centered proper complex Gaussian distributions
`TauCeti.Probability.properComplexGaussianMeasure 0 C` (`C.PosSemidef`), allowing repeated indices
`i : Fin m → ι` and `j : Fin n → ι`:
- Integrability of arbitrary finite mixed products `(∏ p, z (i p)) * ∏ q, star (z (j q))`
  without requiring `C.PosSemidef`.
- Vanishing of unbalanced mixed products when `m ≠ n`.
- Permanent evaluation `∫ z, (∏ p, z (i p)) * ∏ q, star (z (j q)) = (Matrix.of ...).permanent`
  and its explicit permutation-sum expansion `∑ σ : Equiv.Perm (Fin m), ∏ p, C (i p) (j (σ p))`.
- `ProbabilityTheory.HasLaw` pushforward variants for arbitrary measurable spaces.
- Finite-index (`Fin k → ι`) bridges for the real centered Gaussian Isserlis formula.
- Concrete two-dimensional positive-semidefinite and non-positive-semidefinite witnesses.

## Main declarations

- `ProbabilityTheory.integrable_prod_mul_star_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_prod_mul_star_properComplexGaussianMeasure_of_ne`,
  `ProbabilityTheory.integral_prod_mul_star_properComplexGaussianMeasure_eq_permanent`,
  `ProbabilityTheory.integral_prod_mul_star_properComplexGaussianMeasure_eq_sum_perm`
- `ProbabilityTheory.integrable_prod_mul_star_of_hasLaw_properComplexGaussian_zero`,
  `ProbabilityTheory.integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_of_ne`,
  `ProbabilityTheory.integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_eq_permanent`,
  `ProbabilityTheory.integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_eq_sum_perm`
- `ProbabilityTheory.integrable_prod_eval_fin_multivariateGaussian_zero`,
  `ProbabilityTheory.integral_prod_eval_fin_multivariateGaussian_zero_of_odd`,
  `ProbabilityTheory.integral_prod_eval_fin_multivariateGaussian_zero`
- `ProbabilityTheory.integral_prod_mul_star_finTwo_witness`,
  `ProbabilityTheory.not_posSemidef_neg_one_finOne_witness`
-/

public section

noncomputable section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators ComplexOrder MatrixOrder

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

/-! ### 1. Reduction from `properComplexGaussianMeasure 0 C` to `stdRealGaussianPi` -/

section Helpers

private lemma map_stdRealGaussianPi_eq_multivariateGaussian_zero {α : Type*}
    [Fintype α] [DecidableEq α] (S : Matrix α α ℝ) (e : α ≃ Fin (Fintype.card α)) :
    (stdRealGaussianPi (Fintype.card α)).map
        (fun g : Fin (Fintype.card α) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 (g ∘ e))) =
      multivariateGaussian 0 S := by
  have hpi : (stdRealGaussianPi (Fintype.card α)).map
      (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e.symm) =
      Measure.pi (fun _ : α ↦ gaussianReal 0 1) := by
    rw [stdRealGaussianPi_def]
    exact Measure.pi_map_piCongrLeft e.symm (μ := fun _ : α ↦ gaussianReal 0 1)
  have hfn : (fun g : Fin (Fintype.card α) → ℝ ↦ g ∘ e) =
      (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e.symm) := by
    ext g i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcomp :
      (fun g : Fin (Fintype.card α) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 (g ∘ e))) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ∘ (toLp 2) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e.symm) := by
    ext g; simp [Function.comp_def, ← hfn]
  rw [hcomp, ← Measure.map_map (by fun_prop) (Measurable.comp (by fun_prop) (by fun_prop)),
    ← Measure.map_map (by fun_prop) (by fun_prop), hpi, map_pi_eq_stdGaussian,
    ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

private def complexGaussianPushMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι))) :
    (Fin (Fintype.card (ι ⊕ ι)) → ℝ) → (ι → ℂ) :=
  fun g ↦ (complexToRealEuclidean ι).symm
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C))
      (toLp 2 (g ∘ e)))

private lemma continuous_complexGaussianPushMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι))) :
    Continuous (complexGaussianPushMap C e) := by
  unfold complexGaussianPushMap
  have hpi : Continuous (fun g : Fin (Fintype.card (ι ⊕ ι)) → ℝ ↦ g ∘ e) :=
    continuous_pi fun a ↦ continuous_apply (e a)
  exact (complexToRealEuclidean ι).symm.continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (complexGaussianRealCovariance C))).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : ι ⊕ ι ↦ ℝ)).comp hpi))

private lemma map_stdRealGaussianPi_eq_properComplexGaussianMeasure_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ)
    (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι))) :
    (stdRealGaussianPi (Fintype.card (ι ⊕ ι))).map (complexGaussianPushMap C e) =
      properComplexGaussianMeasure 0 C := by
  have hcomp : complexGaussianPushMap C e =
      (complexToRealEuclidean ι).symm ∘
        (fun g : Fin (Fintype.card (ι ⊕ ι)) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C))
            (toLp 2 (g ∘ e))) := rfl
  have hmeas : Measurable (fun g : Fin (Fintype.card (ι ⊕ ι)) → ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C))
        (toLp 2 (g ∘ e))) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (complexGaussianRealCovariance C))).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : ι ⊕ ι ↦ ℝ)).comp
        (continuous_pi fun a ↦ continuous_apply (e a)))).measurable
  rw [hcomp, ← Measure.map_map (complexToRealEuclidean ι).symm.continuous.measurable hmeas,
    map_stdRealGaussianPi_eq_multivariateGaussian_zero, properComplexGaussianMeasure_def,
    map_zero]

private def cXCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {m : ℕ} (i : Fin m → ι) (p : Fin m) (c : Fin (Fintype.card (ι ⊕ ι))) : ℂ :=
  let R := CFC.sqrt (complexGaussianRealCovariance C)
  (R (Sum.inl (i p)) (e.symm c) : ℂ) +
    Complex.I * (R (Sum.inr (i p)) (e.symm c) : ℂ)

private def cYCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {n : ℕ} (j : Fin n → ι) (q : Fin n) (c : Fin (Fintype.card (ι ⊕ ι))) : ℂ :=
  let R := CFC.sqrt (complexGaussianRealCovariance C)
  (R (Sum.inl (j q)) (e.symm c) : ℂ) -
    Complex.I * (R (Sum.inr (j q)) (e.symm c) : ℂ)

private lemma complexGaussianPushMap_eval_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {m : ℕ} (i : Fin m → ι) (p : Fin m) (g : Fin (Fintype.card (ι ⊕ ι)) → ℝ) :
    complexGaussianPushMap C e g (i p) =
      ∑ c : Fin (Fintype.card (ι ⊕ ι)), cXCoeff C e i p c * (g c : ℂ) := by
  let R := CFC.sqrt (complexGaussianRealCovariance C)
  have hcoord (u : ι ⊕ ι) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e)) u : ℝ) : ℂ) =
        ∑ c : Fin (Fintype.card (ι ⊕ ι)), (R u (e.symm c) : ℂ) * (g c : ℂ) := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e _ (fun c ↦ (R u (e.symm c) : ℂ) * (g c : ℂ)) fun a ↦ by simp
  dsimp only [complexGaussianPushMap]
  rw [complexToRealEuclidean_symm_apply, hcoord (Sum.inl (i p)), hcoord (Sum.inr (i p)),
    mul_comm _ Complex.I, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [cXCoeff]; ring

private lemma star_complexGaussianPushMap_eval_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {n : ℕ} (j : Fin n → ι) (q : Fin n) (g : Fin (Fintype.card (ι ⊕ ι)) → ℝ) :
    star (complexGaussianPushMap C e g (j q)) =
      ∑ c : Fin (Fintype.card (ι ⊕ ι)), cYCoeff C e j q c * (g c : ℂ) := by
  let R := CFC.sqrt (complexGaussianRealCovariance C)
  have hcoord (u : ι ⊕ ι) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 (g ∘ e)) u : ℝ) : ℂ) =
        ∑ c : Fin (Fintype.card (ι ⊕ ι)), (R u (e.symm c) : ℂ) * (g c : ℂ) := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e _ (fun c ↦ (R u (e.symm c) : ℂ) * (g c : ℂ)) fun a ↦ by simp
  dsimp only [complexGaussianPushMap]
  rw [complexToRealEuclidean_symm_apply, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, hcoord (Sum.inl (j q)),
    hcoord (Sum.inr (j q)), mul_neg, ← sub_eq_add_neg, mul_comm _ Complex.I, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [cYCoeff]; ring

private lemma matrix_sum_mul_eq {α : Type*} [Fintype α]
    (R S : Matrix α α ℝ) (hR_symm : R.IsSymm) (hR_sq : R * R = S)
    (e : α ≃ Fin (Fintype.card α)) (u v : α) :
    ∑ c : Fin (Fintype.card α), (R u (e.symm c) : ℂ) * (R v (e.symm c) : ℂ) =
      (S u v : ℂ) := by
  exact_mod_cast (calc
    ∑ c : Fin (Fintype.card α), R u (e.symm c) * R v (e.symm c)
        = ∑ a : α, R u a * R v a :=
          Fintype.sum_equiv e.symm _ (fun a ↦ R u a * R v a) fun _ ↦ rfl
    _ = ∑ a : α, R u a * R a v :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hR_symm.apply v a]
    _ = (R * R) u v := Matrix.mul_apply.symm
    _ = S u v := by rw [hR_sq])

private def cCovSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  CFC.sqrt (complexGaussianRealCovariance C)

private lemma sum_sqrt_complexGaussianRealCovariance_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    (u v : ι ⊕ ι) :
    ∑ c : Fin (Fintype.card (ι ⊕ ι)),
      ((cCovSqrt C u (e.symm c) : ℝ) : ℂ) * ((cCovSqrt C v (e.symm c) : ℝ) : ℂ) =
      (complexGaussianRealCovariance C u v : ℂ) := by
  let S := complexGaussianRealCovariance C
  let R := cCovSqrt C
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  exact matrix_sum_mul_eq R S hR_symm hR_sq e u v

private lemma sum_cXCoeff_mul_cXCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {m : ℕ} (i : Fin m → ι) (p p' : Fin m) :
    ∑ c : Fin (Fintype.card (ι ⊕ ι)), cXCoeff C e i p c * cXCoeff C e i p' c = 0 := by
  let R := cCovSqrt C
  have hpair := sum_sqrt_complexGaussianRealCovariance_mul hC e
  have hexp : ∀ c, cXCoeff C e i p c * cXCoeff C e i p' c =
      (R (Sum.inl (i p)) (e.symm c) : ℂ) * (R (Sum.inl (i p')) (e.symm c) : ℂ) -
        (R (Sum.inr (i p)) (e.symm c) : ℂ) * (R (Sum.inr (i p')) (e.symm c) : ℂ) +
      (Complex.I *
          ((R (Sum.inl (i p)) (e.symm c) : ℂ) * (R (Sum.inr (i p')) (e.symm c) : ℂ)) +
        Complex.I *
          ((R (Sum.inr (i p)) (e.symm c) : ℂ) *
            (R (Sum.inl (i p')) (e.symm c) : ℂ))) := fun c ↦ by
    dsimp only [cXCoeff, R, cCovSqrt]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hpair (Sum.inl (i p)) (Sum.inl (i p')), hpair (Sum.inr (i p)) (Sum.inr (i p')),
    hpair (Sum.inl (i p)) (Sum.inr (i p')), hpair (Sum.inr (i p)) (Sum.inl (i p'))]
  simp only [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl]
  push_cast; ring

private lemma sum_cYCoeff_mul_cYCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {n : ℕ} (j : Fin n → ι) (q q' : Fin n) :
    ∑ c : Fin (Fintype.card (ι ⊕ ι)), cYCoeff C e j q c * cYCoeff C e j q' c = 0 := by
  let R := cCovSqrt C
  have hpair := sum_sqrt_complexGaussianRealCovariance_mul hC e
  have hexp : ∀ c, cYCoeff C e j q c * cYCoeff C e j q' c =
      (R (Sum.inl (j q)) (e.symm c) : ℂ) * (R (Sum.inl (j q')) (e.symm c) : ℂ) -
        (R (Sum.inr (j q)) (e.symm c) : ℂ) * (R (Sum.inr (j q')) (e.symm c) : ℂ) -
      (Complex.I *
          ((R (Sum.inl (j q)) (e.symm c) : ℂ) * (R (Sum.inr (j q')) (e.symm c) : ℂ)) +
        Complex.I *
          ((R (Sum.inr (j q)) (e.symm c) : ℂ) *
            (R (Sum.inl (j q')) (e.symm c) : ℂ))) := fun c ↦ by
    dsimp only [cYCoeff, R, cCovSqrt]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpair (Sum.inl (j q)) (Sum.inl (j q')), hpair (Sum.inr (j q)) (Sum.inr (j q')),
    hpair (Sum.inl (j q)) (Sum.inr (j q')), hpair (Sum.inr (j q)) (Sum.inl (j q'))]
  simp only [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl]
  push_cast; ring

private lemma sum_cXCoeff_mul_cYCoeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (e : (ι ⊕ ι) ≃ Fin (Fintype.card (ι ⊕ ι)))
    {m n : ℕ} (i : Fin m → ι) (j : Fin n → ι) (p : Fin m) (q : Fin n) :
    ∑ c : Fin (Fintype.card (ι ⊕ ι)), cXCoeff C e i p c * cYCoeff C e j q c = C (i p) (j q) := by
  let R := cCovSqrt C
  have hpair := sum_sqrt_complexGaussianRealCovariance_mul hC e
  have hexp : ∀ c, cXCoeff C e i p c * cYCoeff C e j q c =
      (R (Sum.inl (i p)) (e.symm c) : ℂ) * (R (Sum.inl (j q)) (e.symm c) : ℂ) +
        (R (Sum.inr (i p)) (e.symm c) : ℂ) * (R (Sum.inr (j q)) (e.symm c) : ℂ) +
      (Complex.I *
          ((R (Sum.inr (i p)) (e.symm c) : ℂ) * (R (Sum.inl (j q)) (e.symm c) : ℂ)) -
        Complex.I *
          ((R (Sum.inl (i p)) (e.symm c) : ℂ) * (R (Sum.inr (j q)) (e.symm c) : ℂ))) := fun c ↦ by
    dsimp only [cXCoeff, cYCoeff, R, cCovSqrt]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hpair (Sum.inl (i p)) (Sum.inl (j q)), hpair (Sum.inr (i p)) (Sum.inr (j q)),
    hpair (Sum.inr (i p)) (Sum.inl (j q)), hpair (Sum.inl (i p)) (Sum.inr (j q))]
  simp only [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inl_inr]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]; ring

private lemma permanent_univ_submatrix_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.of fun p : (Finset.univ : Finset (Fin m)) ↦
      fun q : (Finset.univ : Finset (Fin m)) ↦ M p.1 q.1).permanent = M.permanent := by
  let eU : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    ⟨Subtype.val, fun p ↦ ⟨p, Finset.mem_univ p⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  simp only [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr eU) _ _ fun σ ↦ ?_
  exact Fintype.prod_equiv eU _ _ fun p ↦ by simp [eU]

end Helpers

/-! ### 2. Circular Complex Wick Formula on `properComplexGaussianMeasure 0 C` -/

section CircularWick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any finite mixed coordinate product `(∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))`
is integrable under `TauCeti.Probability.properComplexGaussianMeasure 0 C` for every covariance
parameter `C : Matrix ι ι ℂ` (including singular and invalid matrices). -/
theorem integrable_prod_mul_star_properComplexGaussianMeasure (C : Matrix ι ι ℂ)
    {m n : ℕ} (i : Fin m → ι) (j : Fin n → ι) :
    Integrable
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q)))
      (properComplexGaussianMeasure 0 C) := by
  let e := Fintype.equivFin (ι ⊕ ι)
  let cSum : Fin (m + n) → Fin (Fintype.card (ι ⊕ ι)) → ℂ :=
    Fin.addCases (cXCoeff C e i) (cYCoeff C e j)
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))) := by
    fun_prop
  rw [← map_stdRealGaussianPi_eq_properComplexGaussianMeasure_zero C e,
    integrable_map_measure hcont.aestronglyMeasurable
      (continuous_complexGaussianPushMap C e).measurable.aemeasurable]
  refine (integrable_prod_linForm_stdRealGaussianPi cSum).congr (ae_of_all _ fun g ↦ ?_)
  simp only [Function.comp_def, Fin.prod_univ_add, linForm_apply, cSum]
  congr 1
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simpa only [Fin.addCases_left] using (complexGaussianPushMap_eval_eq_sum C e i p g).symm
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    simpa only [Fin.addCases_right] using (star_complexGaussianPushMap_eval_eq_sum C e j q g).symm

/-- **Circular complex Wick vanishing for unequal degrees**: if `C.PosSemidef` and `m ≠ n`, then
`∫ z, (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q)) ∂(properComplexGaussianMeasure 0 C)`
equals `0`. -/
theorem integral_prod_mul_star_properComplexGaussianMeasure_of_ne {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {m n : ℕ} (hne : m ≠ n) (i : Fin m → ι) (j : Fin n → ι) :
    ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))
        ∂(properComplexGaussianMeasure 0 C) = 0 := by
  let e := Fintype.equivFin (ι ⊕ ι)
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))) := by
    fun_prop
  have hrew :
      (fun g : Fin (Fintype.card (ι ⊕ ι)) → ℝ ↦
        (∏ p : Fin m, complexGaussianPushMap C e g (i p)) *
          ∏ q : Fin n, star (complexGaussianPushMap C e g (j q))) =
      fun g ↦ (∏ p ∈ (Finset.univ : Finset (Fin m)),
          ∑ c : Fin (Fintype.card (ι ⊕ ι)), cXCoeff C e i p c * (g c : ℂ)) *
        (∏ q ∈ (Finset.univ : Finset (Fin n)),
          ∑ c : Fin (Fintype.card (ι ⊕ ι)), cYCoeff C e j q c * (g c : ℂ)) := by
    ext g
    congr 1
    · exact Finset.prod_congr rfl fun p _ ↦ complexGaussianPushMap_eval_eq_sum C e i p g
    · exact Finset.prod_congr rfl fun q _ ↦ star_complexGaussianPushMap_eval_eq_sum C e j q g
  rw [← map_stdRealGaussianPi_eq_properComplexGaussianMeasure_zero C e,
    integral_map (continuous_complexGaussianPushMap C e).measurable.aemeasurable
      hcont.aestronglyMeasurable,
    show (fun g ↦ ((fun z : ι → ℂ ↦
        (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q)))
        (complexGaussianPushMap C e g))) =
      fun g ↦ (∏ p : Fin m, complexGaussianPushMap C e g (i p)) *
        ∏ q : Fin n, star (complexGaussianPushMap C e g (j q)) from rfl,
    hrew]
  exact integral_mul_prod_linForm_eq_zero_of_card_ne (cXCoeff C e i) (cYCoeff C e j)
    (sum_cXCoeff_mul_cXCoeff_eq_zero hC e i) (sum_cYCoeff_mul_cYCoeff_eq_zero hC e j)
    Finset.univ Finset.univ (by simpa using hne)

/-- **Circular complex Wick permanent formula**: if `C.PosSemidef` and `i, j : Fin m → ι`, then
`∫ z, (∏ p, z (i p)) * ∏ q, star (z (j q)) ∂(properComplexGaussianMeasure 0 C)` equals the
permanent of the `Fin m × Fin m` matrix `(p, q) ↦ C (i p) (j q)`. -/
theorem integral_prod_mul_star_properComplexGaussianMeasure_eq_permanent {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {m : ℕ} (i j : Fin m → ι) :
    ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))
        ∂(properComplexGaussianMeasure 0 C) =
      (Matrix.of fun p q : Fin m ↦ C (i p) (j q)).permanent := by
  let e := Fintype.equivFin (ι ⊕ ι)
  let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q : Fin m ↦ C (i p) (j q)
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))) := by
    fun_prop
  have hrew :
      (fun g : Fin (Fintype.card (ι ⊕ ι)) → ℝ ↦
        (∏ p : Fin m, complexGaussianPushMap C e g (i p)) *
          ∏ q : Fin m, star (complexGaussianPushMap C e g (j q))) =
      fun g ↦ (∏ p ∈ (Finset.univ : Finset (Fin m)),
          ∑ c : Fin (Fintype.card (ι ⊕ ι)), cXCoeff C e i p c * (g c : ℂ)) *
        (∏ q ∈ (Finset.univ : Finset (Fin m)),
          ∑ c : Fin (Fintype.card (ι ⊕ ι)), cYCoeff C e j q c * (g c : ℂ)) := by
    ext g
    congr 1
    · exact Finset.prod_congr rfl fun p _ ↦ complexGaussianPushMap_eval_eq_sum C e i p g
    · exact Finset.prod_congr rfl fun q _ ↦ star_complexGaussianPushMap_eval_eq_sum C e j q g
  rw [← map_stdRealGaussianPi_eq_properComplexGaussianMeasure_zero C e,
    integral_map (continuous_complexGaussianPushMap C e).measurable.aemeasurable
      hcont.aestronglyMeasurable,
    show (fun g ↦ ((fun z : ι → ℂ ↦
        (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q)))
        (complexGaussianPushMap C e g))) =
      fun g ↦ (∏ p : Fin m, complexGaussianPushMap C e g (i p)) *
        ∏ q : Fin m, star (complexGaussianPushMap C e g (j q)) from rfl,
    hrew,
    integral_mul_prod_linForm_eq_permanent (cXCoeff C e i) (cYCoeff C e j)
      (sum_cXCoeff_mul_cXCoeff_eq_zero hC e i) (sum_cYCoeff_mul_cYCoeff_eq_zero hC e j)
      B (fun p q ↦ (sum_cXCoeff_mul_cYCoeff_eq hC e i j p q).symm)
      Finset.univ Finset.univ (Equiv.refl _)]
  exact permanent_univ_submatrix_eq B

/-- **Circular complex Wick permutation-sum formula**: if `C.PosSemidef` and `i, j : Fin m → ι`,
then `∫ z, (∏ p, z (i p)) * ∏ q, star (z (j q)) ∂(properComplexGaussianMeasure 0 C)` equals
`∑ σ : Equiv.Perm (Fin m), ∏ p : Fin m, C (i p) (j (σ p))`. -/
theorem integral_prod_mul_star_properComplexGaussianMeasure_eq_sum_perm {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {m : ℕ} (i j : Fin m → ι) :
    ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))
        ∂(properComplexGaussianMeasure 0 C) =
      ∑ σ : Equiv.Perm (Fin m), ∏ p : Fin m, C (i p) (j (σ p)) := by
  rw [integral_prod_mul_star_properComplexGaussianMeasure_eq_permanent hC i j,
    ← Matrix.permanent_transpose, Matrix.permanent]
  rfl

end CircularWick

/-! ### 3. `HasLaw` Pushforward Variants for Proper Complex Gaussian Random Vectors -/

section HasLawCircularWick

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}

/-- Integrability of any finite mixed product `(∏ p, Z ω (i p)) * ∏ q, star (Z ω (j q))`
for a random vector `Z` with law `properComplexGaussianMeasure 0 C`. -/
theorem integrable_prod_mul_star_of_hasLaw_properComplexGaussian_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) {m n : ℕ}
    (i : Fin m → ι) (j : Fin n → ι) :
    Integrable (fun ω ↦ (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin n, star (Z ω (j q))) P :=
  hZ.integrable_comp (integrable_prod_mul_star_properComplexGaussianMeasure C i j)

/-- Unbalanced circular Wick vanishing for any random vector `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`, `m ≠ n`). -/
theorem integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_of_ne
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef)
    {m n : ℕ} (hne : m ≠ n) (i : Fin m → ι) (j : Fin n → ι) :
    ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin n, star (Z ω (j q)) ∂P = 0 := by
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))) := by
    fun_prop
  have hcomp :
      ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin n, star (Z ω (j q)) ∂P =
        ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin n, star (z (j q))
          ∂(properComplexGaussianMeasure 0 C) := by
    simpa [Function.comp_def] using hZ.integral_comp hcont.aestronglyMeasurable
  rw [hcomp]
  exact integral_prod_mul_star_properComplexGaussianMeasure_of_ne hC hne i j

/-- Permanent circular Wick formula for any random vector `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`). -/
theorem integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_eq_permanent
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef)
    {m : ℕ} (i j : Fin m → ι) :
    ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin m, star (Z ω (j q)) ∂P =
      (Matrix.of fun p q : Fin m ↦ C (i p) (j q)).permanent := by
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))) := by
    fun_prop
  have hcomp :
      ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin m, star (Z ω (j q)) ∂P =
        ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))
          ∂(properComplexGaussianMeasure 0 C) := by
    simpa [Function.comp_def] using hZ.integral_comp hcont.aestronglyMeasurable
  rw [hcomp]
  exact integral_prod_mul_star_properComplexGaussianMeasure_eq_permanent hC i j

/-- Permutation-sum circular Wick formula for any random vector `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`). -/
theorem integral_prod_mul_star_of_hasLaw_properComplexGaussian_zero_eq_sum_perm
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef)
    {m : ℕ} (i j : Fin m → ι) :
    ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin m, star (Z ω (j q)) ∂P =
      ∑ σ : Equiv.Perm (Fin m), ∏ p : Fin m, C (i p) (j (σ p)) := by
  have hcont : Continuous
      (fun z : ι → ℂ ↦ (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))) := by
    fun_prop
  have hcomp :
      ∫ ω, (∏ p : Fin m, Z ω (i p)) * ∏ q : Fin m, star (Z ω (j q)) ∂P =
        ∫ z : ι → ℂ, (∏ p : Fin m, z (i p)) * ∏ q : Fin m, star (z (j q))
          ∂(properComplexGaussianMeasure 0 C) := by
    simpa [Function.comp_def] using hZ.integral_comp hcont.aestronglyMeasurable
  rw [hcomp]
  exact integral_prod_mul_star_properComplexGaussianMeasure_eq_sum_perm hC i j

end HasLawCircularWick

/-! ### 4. Finite-Index (`Fin k → ι`) Bridges for Real Isserlis -/

section RealIsserlisFin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrability of any finite-indexed coordinate product `∏ u : Fin k, x (idx u)` under
`multivariateGaussian 0 S` (without positive-semidefiniteness of `S`). -/
theorem integrable_prod_eval_fin_multivariateGaussian_zero (S : Matrix ι ι ℝ)
    {k : ℕ} (idx : Fin k → ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ u : Fin k, x (idx u))
      (multivariateGaussian 0 S) :=
  integrable_prod_eval_multivariateGaussian_zero S Finset.univ idx

/-- **Odd-order vanishing for finite-indexed real Gaussian products**: for `S.PosSemidef` and
`idx : Fin (2 * E + 1) → ι`, the expectation of `∏ u, x (idx u)` under `multivariateGaussian 0 S`
vanishes. -/
theorem integral_prod_eval_fin_multivariateGaussian_zero_of_odd {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {E : ℕ} (idx : Fin (2 * E + 1) → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u : Fin (2 * E + 1), x (idx u))
        ∂(multivariateGaussian 0 S) = 0 :=
  integral_prod_eval_multivariateGaussian_zero_of_odd hS
    (s := (Finset.univ : Finset (Fin (2 * E + 1)))) (by simp) idx

/-- **Real Isserlis pair-partition formula for finite-indexed products**: for `S.PosSemidef` and
`idx : Fin (2 * m) → ι` (allowing repeated indices), the expectation of `∏ u, x (idx u)` under
`multivariateGaussian 0 S` equals the sum over pair partitions `P` of `Fin (2 * m)` of
`∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S (idx u) (idx v)) B`. -/
theorem integral_prod_eval_fin_multivariateGaussian_zero {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {m : ℕ} (idx : Fin (2 * m) → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u : Fin (2 * m), x (idx u)) ∂(multivariateGaussian 0 S) =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S (idx u) (idx v)) B :=
  integral_prod_eval_multivariateGaussian_zero hS Finset.univ idx

end RealIsserlisFin

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive two-dimensional non-diagonal Hermitian witness: for the Hermitian PSD covariance
`C = [[2, i], [-i, 2]]`, the balanced fourth mixed moment
`∫ z, (z 0 * z 1) * star (z 0) * star (z 1)` equals `2 * 2 + i * (-i) = 5`, while the unbalanced
third moment `∫ z, (z 0 * z 1) * star (z 0)` vanishes. -/
theorem integral_prod_mul_star_finTwo_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then Complex.I else -Complex.I
    C.PosSemidef ∧
    (∫ z : Fin 2 → ℂ, (∏ p : Fin 2, z p) * ∏ q : Fin 2, star (z q)
        ∂(properComplexGaussianMeasure 0 C) = 5) ∧
    (∫ z : Fin 2 → ℂ, (∏ p : Fin 2, z p) * ∏ _q : Fin 1, star (z 0)
        ∂(properComplexGaussianMeasure 0 C) = 0) := by
  intro C
  have hC : C.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [C]
    · have hquad : star x ⬝ᵥ C *ᵥ x =
          ((Complex.normSq (x 0) + Complex.normSq (x 1) +
            Complex.normSq (x 0 + Complex.I * x 1) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          C, Matrix.of_apply, Complex.star_def]
        apply Complex.ext <;>
          simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
      rw [hquad, Complex.zero_le_real]
      exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)
  refine ⟨hC, ?_, ?_⟩
  · have hmom :
        ∫ z : Fin 2 → ℂ, (∏ p : Fin 2, z p) * ∏ q : Fin 2, star (z q)
          ∂(properComplexGaussianMeasure 0 C) =
          ∑ σ : Equiv.Perm (Fin 2), ∏ p : Fin 2, C p (σ p) := by
      simpa only [id_eq] using
        integral_prod_mul_star_properComplexGaussianMeasure_eq_sum_perm hC id id
    rw [hmom]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨σ 1, rfl⟩
      fin_cases a <;> fin_cases b
      · exact (h01 (ha.trans hb.symm)).elim
      · left; ext i; fin_cases i <;> simp [ha, hb]
      · right; ext i; fin_cases i <;> simp [ha, hb]
      · exact (h01 (ha.trans hb.symm)).elim
    have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp at this
    rw [hperm, Finset.sum_pair hne_swap]
    simp [Fin.prod_univ_two, C]
    norm_num
  · simpa only [id_eq] using integral_prod_mul_star_properComplexGaussianMeasure_of_ne
      hC (by decide : (2 : ℕ) ≠ 1) id (fun _ ↦ 0)

/-- Hypothesis-sharpness witness for `C.PosSemidef`: for the Hermitian non-PSD matrix `C = [[-1]]`
on `Fin 1`, `properComplexGaussianMeasure 0 C = Measure.dirac 0`, so the second moment
`∫ z, z 0 * star (z 0) = 0 ≠ -1 = C 0 0`. -/
theorem not_posSemidef_neg_one_finOne_witness :
    let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-1 : ℂ)
    ¬ C.PosSemidef ∧
    (∫ z : Fin 1 → ℂ, (∏ _p : Fin 1, z 0) * ∏ _q : Fin 1, star (z 0)
        ∂(properComplexGaussianMeasure 0 C) ≠ C 0 0) := by
  intro C
  have hnot : ¬ C.PosSemidef := fun h ↦ by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (fun _ ↦ (1 : ℂ))
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, mul_one, C, Matrix.of_apply] at h0
    rw [star_one, one_mul, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      Complex.zero_le_real] at h0
    linarith
  refine ⟨hnot, ?_⟩
  rw [properComplexGaussianMeasure_of_not_posSemidef 0 hnot,
    integral_dirac'
      (f := fun z : Fin 1 → ℂ ↦ (∏ _p : Fin 1, z 0) * ∏ _q : Fin 1, star (z 0))
      0 (by fun_prop)]
  simp [C]

end Witnesses

end ProbabilityTheory
