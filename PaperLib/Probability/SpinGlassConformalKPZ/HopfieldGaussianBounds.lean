module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.SpinGlassConformalKPZ.GaussianExpComparison
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Non-Asymptotic Finite-Dimensional 1-RSB Hopfield Gaussian Bounds

Under standard Lean axioms, this module formalizes pushforward Gaussian, chi, and chi-squared laws
for unit vectors under `TauCeti.Probability.stdGaussianMatrix`, non-asymptotic `1`-RSB (`r = 2`)
positive Hopfield upper bounds via smooth exponential-moment Gaussian interpolation, non-asymptotic
`1`-RSB negative Hopfield lower bounds via three-piece concave-secant exponential bounds on
`TauCeti.Probability.chiSquaredMeasure`, and non-vacuity and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.map_toEuclideanLin_stdGaussianMatrix`,
  `ProbabilityTheory.map_norm_toEuclideanLin_stdGaussianMatrix`,
  `ProbabilityTheory.map_norm_sq_toEuclideanLin_stdGaussianMatrix`: pushforward Gaussian, chi, and
  chi-squared laws for unit vectors under `stdGaussianMatrix`.
- `ProbabilityTheory.integral_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix_le`,
  `ProbabilityTheory.exp_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le`,
  `ProbabilityTheory.parisiLogMoment_sup'_norm_toEuclideanLin_stdGaussianMatrix_le`,
  `ProbabilityTheory.integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_parisi`,
  `ProbabilityTheory.div_sqrt_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le`:
  non-asymptotic `1`-RSB positive Hopfield upper bounds.
- `ProbabilityTheory.le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix_parisi`,
  `ProbabilityTheory.integral_exp_neg_mul_sqrt_chiSquaredMeasure_le`,
  `ProbabilityTheory.integral_exp_neg_sqrt_chiSquaredMeasure_le`,
  `ProbabilityTheory.integral_exp_neg_eight_thirds_sqrt_chiSquaredMeasure_le`,
  `ProbabilityTheory.le_div_sqrt_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix`:
  non-asymptotic `1`-RSB negative Hopfield lower bounds and three-piece concave-secant
  exponential bounds for `chiSquaredMeasure`.
- `ProbabilityTheory.integral_sup'_norm_stdGaussianMatrix_one_one`,
  `ProbabilityTheory.exists_fin_two_unit_binary_hopfield_witness`,
  `ProbabilityTheory.not_le_integral_inf'_norm_zero_set`,
  `ProbabilityTheory.not_integrable_exp_norm_sq_div_gamma_threshold`:
  non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Pushforward laws and positive `1`-RSB Hopfield upper bounds -/

section HopfieldRSBBounds

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma ae_nonneg_chiMeasure_nat (m : ℕ) :
    ∀ᵐ r ∂(TauCeti.Probability.chiMeasure (m : ℝ) 1), 0 ≤ r := by
  cases m with
  | zero =>
    rw [Nat.cast_zero, TauCeti.Probability.chiMeasure_zero one_pos]
    exact (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr le_rfl
  | succ k =>
    exact (TauCeti.Probability.ae_pos_chiMeasure (s := 1)
      (Nat.cast_pos.mpr (Nat.succ_pos k))).mono fun _ h ↦ h.le

private lemma measurePreserving_col0_stdGaussianMatrix (m : ℕ) :
    MeasurePreserving (fun H : Matrix (Fin m) (Fin 1) ℝ ↦ fun i : Fin m ↦ H i 0)
      (TauCeti.Probability.stdGaussianMatrix m 1)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let e : Fin m × Fin 1 ≃ Fin m := Equiv.prodUnique (Fin m) (Fin 1)
  have hcomp := (measurePreserving_piCongrLeft (fun _ : Fin m ↦ gaussianReal 0 1) e).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m 1)
  refine ⟨by fun_prop, ?_⟩
  convert hcomp.map_eq using 2
  funext H i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e]

private lemma measurable_toEuclideanLin_ofLp {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun G : Matrix (Fin m) (Fin n) ℝ ↦ (G.toEuclideanLin x).ofLp :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).mul_const _

/-- Pushforward law of `G ↦ (G.toEuclideanLin x).ofLp` under `stdGaussianMatrix m n`
for `‖x‖ = 1`. -/
theorem map_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix m n).map (fun G ↦ (G.toEuclideanLin x).ofLp) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  let R : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ ↦ x j
  have hR : Rᵀ * R = 1 := by
    ext i j; fin_cases i; fin_cases j
    have hnorm_sq : ∑ k : Fin n, x k ^ 2 = 1 := by
      have h0 := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at h0
      simpa [Real.norm_eq_abs, sq_abs] using h0.symm
    simpa [R, Matrix.mul_apply, sq] using hnorm_sq
  have hcomp := (measurePreserving_col0_stdGaussianMatrix m).comp
    (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m) hR)
  convert hcomp.map_eq using 2
  funext G i; simp [R, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Pushforward law of `G ↦ ‖G.toEuclideanLin x‖` under `stdGaussianMatrix m n` for `‖x‖ = 1`. -/
theorem map_norm_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix m n).map (fun G ↦ ‖G.toEuclideanLin x‖) =
      TauCeti.Probability.chiMeasure m 1 := by
  have h1 := congrArg (fun ν : Measure (Fin m → ℝ) ↦
      ν.map (fun v ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖))
    (map_toEuclideanLin_stdGaussianMatrix (m := m) hx)
  rw [Measure.map_map (by fun_prop) (measurable_toEuclideanLin_ofLp x),
    TauCeti.Probability.map_norm_pi_gaussianReal (ι := Fin m) (v := 1) one_ne_zero,
    Fintype.card_fin] at h1
  simpa [Function.comp_def, Matrix.toLpLin_apply] using h1

/-- Pushforward law of `G ↦ ‖G.toEuclideanLin x‖ ^ 2` under `stdGaussianMatrix m n`
for `‖x‖ = 1`. -/
theorem map_norm_sq_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix m n).map (fun G ↦ ‖G.toEuclideanLin x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure m := by
  have h1 := congrArg (fun ν : Measure (Fin m → ℝ) ↦
      ν.map (fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i ^ 2))
    (map_toEuclideanLin_stdGaussianMatrix (m := m) hx)
  rw [Measure.map_map (by fun_prop) (measurable_toEuclideanLin_ofLp x)] at h1
  have hsq : (fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i ^ 2) ∘
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ (G.toEuclideanLin x).ofLp) =
      fun G ↦ ‖G.toEuclideanLin x‖ ^ 2 := by
    ext G; simp [EuclideanSpace.norm_sq_eq]
  rw [hsq, TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin m) 1] at h1
  simpa using h1

private lemma inner_toEuclideanLin_eq_sum {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, G.toEuclideanLin x⟫ = ∑ q : Fin m × Fin n, (y q.1 * x q.2) * G q.1 q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_toEuclideanCLM_rect {m n : ℕ} :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G.toEuclideanLin.toContinuousLinearMap) :=
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  L.continuous_of_finiteDimensional

private lemma integrable_norm_toEuclideanLin_unit {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have h1 : Integrable (id : ℝ → ℝ)
      ((TauCeti.Probability.stdGaussianMatrix m n).map fun G ↦ ‖G.toEuclideanLin x‖) := by
    rw [map_norm_toEuclideanLin_stdGaussianMatrix (m := m) hx]
    change Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.chiMeasure (m : ℝ) 1)
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_chiMeasure (m : ℝ) 1 1
  have hm : AEStronglyMeasurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖)
      (TauCeti.Probability.stdGaussianMatrix m n) :=
    (continuous_norm.comp
      (continuous_toEuclideanCLM_rect.clm_apply continuous_const)).aestronglyMeasurable
  exact (integrable_map_measure (continuous_id : Continuous (id : ℝ → ℝ)).aestronglyMeasurable
    hm.aemeasurable).mp h1

private lemma integrable_exp_mul_norm_toEuclideanLin_unit {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (c : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (c * ‖G.toEuclideanLin x‖))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have h1 : Integrable (fun r : ℝ ↦ Real.exp (c * r))
      ((TauCeti.Probability.stdGaussianMatrix m n).map fun G ↦ ‖G.toEuclideanLin x‖) := by
    rw [map_norm_toEuclideanLin_stdGaussianMatrix (m := m) hx]
    exact TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c
  have hm : AEStronglyMeasurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖)
      (TauCeti.Probability.stdGaussianMatrix m n) :=
    (continuous_norm.comp
      (continuous_toEuclideanCLM_rect.clm_apply continuous_const)).aestronglyMeasurable
  exact (integrable_map_measure (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable hm.aemeasurable).mp h1

private lemma integrable_sup'_norm_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  classical
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) :=
    Continuous.finset_sup'_apply hX_ne fun _ _ ↦
      continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖)
        (TauCeti.Probability.stdGaussianMatrix m n) := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxnorm : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
      have heq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖) =
          fun G ↦ ‖x‖ * ‖G.toEuclideanLin (‖x‖⁻¹ • x)‖ := by
        ext G
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_mul]
      rw [heq]; exact (integrable_norm_toEuclideanLin_unit hxnorm).const_mul _
  refine (integrable_finsetSum X fun x _ ↦ hterm x).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  have hnn : 0 ≤ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖ := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact Finset.sup'_le hX_ne _ fun x hx ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hx

private lemma integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (c : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
        Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  classical
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (Continuous.finset_sup'_apply hX_ne fun _ _ ↦
      continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)))
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (c * ‖G.toEuclideanLin x‖))
        (TauCeti.Probability.stdGaussianMatrix m n) := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxnorm : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
      have heq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (c * ‖G.toEuclideanLin x‖)) =
          fun G ↦ Real.exp ((c * ‖x‖) * ‖G.toEuclideanLin (‖x‖⁻¹ • x)‖) := by
        ext G; congr 1
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          mul_assoc, ← mul_assoc ‖x‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_mul]
      rw [heq]; exact integrable_exp_mul_norm_toEuclideanLin_unit hxnorm (c * ‖x‖)
  refine (integrable_finsetSum X fun x _ ↦ hterm x).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
  rw [hx₀_eq]
  exact Finset.single_le_sum (f := fun x ↦ Real.exp (c * ‖G.toEuclideanLin x‖))
    (fun _ _ ↦ (Real.exp_pos _).le) hx₀

private lemma continuous_exp_mul_sup'_linear {I α : Type*} [Fintype I] [Nonempty I]
    [Fintype α] (c : ℝ) (w : I → α → ℝ) :
    Continuous fun z : α → ℝ ↦
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ a : α, w p a * z a) :=
  Real.continuous_exp.comp (continuous_const.mul (Continuous.finset_sup'_apply
    Finset.univ_nonempty fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_apply _)))

private lemma hopfield_eta_lhs_step {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV_ne : V.Nonempty)
    [Nonempty ↥(X ×ˢ V)] {η : ℝ≥0} (hη : η < 1)
    (hV_cov : Metric.IsCover η (Metric.sphere 0 1) (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) :
    Real.exp (c ^ 2 / 2) *
        ∫ G : Matrix (Fin m) (Fin n) ℝ,
          Real.exp (c * (1 - (η : ℝ)) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
          ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
        Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : ↥(X ×ˢ V) ↦
          ∑ a : (Fin m × Fin n) ⊕ Unit,
            Sum.elim (fun q : Fin m × Fin n ↦ p.1.2 q.1 * p.1.1 q.2) (fun _ ↦ (1 : ℝ)) a *
              z a)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  classical
  set μG := TauCeti.Probability.stdGaussianMatrix m n
  set μA : Measure ((Fin m × Fin n) ⊕ Unit → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set μmn : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let I := ↥(X ×ˢ V)
  let wG : I → Fin m × Fin n → ℝ := fun p q ↦ p.1.2 q.1 * p.1.1 q.2
  let A : I → (Fin m × Fin n) ⊕ Unit → ℝ := fun p ↦ Sum.elim (wG p) (fun _ ↦ (1 : ℝ))
  let gOf : ((Fin m × Fin n) ⊕ Unit → ℝ) → Fin m × Fin n → ℝ := fun z q ↦ z (Sum.inl q)
  have hmpG := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
  have hmpA : MeasurePreserving (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦ (gOf z, z (Sum.inr ())))
      μA (μmn.prod (gaussianReal 0 1)) := by
    have h1 := measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1)
    have h2 := (MeasurePreserving.id μmn).prod
      (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ())
    exact h2.comp h1
  have hM_eta_int : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (c * (1 - (η : ℝ)) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)) μG := by
    have heq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦
          Real.exp (c * (1 - (η : ℝ)) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)) =
        fun G ↦ Real.exp ((c * (1 - (η : ℝ))) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) := by
      ext G; ring_nf
    rw [heq]; exact integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne _
  have hLHS_int : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, wG p q * G q.1 q.2)) μG := by
    have hterm (p : I) : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
        Real.exp (c * ∑ q : Fin m × Fin n, wG p q * G q.1 q.2)) μG := by
      have hcomp_t : (fun G : Matrix (Fin m) (Fin n) ℝ ↦
            Real.exp (c * ∑ q : Fin m × Fin n, wG p q * G q.1 q.2)) =
          (fun g : Fin m × Fin n → ℝ ↦ Real.exp (c * ∑ q, wG p q * g q)) ∘
            (fun G q ↦ G q.1 q.2) := rfl
      rw [hcomp_t]
      refine (hmpG.integrable_comp ?_).mpr ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
          continuous_const.mul (continuous_apply _)))).aestronglyMeasurable
      · have heq_prod : (fun g : Fin m × Fin n → ℝ ↦ Real.exp (c * ∑ q, wG p q * g q)) =
            fun g ↦ ∏ q : Fin m × Fin n, Real.exp ((c * wG p q) * g q) := by
          ext g; rw [Finset.mul_sum, Real.exp_sum]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
        rw [heq_prod]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
    refine (integrable_finsetSum Finset.univ fun p _ ↦ hterm p).mono'
      ((continuous_exp_mul_sup'_linear c wG).comp (continuous_pi fun q ↦
        (continuous_apply q.2).comp (continuous_apply q.1))).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun p : I ↦ ∑ q : Fin m × Fin n, wG p q * G q.1 q.2
    rw [hp₀_eq]
    exact Finset.single_le_sum (f := fun p : I ↦ Real.exp (c * ∑ q, wG p q * G q.1 q.2))
      (fun _ _ ↦ (Real.exp_pos _).le) hp₀
  have hLHS_pt (G : Matrix (Fin m) (Fin n) ℝ) :
      Real.exp (c * (1 - (η : ℝ)) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ≤
        Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q : Fin m × Fin n, wG p q * G q.1 q.2) := by
    rw [mul_assoc c (1 - (η : ℝ))]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc.le)
    have h1η : 0 ≤ 1 - (η : ℝ) := sub_nonneg.mpr (by exact_mod_cast hη.le)
    have hsup_eq : X.sup' hX_ne (fun x ↦ (1 - (η : ℝ)) * ‖G.toEuclideanLin x‖) =
        (1 - (η : ℝ)) * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
      refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun x' ↦ ‖G.toEuclideanLin x'‖) hx) h1η) ?_
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
      rw [hx₀_eq]; exact Finset.le_sup' (fun x ↦ (1 - (η : ℝ)) * ‖G.toEuclideanLin x‖) hx₀
    rw [← hsup_eq]
    refine Finset.sup'_le hX_ne _ fun x hx ↦
      (one_sub_mul_norm_le_sup'_inner_of_isCover_sphere hV_ne hV_cov
        (G.toEuclideanLin x)).trans (Finset.sup'_le hV_ne _ fun y hy ↦ ?_)
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun p : I ↦ ∑ q : Fin m × Fin n, wG p q * G q.1 q.2)
      (Finset.mem_univ (⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩ : I))
  have h1 := integral_mono hM_eta_int hLHS_int hLHS_pt
  have hmap_mn : ∫ G, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, wG p q * G q.1 q.2) ∂μG =
      ∫ g, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, wG p q * g q) ∂μmn :=
    integral_comp_mp hmpG (continuous_exp_mul_sup'_linear c wG).measurable
  have hsup_mn_eq (g : Fin m × Fin n → ℝ) (w : ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ a : (Fin m × Fin n) ⊕ Unit, A p a * Sum.elim g (fun _ ↦ w) a) =
        (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q : Fin m × Fin n, wG p q * g q) + w := by
    have heq (p : I) :
        (∑ a : (Fin m × Fin n) ⊕ Unit, A p a * Sum.elim g (fun _ ↦ w) a) =
          (∑ q : Fin m × Fin n, wG p q * g q) + w := by
      rw [Fintype.sum_sum_type]; simp [A]
    simp_rw [heq]; refine le_antisymm ?_ ?_
    · exact Finset.sup'_le Finset.univ_nonempty _ fun p hp ↦
        add_le_add (Finset.le_sup' (fun p' : I ↦ ∑ q, wG p' q * g q) hp) le_rfl
    · obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun p : I ↦ ∑ q : Fin m × Fin n, wG p q * g q
      rw [hp₀_eq]
      exact Finset.le_sup' (fun p' : I ↦ (∑ q, wG p' q * g q) + w) hp₀
  have hA_eq : ∫ z, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ a : (Fin m × Fin n) ⊕ Unit, A p a * z a) ∂μA =
      Real.exp (c ^ 2 / 2) * ∫ g, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, wG p q * g q) ∂μmn := by
    have hcomp_eq : (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦
          Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
            ∑ a : (Fin m × Fin n) ⊕ Unit, A p a * z a)) =
        (fun q : (Fin m × Fin n → ℝ) × ℝ ↦
          Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
            ∑ q' : Fin m × Fin n, wG p q' * q.1 q') * Real.exp (c * q.2)) ∘
          (fun z ↦ (gOf z, z (Sum.inr ()))) := by
      ext z; simp only [Function.comp_def]
      have hz_eq : z = Sum.elim (gOf z) (fun _ ↦ z (Sum.inr ())) := by
        ext a; cases a with | inl q => rfl | inr u => cases u; rfl
      conv_lhs => rw [hz_eq, hsup_mn_eq]
      rw [mul_add, Real.exp_add]
    have hcont_q : Continuous (fun q : (Fin m × Fin n → ℝ) × ℝ ↦
        Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q' : Fin m × Fin n, wG p q' * q.1 q') * Real.exp (c * q.2)) :=
      ((continuous_exp_mul_sup'_linear c wG).comp continuous_fst).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
    rw [hcomp_eq]
    change ∫ z, (fun q : (Fin m × Fin n → ℝ) × ℝ ↦
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q' : Fin m × Fin n, wG p q' * q.1 q') * Real.exp (c * q.2))
      (gOf z, z (Sum.inr ())) ∂μA = _
    rw [integral_comp_mp hmpA hcont_q.measurable,
      integral_prod_mul
        (f := fun g : Fin m × Fin n → ℝ ↦
          Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q', wG p q' * g q'))
        (g := fun w : ℝ ↦ Real.exp (c * w)),
      TauCeti.Probability.gaussian_exp_integral c]
    ring
  rw [hA_eq, ← hmap_mn]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private lemma hopfield_eta_rhs_step {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin m))) [Nonempty ↥(X ×ˢ V)]
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1)
    {c : ℝ} (hc : 0 < c) :
    ∫ z : Fin m ⊕ Fin n → ℝ,
        Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : ↥(X ×ˢ V) ↦
          ∑ b : Fin m ⊕ Fin n, Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j) b * z b)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      Real.exp (c ^ 2 / 2) *
        ((X.card : ℝ) * ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure m 1)) := by
  classical
  set μχ := TauCeti.Probability.chiMeasure (m : ℝ) 1
  set μB : Measure (Fin m ⊕ Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let I := ↥(X ×ˢ V)
  let B : I → Fin m ⊕ Fin n → ℝ := fun p ↦ Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j)
  let uOf : (Fin m ⊕ Fin n → ℝ) → Fin m → ℝ := fun z i ↦ z (Sum.inl i)
  let vOf : (Fin m ⊕ Fin n → ℝ) → Fin n → ℝ := fun z j ↦ z (Sum.inr j)
  have hmpB : MeasurePreserving (fun z : Fin m ⊕ Fin n → ℝ ↦ (uOf z, vOf z)) μB (μm.prod μn) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
  have hB_int : Integrable (fun z : Fin m ⊕ Fin n → ℝ ↦
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ b : Fin m ⊕ Fin n, B p b * z b)) μB := by
    have hterm (p : I) : Integrable (fun z : Fin m ⊕ Fin n → ℝ ↦
        Real.exp (c * ∑ b : Fin m ⊕ Fin n, B p b * z b)) μB := by
      have heq_prod : (fun z : Fin m ⊕ Fin n → ℝ ↦
            Real.exp (c * ∑ b : Fin m ⊕ Fin n, B p b * z b)) =
          fun z ↦ ∏ b : Fin m ⊕ Fin n, Real.exp ((c * B p b) * z b) := by
        ext z; rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
      rw [heq_prod]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
    refine (integrable_finsetSum Finset.univ fun p _ ↦ hterm p).mono'
      (continuous_exp_mul_sup'_linear c B).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun p : I ↦ ∑ b : Fin m ⊕ Fin n, B p b * z b
    rw [hp₀_eq]
    exact Finset.single_le_sum (f := fun p : I ↦ Real.exp (c * ∑ b, B p b * z b))
      (fun _ _ ↦ (Real.exp_pos _).le) hp₀
  have hu_int : Integrable (fun u : Fin m → ℝ ↦ Real.exp (c * ‖WithLp.toLp 2 u‖)) μm := by
    have heq_chi : μm.map (fun u : Fin m → ℝ ↦ ‖WithLp.toLp 2 u‖) = μχ := by
      rw [TauCeti.Probability.map_norm_pi_gaussianReal (ι := Fin m) (v := 1) one_ne_zero,
        Fintype.card_fin]; simp [μχ]
    have h1 : Integrable (fun r : ℝ ↦ Real.exp (c * r))
        (μm.map fun u : Fin m → ℝ ↦ ‖WithLp.toLp 2 u‖) := by
      rw [heq_chi]; exact TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c
    exact (integrable_map_measure (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).norm.measurable.aemeasurable).mp h1
  have hv_int : Integrable (fun v : Fin n → ℝ ↦
      ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) μn := by
    refine integrable_finsetSum X fun x _ ↦ ?_
    have heq_prod : (fun v : Fin n → ℝ ↦ Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) =
        fun v ↦ ∏ j : Fin n, Real.exp ((c * x j) * v j) := by
      ext v
      have hi : ⟪WithLp.toLp 2 v, x⟫ = ∑ j : Fin n, x j * v j := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hi, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
    rw [heq_prod]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
  have hRHS_prod_int : Integrable (fun z : Fin m ⊕ Fin n → ℝ ↦
      Real.exp (c * ‖WithLp.toLp 2 (uOf z)‖) *
        ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 (vOf z), x⟫)) μB := by
    change Integrable ((fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
      Real.exp (c * ‖WithLp.toLp 2 q.1‖) * ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 q.2, x⟫)) ∘
      (fun z ↦ (uOf z, vOf z))) μB
    refine (hmpB.integrable_comp ?_).mpr (hu_int.mul_prod hv_int)
    exact ((Real.continuous_exp.comp (continuous_const.mul
      ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp continuous_fst).norm)).mul
      (continuous_finsetSum _ fun _ _ ↦ Real.continuous_exp.comp (continuous_const.mul
        (((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_snd).inner
          continuous_const)))).aestronglyMeasurable
  have hRHS_pt (z : Fin m ⊕ Fin n → ℝ) :
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ b : Fin m ⊕ Fin n, B p b * z b) ≤
        Real.exp (c * ‖WithLp.toLp 2 (uOf z)‖) *
          ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 (vOf z), x⟫) := by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ b : Fin m ⊕ Fin n, B p b * z b) ≤
        ‖WithLp.toLp 2 (uOf z)‖ + X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (vOf z), x⟫) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      have hy_eq : ‖p.1.2‖ = 1 := mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p.2).2)
      rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
      have hterm1 : ∑ i : Fin m, p.1.2 i * uOf z i ≤ ‖WithLp.toLp 2 (uOf z)‖ := by
        have hi : ∑ i : Fin m, p.1.2 i * uOf z i = ⟪WithLp.toLp 2 (uOf z), p.1.2⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        rw [hi]; exact (real_inner_le_norm _ _).trans_eq (by rw [hy_eq, mul_one])
      have hterm2 : ∑ j : Fin n, p.1.1 j * vOf z j ≤
          X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (vOf z), x⟫) := by
        have hi : ∑ j : Fin n, p.1.1 j * vOf z j = ⟪WithLp.toLp 2 (vOf z), p.1.1⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        rw [hi]; exact Finset.le_sup' (fun x ↦ ⟪WithLp.toLp 2 (vOf z), x⟫)
          (Finset.mem_product.mp p.2).1
      exact add_le_add hterm1 hterm2
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup hc.le)).trans ?_
    rw [mul_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (vOf z), x⟫)
    rw [hx₀_eq]
    exact Finset.single_le_sum (f := fun x ↦ Real.exp (c * ⟪WithLp.toLp 2 (vOf z), x⟫))
      (fun _ _ ↦ (Real.exp_pos _).le) hx₀
  refine (integral_mono hB_int hRHS_prod_int hRHS_pt).trans ?_
  have hmp_eq : ∫ z, Real.exp (c * ‖WithLp.toLp 2 (uOf z)‖) *
        ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 (vOf z), x⟫) ∂μB =
      (∫ u, Real.exp (c * ‖WithLp.toLp 2 u‖) ∂μm) *
        (∫ v, ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 v, x⟫) ∂μn) := by
    have hcont_prod : Continuous (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
        Real.exp (c * ‖WithLp.toLp 2 q.1‖) * ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 q.2, x⟫)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp continuous_fst).norm)).mul
        (continuous_finsetSum _ fun _ _ ↦ Real.continuous_exp.comp (continuous_const.mul
          (((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_snd).inner
            continuous_const)))
    rw [integral_comp_mp hmpB hcont_prod.measurable,
      integral_prod_mul (f := fun u : Fin m → ℝ ↦ Real.exp (c * ‖WithLp.toLp 2 u‖))
        (g := fun v : Fin n → ℝ ↦ ∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 v, x⟫))]
  have hu_eq : ∫ u, Real.exp (c * ‖WithLp.toLp 2 u‖) ∂μm = ∫ r, Real.exp (c * r) ∂μχ := by
    have hmap : μm.map (fun u : Fin m → ℝ ↦ ‖WithLp.toLp 2 u‖) = μχ := by
      rw [TauCeti.Probability.map_norm_pi_gaussianReal (ι := Fin m) (v := 1) one_ne_zero,
        Fintype.card_fin]; simp [μχ]
    exact integral_comp_mp ⟨(PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).norm.measurable, hmap⟩
      (Real.continuous_exp.comp (continuous_const.mul continuous_id) :
        Continuous fun r : ℝ ↦ Real.exp (c * r)).measurable
  have hv_eq : ∫ v, (∑ x ∈ X, Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) ∂μn =
      (X.card : ℝ) * Real.exp (c ^ 2 / 2) := by
    have hterm_int (x : EuclideanSpace ℝ (Fin n)) :
        Integrable (fun v : Fin n → ℝ ↦ Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) μn := by
      have heq_prod : (fun v : Fin n → ℝ ↦ Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) =
          fun v ↦ ∏ j : Fin n, Real.exp ((c * x j) * v j) := by
        ext v
        have hi : ⟪WithLp.toLp 2 v, x⟫ = ∑ j : Fin n, x j * v j := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        rw [hi, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
      rw [heq_prod]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
    rw [integral_finsetSum X fun x _ ↦ hterm_int x]
    have hsingle (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X) :
        ∫ v : Fin n → ℝ, Real.exp (c * ⟪WithLp.toLp 2 v, x⟫) ∂μn = Real.exp (c ^ 2 / 2) := by
      have heq_prod : (fun v : Fin n → ℝ ↦ Real.exp (c * ⟪WithLp.toLp 2 v, x⟫)) =
          fun v ↦ ∏ j : Fin n, Real.exp ((c * x j) * v j) := by
        ext v
        have hi : ⟪WithLp.toLp 2 v, x⟫ = ∑ j : Fin n, x j * v j := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        rw [hi, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
      rw [heq_prod, integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n ↦ gaussianReal 0 1) (f := fun j t ↦ Real.exp ((c * x j) * t))]
      have hfac (j : Fin n) : ∫ t : ℝ, Real.exp ((c * x j) * t) ∂gaussianReal 0 1 =
          Real.exp ((c * x j) ^ 2 / 2) := TauCeti.Probability.gaussian_exp_integral (c * x j)
      simp_rw [hfac, ← Real.exp_sum]
      congr 1
      have hnorm_sq : ∑ j : Fin n, x j ^ 2 = 1 := by
        have h0 := EuclideanSpace.norm_sq_eq x
        rw [hX x hx, one_pow] at h0; simpa [Real.norm_eq_abs, sq_abs] using h0.symm
      calc ∑ j : Fin n, (c * x j) ^ 2 / 2
          = (c ^ 2 / 2) * ∑ j : Fin n, x j ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = c ^ 2 / 2 := by rw [hnorm_sq, mul_one]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  rw [hmp_eq, hu_eq, hv_eq]; ring_nf; rfl

private lemma hopfield_eta_le {m n : ℕ} (hm_pos : 0 < m)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1)
    {c : ℝ} (hc : 0 < c) {η : ℝ≥0} (hη0 : 0 < η) (hη : η < 1) :
    ∫ G, Real.exp (c * (1 - (η : ℝ)) * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      (X.card : ℝ) * ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure m 1) := by
  classical
  obtain ⟨V, hV_sub, hV_cov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin m)) hη0.ne'
  have hV_ne : V.Nonempty := by
    obtain ⟨v, hv, _⟩ := hV_cov.exists_norm_sub_le
      (by simp : EuclideanSpace.single (⟨0, hm_pos⟩ : Fin m) (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨v, hv⟩
  let I := ↥(X ×ˢ V)
  have : Nonempty ↥(X ×ˢ V) := (hX_ne.product hV_ne).coe_sort
  let A : I → (Fin m × Fin n) ⊕ Unit → ℝ :=
    fun p ↦ Sum.elim (fun q ↦ p.1.2 q.1 * p.1.1 q.2) (fun _ ↦ (1 : ℝ))
  let B : I → Fin m ⊕ Fin n → ℝ :=
    fun p ↦ Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j)
  have hdiag (p : I) :
      ∑ b : Fin m ⊕ Fin n, B p b ^ 2 = ∑ a : (Fin m × Fin n) ⊕ Unit, A p a ^ 2 := by
    have hx : ∑ j : Fin n, p.1.1 j ^ 2 = 1 := by
      have h0 := EuclideanSpace.norm_sq_eq p.1.1
      rw [hX p.1.1 (Finset.mem_product.mp p.2).1, one_pow] at h0
      simpa [Real.norm_eq_abs, sq_abs] using h0.symm
    have hy : ∑ i : Fin m, p.1.2 i ^ 2 = 1 := by
      have h0 := EuclideanSpace.norm_sq_eq p.1.2
      rw [mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p.2).2), one_pow] at h0
      simpa [Real.norm_eq_abs, sq_abs] using h0.symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      one_pow, mul_pow, ← Finset.mul_sum, hx, hy, mul_one]
  have hcov (p₁ p₂ : I) :
      ∑ b : Fin m ⊕ Fin n, B p₁ b * B p₂ b ≤
        ∑ a : (Fin m × Fin n) ⊕ Unit, A p₁ a * A p₂ a := by
    have hix : ∑ j : Fin n, p₁.1.1 j * p₂.1.1 j ≤ 1 := by
      have h1 := real_inner_le_norm p₁.1.1 p₂.1.1
      rw [hX p₁.1.1 (Finset.mem_product.mp p₁.2).1,
        hX p₂.1.1 (Finset.mem_product.mp p₂.2).1, mul_one] at h1
      simpa [PiLp.inner_apply, mul_comm] using h1
    have hiy : ∑ i : Fin m, p₁.1.2 i * p₂.1.2 i ≤ 1 := by
      have h1 := real_inner_le_norm p₁.1.2 p₂.1.2
      rw [mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p₁.2).2),
        mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p₂.2).2), mul_one] at h1
      simpa [PiLp.inner_apply, mul_comm] using h1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_one]
    have hprod : (∑ i : Fin m, ∑ j : Fin n, p₁.1.2 i * p₁.1.1 j * (p₂.1.2 i * p₂.1.1 j)) =
        (∑ i : Fin m, p₁.1.2 i * p₂.1.2 i) * (∑ j : Fin n, p₁.1.1 j * p₂.1.1 j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hprod]; nlinarith [mul_nonneg (sub_nonneg.mpr hiy) (sub_nonneg.mpr hix)]
  have hcomp := integral_exp_mul_sup'_le_of_cov_le A B hdiag hcov hc
  have hLHS := hopfield_eta_lhs_step X hX_ne V hV_ne hη hV_cov hc
  have hRHS := hopfield_eta_rhs_step (m := m) X hX_ne hX V hV_sub hc
  exact le_of_mul_le_mul_left (hLHS.trans (hcomp.trans hRHS)) (Real.exp_pos _)

private lemma integral_exp_mul_sup'_norm_unit_stdGaussianMatrix_le {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX : ∀ x ∈ X, ‖x‖ = 1) {c : ℝ} (hc : 0 < c) :
    ∫ G, Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      (X.card : ℝ) * ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure m 1) := by
  classical
  set μG := TauCeti.Probability.stdGaussianMatrix m n
  set μχ := TauCeti.Probability.chiMeasure (m : ℝ) 1
  by_cases hm : m = 0
  · subst hm
    have : IsProbabilityMeasure μχ :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    have hz (G : Matrix (Fin 0) (Fin n) ℝ) :
        X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) = 0 := by
      have hx0 (x : EuclideanSpace ℝ (Fin n)) : ‖G.toEuclideanLin x‖ = 0 := by
        rw [Subsingleton.elim (G.toEuclideanLin x) 0, norm_zero]
      simp [hx0, Finset.sup'_const hX_ne]
    simp_rw [hz, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
    have hchi_ge : 1 ≤ ∫ r, Real.exp (c * r) ∂μχ := by
      have hnn : ∀ᵐ r ∂μχ, 1 ≤ Real.exp (c * r) :=
        (ae_nonneg_chiMeasure_nat 0).mono fun r hr ↦ Real.one_le_exp (mul_nonneg hc.le hr)
      have hI : Integrable (fun r : ℝ ↦ Real.exp (c * r)) μχ :=
        TauCeti.Probability.integrable_exp_mul_id_chiMeasure _ 1 c
      simpa using integral_mono_ae (integrable_const 1) hI hnn
    have hcard : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_ne.card_pos
    nlinarith
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set M : Matrix (Fin m) (Fin n) ℝ → ℝ := fun G ↦ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖
  have hM_cont : Continuous M := Continuous.finset_sup'_apply hX_ne fun _ _ ↦
    continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  have hM_int : Integrable (fun G ↦ Real.exp (c * M G)) μG :=
    integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne c
  have hseq (k : ℕ) :
      ∫ G, Real.exp (c * (1 - 1 / ((k : ℝ) + 2)) * M G) ∂μG ≤
        (X.card : ℝ) * ∫ r, Real.exp (c * r) ∂μχ := by
    let η : ℝ≥0 := ⟨1 / ((k : ℝ) + 2), by positivity⟩
    have hη0 : 0 < η := by change (0 : ℝ) < 1 / ((k : ℝ) + 2); positivity
    have hη1 : η < 1 := by
      change (1 : ℝ) / ((k : ℝ) + 2) < 1
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hopfield_eta_le hm_pos X hX_ne hX hc hη0 hη1
  have htend : Tendsto (fun k : ℕ ↦ ∫ G, Real.exp (c * (1 - 1 / ((k : ℝ) + 2)) * M G) ∂μG)
      atTop (𝓝 (∫ G, Real.exp (c * M G) ∂μG)) := by
    refine tendsto_integral_of_dominated_convergence (fun G ↦ Real.exp (c * M G))
      (fun k ↦ (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable)
      hM_int (fun k ↦ ae_of_all _ fun G ↦ ?_) (ae_of_all _ fun G ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hM_nn : 0 ≤ M G := by
        obtain ⟨x₀, hx₀⟩ := hX_ne
        exact (norm_nonneg _).trans (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)
      have h1k : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
        have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
        linarith
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hc.le h1k) hM_nn)
    · have hk_lim :
          Tendsto (fun k : ℕ ↦ c * (1 - 1 / ((k : ℝ) + 2)) * M G) atTop (𝓝 (c * M G)) := by
        have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul c).mul_const (M G)
      exact (Real.continuous_exp.tendsto (c * M G)).comp hk_lim
  exact le_of_tendsto htend (Eventually.of_forall hseq)

/-- **Exponential-moment Hopfield 1-RSB upper bound.** For any nonempty finite set
`X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`), any `m, n : ℕ`,
and `c > 0`,
`∫ G, exp(c * max_{x ∈ X} ‖G x‖) ≤ |X| * ∫ r, exp(c * r) dχ_m(r)`. -/
theorem integral_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix_le {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∫ G, Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      (X.card : ℝ) * ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure m 1) := by
  classical
  set μχ := TauCeti.Probability.chiMeasure (m : ℝ) 1
  let X₁ := X.filter (· ≠ 0)
  by_cases hX₁ : X₁.Nonempty
  · let X' := X₁.image fun x ↦ ‖x‖⁻¹ • x
    have hX'_ne : X'.Nonempty := hX₁.image _
    have hX'_unit : ∀ u ∈ X', ‖u‖ = 1 := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact norm_smul_inv_norm (Finset.mem_filter.mp hx).2
    have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
        Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ≤
          Real.exp (c * X'.sup' hX'_ne fun u ↦ ‖G.toEuclideanLin u‖) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc.le)
      refine Finset.sup'_le hX_ne _ fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; obtain ⟨u₀, hu₀⟩ := hX'_ne
        simp only [map_zero, norm_zero]
        exact (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖G.toEuclideanLin u‖) hu₀)
      · have hx1 : x ∈ X₁ := Finset.mem_filter.mpr ⟨hx, hx0⟩
        have hu1 : ‖x‖⁻¹ • x ∈ X' := Finset.mem_image.mpr ⟨x, hx1, rfl⟩
        have hle1 : ‖G.toEuclideanLin x‖ ≤ ‖G.toEuclideanLin (‖x‖⁻¹ • x)‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_eq_div]
          exact (le_div_iff₀ (norm_pos_iff.mpr hx0)).mpr
            (mul_le_of_le_one_right (norm_nonneg _) (hX x hx))
        exact hle1.trans (Finset.le_sup' (fun u ↦ ‖G.toEuclideanLin u‖) hu1)
    have hmono := integral_mono
      (integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne c)
      (integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X' hX'_ne c) hpt
    have hcard : (X'.card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le X _))
    have hchi_nn : 0 ≤ ∫ r, Real.exp (c * r) ∂μχ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact hmono.trans ((integral_exp_mul_sup'_norm_unit_stdGaussianMatrix_le X' hX'_ne hX'_unit hc
      ).trans (mul_le_mul_of_nonneg_right hcard hchi_nn))
  · have : IsProbabilityMeasure μχ :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    have hzero : ∀ x ∈ X, x = 0 := by
      intro x hx; by_contra hx0; exact hX₁ ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩⟩
    have hz (G : Matrix (Fin m) (Fin n) ℝ) :
        X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) = 0 := by
      refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦ by simp [hzero x hx]) ?_
      obtain ⟨x₀, hx₀⟩ := hX_ne; exact (norm_nonneg _).trans
        (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)
    simp_rw [hz, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
    have hchi_ge : 1 ≤ ∫ r, Real.exp (c * r) ∂μχ := by
      have hnn : ∀ᵐ r ∂μχ, 1 ≤ Real.exp (c * r) :=
        (ae_nonneg_chiMeasure_nat m).mono fun r hr ↦ Real.one_le_exp (mul_nonneg hc.le hr)
      have hI : Integrable (fun r : ℝ ↦ Real.exp (c * r)) μχ :=
        TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c
      simpa using integral_mono_ae (integrable_const 1) hI hnn
    have hcard : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_ne.card_pos
    nlinarith

/-- **Jensen exponential-expectation Hopfield 1-RSB upper bound.** For any nonempty finite set
`X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`) and `c > 0`,
`exp(c * 𝔼[max_{x ∈ X} ‖G x‖]) ≤ |X| * ∫ r, exp(c * r) dχ_m(r)`. -/
theorem exp_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    Real.exp (c * ∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) ≤
      (X.card : ℝ) * ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure m 1) := by
  have hj : Real.exp (∫ G, c * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) ≤
      ∫ G, Real.exp (c * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖))
        ∂(TauCeti.Probability.stdGaussianMatrix m n) :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _)
      ((integrable_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne).const_mul c)
      (integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne c)
  rw [integral_const_mul] at hj
  exact hj.trans (integral_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix_le X hX_ne hX hc)

/-- **Parisi log-moment Hopfield 1-RSB upper bound.** For any nonempty finite set
`X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`) and `c > 0`,
`parisiLogMoment (stdGaussianMatrix m n) c (fun G ↦ max_{x ∈ X} ‖G x‖) ≤
  log |X| / c + parisiLogMoment (chiMeasure m 1) c id`. -/
theorem parisiLogMoment_sup'_norm_toEuclideanLin_stdGaussianMatrix_le {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    parisiLogMoment (TauCeti.Probability.stdGaussianMatrix m n) c
        (fun G ↦ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ≤
      Real.log X.card / c + parisiLogMoment (TauCeti.Probability.chiMeasure m 1) c id := by
  have h1 :=
    integral_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix_le (m := m) X hX_ne hX hc
  have hpos_lhs : 0 < ∫ G, Real.exp (c * X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
      ∂(TauCeti.Probability.stdGaussianMatrix m n) :=
    mgf_pos (integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne c)
  have hpos_chi : 0 < ∫ r, Real.exp (c * r) ∂(TauCeti.Probability.chiMeasure (m : ℝ) 1) :=
    have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (m : ℝ) 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    mgf_pos (TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c)
  have hcard_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX_ne.card_pos
  have hlog := Real.log_le_log hpos_lhs h1
  rw [Real.log_mul hcard_pos.ne' hpos_chi.ne'] at hlog
  rw [parisiLogMoment_def, parisiLogMoment_def]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc.le)
  simpa [div_eq_inv_mul, mul_add, id] using hmul

/-- **Non-asymptotic `1`-RSB positive Hopfield expectation upper bound.** For a nonempty finite set
`X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`) and `c > 0`,
`𝔼[max_{x ∈ X} ‖G x‖] ≤ log |X| / c + parisiLogMoment (chiMeasure m 1) c id`. -/
theorem integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_parisi {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      Real.log X.card / c + parisiLogMoment (TauCeti.Probability.chiMeasure m 1) c id :=
  (integral_le_parisiLogMoment hc
    (integrable_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne)
    (integrable_exp_mul_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne c)).trans
    (parisiLogMoment_sup'_norm_toEuclideanLin_stdGaussianMatrix_le X hX_ne hX hc)

private lemma parisiLogMoment_chiMeasure_le_quad {m : ℕ} {c θ : ℝ}
    (hc : 0 < c) (hcθ : c < θ) :
    parisiLogMoment (TauCeti.Probability.chiMeasure m 1) c id ≤
      θ / 2 - (m : ℝ) / (2 * c) * Real.log (1 - c / θ) := by
  have hθ : 0 < θ := hc.trans hcθ
  set μχ := TauCeti.Probability.chiMeasure (m : ℝ) 1
  set μχ2 := TauCeti.Probability.chiSquaredMeasure (m : ℝ)
  have hpt : ∀ᵐ r ∂μχ,
      Real.exp (c * r) ≤ Real.exp (c * θ / 2) * Real.exp ((c / (2 * θ)) * r ^ 2) :=
    (ae_nonneg_chiMeasure_nat m).mono fun r _ ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ c / (2 * θ) * (r - θ) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith [show c * θ / 2 + c / (2 * θ) * r ^ 2 - c * r = c / (2 * θ) * (r - θ) ^ 2 by
        field_simp [hθ.ne']; ring]
  have hmap_sq : μχ.map (fun r : ℝ ↦ r ^ 2) = μχ2 := by
    have h1 : (TauCeti.Probability.stdGaussianMatrix m 1).map
        (fun G ↦ ‖G.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖) = μχ :=
      map_norm_toEuclideanLin_stdGaussianMatrix (m := m) (by simp)
    have h2 : (TauCeti.Probability.stdGaussianMatrix m 1).map
        (fun G ↦ ‖G.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2) = μχ2 :=
      map_norm_sq_toEuclideanLin_stdGaussianMatrix (m := m) (by simp)
    have hm1 : Measurable (fun G : Matrix (Fin m) (Fin 1) ℝ ↦
        ‖G.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖) :=
      (continuous_norm.comp
        (continuous_toEuclideanCLM_rect.clm_apply continuous_const)).measurable
    rw [← h1, Measure.map_map (by fun_prop : Continuous (fun r : ℝ ↦ r ^ 2)).measurable hm1]
    exact h2
  have ht_lt : c / (2 * θ) < 2⁻¹ := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hmgf_int : Integrable (fun y : ℝ ↦ Real.exp ((c / (2 * θ)) * y)) μχ2 := by
    have hmem : c / (2 * θ) ∈ integrableExpSet id μχ2 := by
      by_cases hm : m = 0
      · subst hm; simp [μχ2]
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hm_pos]
        simpa [Set.mem_Iio, one_div] using ht_lt
    exact integrable_of_mem_integrableExpSet hmem
  have hrhs_int : Integrable (fun r : ℝ ↦ Real.exp (c * θ / 2) *
      Real.exp ((c / (2 * θ)) * r ^ 2)) μχ := by
    have hsq_int : Integrable (fun r : ℝ ↦ Real.exp ((c / (2 * θ)) * r ^ 2)) μχ := by
      have h1 : Integrable (fun y : ℝ ↦ Real.exp ((c / (2 * θ)) * y)) (μχ.map fun r ↦ r ^ 2) := by
        rwa [hmap_sq]
      exact (integrable_map_measure (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
        (by fun_prop : Continuous (fun r : ℝ ↦ r ^ 2)).measurable.aemeasurable).mp h1
    exact hsq_int.const_mul _
  have hint := integral_mono_ae (TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c)
    hrhs_int hpt
  have hrhs_eq : ∫ r, Real.exp (c * θ / 2) * Real.exp ((c / (2 * θ)) * r ^ 2) ∂μχ =
      Real.exp (c * θ / 2) * (1 - c / θ) ^ (-(m : ℝ) / 2) := by
    rw [integral_const_mul]
    have hmap_int : ∫ r, Real.exp ((c / (2 * θ)) * r ^ 2) ∂μχ =
        ∫ y, Real.exp ((c / (2 * θ)) * y) ∂μχ2 := by
      have hmp_sq : MeasurePreserving (fun r : ℝ ↦ r ^ 2) μχ μχ2 := ⟨by fun_prop, hmap_sq⟩
      exact integral_comp_mp hmp_sq
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    rw [hmap_int]
    have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg m) ht_lt
    simp only [mgf, id] at hmgf
    rw [hmgf, show 1 - 2 * (c / (2 * θ)) = 1 - c / θ by field_simp [hθ.ne']]
    congr 1; ring
  have hpos_lhs : 0 < ∫ r, Real.exp (c * r) ∂μχ :=
    have : IsProbabilityMeasure μχ :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    mgf_pos (TauCeti.Probability.integrable_exp_mul_id_chiMeasure (m : ℝ) 1 c)
  have h1cθ : 0 < 1 - c / θ := sub_pos.mpr ((div_lt_one hθ).mpr hcθ)
  have hlog := Real.log_le_log hpos_lhs (hint.trans_eq hrhs_eq)
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos h1cθ _).ne',
    Real.log_exp, Real.log_rpow h1cθ] at hlog
  rw [parisiLogMoment_def]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc.le)
  refine hmul.trans_eq ?_
  field_simp [hc.ne']
  ring

/-- **Scaled non-asymptotic `1`-RSB positive Hopfield upper bound.** For any `m ≥ 1`, nonempty
finite set `X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`),
and any `u ∈ (0, 1)`,
`𝔼[max_{x ∈ X} ‖G x‖] / √m ≤ (log |X| / m) / u - log(1 - u) / (2 u) + 1 / 2`. -/
theorem div_sqrt_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le {m n : ℕ} (hm : 0 < m)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(m : ℝ) ≤
      (Real.log X.card / (m : ℝ)) / u - Real.log (1 - u) / (2 * u) + 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hc : 0 < u * √(m : ℝ) := mul_pos hu0 hsqrt_pos
  have hcθ : u * √(m : ℝ) < √(m : ℝ) := (mul_lt_iff_lt_one_left hsqrt_pos).mpr hu1
  have h1 := (integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_parisi (m := m)
      X hX_ne hX hc).trans
    (add_le_add le_rfl (parisiLogMoment_chiMeasure_le_quad (m := m) hc hcθ))
  have hdiv := div_le_div_of_nonneg_right h1 hsqrt_pos.le
  refine hdiv.trans_eq ?_
  have hcu : u * √(m : ℝ) / √(m : ℝ) = u := by field_simp [hsqrt_pos.ne']
  rw [hcu]
  field_simp [hm_pos.ne', hsqrt_pos.ne', hu0.ne']
  rw [show √(m : ℝ) ^ 2 = (m : ℝ) from Real.sq_sqrt hm_pos.le]
  ring

/-! ### 2. Negative-temperature non-asymptotic `1`-RSB Hopfield lower bounds -/

private lemma parisiLogMoment_neg_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {X : Ω → ℝ}
    (hX : Integrable X μ) (hexp : Integrable (fun ω ↦ Real.exp (-c * X ω)) μ) :
    parisiLogMoment μ (-c) X ≤ ∫ ω, X ω ∂μ := by
  have heq : parisiLogMoment μ (-c) X = -parisiLogMoment μ c (-X) := by
    rw [parisiLogMoment_def, parisiLogMoment_def]
    simp only [Pi.neg_apply, mul_neg, neg_mul, inv_neg]
  rw [heq]
  have h1 := integral_le_parisiLogMoment hc hX.neg (by simpa [mul_neg, neg_mul] using hexp)
  rw [show (∫ ω, (-X) ω ∂μ) = -∫ ω, X ω ∂μ from integral_neg X] at h1
  linarith

private lemma integrable_norm_toEuclideanLin_inf'_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) :=
    Continuous.finset_inf'_apply hX_ne fun _ _ ↦
      continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  refine (integrable_sup'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' hX_ne _ fun _ _ ↦ norm_nonneg _)]
  obtain ⟨x₀, hx₀⟩ := hX_ne
  exact (Finset.inf'_le (fun x ↦ ‖G.toEuclideanLin x‖) hx₀).trans
    (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)

private lemma integrable_exp_neg_mul_sqrt_chiSquaredMeasure (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * √x)) (TauCeti.Probability.chiSquaredMeasure m) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (m : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (Real.sqrt_nonneg _))

/-- **Negative-temperature Parisi Hopfield lower bound.** For any nonempty finite set
`X ⊂ EuclideanSpace ℝ (Fin n)` of unit vectors (`∀ x ∈ X, ‖x‖ = 1`), any `m, n : ℕ`, and
`c > 0`,
`parisiLogMoment (chiSquaredMeasure m) (-c) Real.sqrt - log |X| / c ≤
  𝔼[min_{x ∈ X} ‖G x‖]`. -/
theorem le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix_parisi {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1)
    {c : ℝ} (hc : 0 < c) :
    parisiLogMoment (TauCeti.Probability.chiSquaredMeasure m) (-c) Real.sqrt -
        Real.log X.card / c ≤
      ∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  classical
  set μG := TauCeti.Probability.stdGaussianMatrix m n
  set μχ2 := TauCeti.Probability.chiSquaredMeasure (m : ℝ)
  have hexp_int : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-c * X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)) μG :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul (Continuous.finset_inf'_apply hX_ne
        fun _ _ ↦ continuous_norm.comp
          (continuous_toEuclideanCLM_rect.clm_apply continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (Finset.le_inf' hX_ne _ fun _ _ ↦ norm_nonneg _)))
  have hj := parisiLogMoment_neg_le_integral hc
    (integrable_norm_toEuclideanLin_inf'_stdGaussianMatrix X hX_ne) hexp_int
  have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
      Real.exp (-c * X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ≤
        ∑ x ∈ X, Real.exp (-c * ‖G.toEuclideanLin x‖) := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
    rw [hx₀_eq]
    exact Finset.single_le_sum (f := fun x ↦ Real.exp (-c * ‖G.toEuclideanLin x‖))
      (fun _ _ ↦ (Real.exp_pos _).le) hx₀
  have hterm_int (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (-c * ‖G.toEuclideanLin x‖)) μG :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp
        (continuous_toEuclideanCLM_rect.clm_apply continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (norm_nonneg _)))
  have hsum_eq : ∑ x ∈ X, ∫ G, Real.exp (-c * ‖G.toEuclideanLin x‖) ∂μG =
      (X.card : ℝ) * ∫ y, Real.exp (-c * √y) ∂μχ2 := by
    have hsingle (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X) :
        ∫ G, Real.exp (-c * ‖G.toEuclideanLin x‖) ∂μG = ∫ y, Real.exp (-c * √y) ∂μχ2 := by
      have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖ ^ 2) :=
        (continuous_norm.comp
          (continuous_toEuclideanCLM_rect.clm_apply continuous_const)).pow 2
      have hmp_sq : MeasurePreserving
          (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖ ^ 2) μG μχ2 :=
        ⟨hcont.measurable,
          map_norm_sq_toEuclideanLin_stdGaussianMatrix (m := m) (n := n) (hX x hx)⟩
      have h1 := integral_comp_mp hmp_sq
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt) :
          Continuous fun y : ℝ ↦ Real.exp (-c * √y)).measurable
      refine Eq.trans ?_ h1
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      simp [Real.sqrt_sq (norm_nonneg _)]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  have hint_le : ∫ G, Real.exp (-c * X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ∂μG ≤
      (X.card : ℝ) * ∫ y, Real.exp (-c * √y) ∂μχ2 :=
    (integral_mono hexp_int (integrable_finsetSum X fun x _ ↦ hterm_int x) hpt).trans_eq
      (by rw [integral_finsetSum X fun x _ ↦ hterm_int x, hsum_eq])
  have hpos_lhs : 0 < ∫ G, Real.exp (-c * X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) ∂μG :=
    mgf_pos hexp_int
  have hpos_rhs_chi : 0 < ∫ y, Real.exp (-c * √y) ∂μχ2 :=
    have : IsProbabilityMeasure μχ2 :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    mgf_pos (integrable_exp_neg_mul_sqrt_chiSquaredMeasure m hc.le)
  have hcard_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX_ne.card_pos
  have hlog := Real.log_le_log hpos_lhs hint_le
  rw [Real.log_mul hcard_pos.ne' hpos_rhs_chi.ne'] at hlog
  have hneg_inv : (-c)⁻¹ ≤ 0 := inv_nonpos.mpr (neg_nonpos.mpr hc.le)
  have hmul := mul_le_mul_of_nonpos_left hlog hneg_inv
  refine le_trans (le_of_eq ?_) (hmul.trans hj)
  rw [parisiLogMoment_def]
  simp only [neg_mul]
  field_simp [hc.ne']
  ring

/-- **Three-piece concave-secant exponential bound for `chiSquaredMeasure`.** For `m : ℕ`,
`0 ≤ t`, and `0 < a < b`, `∫ exp(-t * √x) dχ²_m(x) ≤ (1 + 2t / √a)^{-m/2} +
exp(-t √a √b / (√a + √b)) * (1 + 2t / (√a + √b))^{-m/2} + exp(-t √b)`. -/
theorem integral_exp_neg_mul_sqrt_chiSquaredMeasure_le (m : ℕ) {t a b : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hab : a < b) :
    ∫ x, Real.exp (-t * √x) ∂(TauCeti.Probability.chiSquaredMeasure m) ≤
      (1 + 2 * t / √a) ^ (-(m : ℝ) / 2) +
        Real.exp (-t * (√a * √b / (√a + √b))) * (1 + 2 * t / (√a + √b)) ^ (-(m : ℝ) / 2) +
        Real.exp (-t * √b) := by
  set μχ2 := TauCeti.Probability.chiSquaredMeasure (m : ℝ)
  have : IsProbabilityMeasure μχ2 :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hb : 0 < b := ha.trans hab
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hsab : 0 < √a + √b := add_pos hsa hsb
  have hpt : ∀ᵐ x ∂μχ2, Real.exp (-t * √x) ≤
      Real.exp (-(t / √a) * x) +
        Real.exp (-t * (√a * √b / (√a + √b))) * Real.exp (-(t / (√a + √b)) * x) +
        Real.exp (-t * √b) :=
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure m).mono fun x hx ↦ by
      have h1_nn : 0 ≤ Real.exp (-(t / √a) * x) := (Real.exp_pos _).le
      have h2_nn : 0 ≤ Real.exp (-t * (√a * √b / (√a + √b))) *
          Real.exp (-(t / (√a + √b)) * x) := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have h3_nn : 0 ≤ Real.exp (-t * √b) := (Real.exp_pos _).le
      rcases le_or_gt x a with hxa | hax
      · have hsq : x / √a ≤ √x := by
          rw [div_le_iff₀ hsa]
          calc x = √x * √x := (Real.mul_self_sqrt hx).symm
            _ ≤ √x * √a := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxa) (Real.sqrt_nonneg _)
        have hexp : Real.exp (-t * √x) ≤ Real.exp (-(t / √a) * x) :=
          Real.exp_le_exp.mpr (by nlinarith [show -(t / √a) * x = -t * (x / √a) by ring])
        linarith
      · rcases le_or_gt x b with hxb | hbx
        · have hsec : √a * √b / (√a + √b) + x / (√a + √b) ≤ √x := by
            rw [← add_div, div_le_iff₀ hsab]
            have h0 : 0 ≤ (√x - √a) * (√b - √x) := mul_nonneg
              (sub_nonneg.mpr (Real.sqrt_le_sqrt hax.le))
              (sub_nonneg.mpr (Real.sqrt_le_sqrt hxb))
            have hxsq : √x * √x = x := Real.mul_self_sqrt hx
            nlinarith
          have hexp : Real.exp (-t * √x) ≤
              Real.exp (-t * (√a * √b / (√a + √b))) * Real.exp (-(t / (√a + √b)) * x) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by
              nlinarith [show -t * (√a * √b / (√a + √b)) + -(t / (√a + √b)) * x =
                -t * (√a * √b / (√a + √b) + x / (√a + √b)) by ring])
          linarith
        · have hexp : Real.exp (-t * √x) ≤ Real.exp (-t * √b) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hbx.le)
              (neg_nonpos.mpr ht))
          linarith
  have hneg_mgf (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μχ2 ∧
        ∫ x, Real.exp (-s * x) ∂μχ2 = (1 + 2 * s) ^ (-(m : ℝ) / 2) := by
    have hlt : -s < 2⁻¹ := by linarith
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μχ2 := by
      have hmem : -s ∈ integrableExpSet id μχ2 := by
        by_cases hm : m = 0
        · subst hm; simp [μχ2]
        · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
          simpa [Set.mem_Iio, one_div] using hlt
      exact integrable_of_mem_integrableExpSet hmem
    have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg m) hlt
    simp only [mgf, id] at hmgf
    refine ⟨hint, hmgf.trans ?_⟩
    congr 1 <;> ring
  have h1 := hneg_mgf (t / √a) (div_nonneg ht hsa.le)
  have h2 := hneg_mgf (t / (√a + √b)) (div_nonneg ht hsab.le)
  have hrhs_int : Integrable (fun x : ℝ ↦
      Real.exp (-(t / √a) * x) +
        Real.exp (-t * (√a * √b / (√a + √b))) * Real.exp (-(t / (√a + √b)) * x) +
        Real.exp (-t * √b)) μχ2 :=
    (h1.1.add (h2.1.const_mul _)).add (integrable_const _)
  have hint_le :=
    integral_mono_ae (integrable_exp_neg_mul_sqrt_chiSquaredMeasure m ht) hrhs_int hpt
  have hadd1 :=
    integral_add (h1.1.add (h2.1.const_mul (Real.exp (-t * (√a * √b / (√a + √b))))))
      (integrable_const (Real.exp (-t * √b)))
  have hadd2 :=
    integral_add h1.1 (h2.1.const_mul (Real.exp (-t * (√a * √b / (√a + √b)))))
  have hrhs_eq : ∫ x, (Real.exp (-(t / √a) * x) +
        Real.exp (-t * (√a * √b / (√a + √b))) * Real.exp (-(t / (√a + √b)) * x) +
        Real.exp (-t * √b)) ∂μχ2 =
      (1 + 2 * t / √a) ^ (-(m : ℝ) / 2) +
        Real.exp (-t * (√a * √b / (√a + √b))) * (1 + 2 * t / (√a + √b)) ^ (-(m : ℝ) / 2) +
        Real.exp (-t * √b) := by
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const, probReal_univ, one_smul, h1.2, h2.2]
    simp [mul_div_assoc']
  exact hint_le.trans_eq hrhs_eq

/-- **Unit-slope three-piece exponential bound for `chiSquaredMeasure`.**
`∫ x, exp(-√x) dχ²_m(x) ≤ 5^{-m/2} + exp(-1/3) * (7/3)^{-m/2} + exp(-1)`. -/
theorem integral_exp_neg_sqrt_chiSquaredMeasure_le (m : ℕ) :
    ∫ x, Real.exp (-√x) ∂(TauCeti.Probability.chiSquaredMeasure m) ≤
      (5 : ℝ) ^ (-(m : ℝ) / 2) +
        Real.exp (-1 / 3) * (7 / 3 : ℝ) ^ (-(m : ℝ) / 2) + Real.exp (-1) := by
  have h := integral_exp_neg_mul_sqrt_chiSquaredMeasure_le m zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  have hs14 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hs14, Real.sqrt_one] using
    (le_of_eq_of_le (by simp) (h.trans_eq (by norm_num [hs14])))

/-- **Eight-thirds three-piece exponential bound for `chiSquaredMeasure`.**
`∫ x, exp(-(8/3) * √x) dχ²_m(x) ≤ 17^{-m/2} + exp(-2/3) * 5^{-m/2} + exp(-8/3)`. -/
theorem integral_exp_neg_eight_thirds_sqrt_chiSquaredMeasure_le (m : ℕ) :
    ∫ x, Real.exp (-(8 / 3 : ℝ) * √x) ∂(TauCeti.Probability.chiSquaredMeasure m) ≤
      (17 : ℝ) ^ (-(m : ℝ) / 2) +
        Real.exp (-2 / 3) * (5 : ℝ) ^ (-(m : ℝ) / 2) + Real.exp (-8 / 3) := by
  have h := integral_exp_neg_mul_sqrt_chiSquaredMeasure_le m (by norm_num : (0 : ℝ) ≤ 8 / 3)
    (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (1 / 9 : ℝ) < 1)
  have hs19 : √(1 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h.trans_eq (by norm_num [hs19])

/-- **Scaled non-asymptotic `1`-RSB negative Hopfield lower bound.** For any `m ≥ 1`, nonempty
finite set `X ⊂ EuclideanSpace ℝ (Fin n)` of unit vectors (`∀ x ∈ X, ‖x‖ = 1`), and any `u > 0`,
`min(log(1 + 4u) / (2u), min(1/3 + log(1 + 4u/3) / (2u), 1)) - (log 3 + log |X|) / (u * m) ≤
  𝔼[min_{x ∈ X} ‖G x‖] / √m`. -/
theorem le_div_sqrt_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix {m n : ℕ} (hm : 0 < m)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1)
    {u : ℝ} (hu : 0 < u) :
    min (Real.log (1 + 4 * u) / (2 * u))
        (min (1 / 3 + Real.log (1 + 4 * u / 3) / (2 * u)) 1) -
        (Real.log 3 + Real.log X.card) / (u * (m : ℝ)) ≤
      (∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set c : ℝ := u * √(m : ℝ)
  have hc : 0 < c := mul_pos hu hsqrt_pos
  set μχ2 := TauCeti.Probability.chiSquaredMeasure (m : ℝ)
  have : IsProbabilityMeasure μχ2 :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hparisi :=
    le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix_parisi (m := m) X hX_ne hX hc
  have hchi := integral_exp_neg_mul_sqrt_chiSquaredMeasure_le m hc.le
    (by positivity : (0 : ℝ) < (m : ℝ) / 4) (by linarith : (m : ℝ) / 4 < (m : ℝ))
  have hsm4 : √((m : ℝ) / 4) = √(m : ℝ) / 2 := by
    rw [Real.sqrt_div hm_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hterm1 : 1 + 2 * c / √((m : ℝ) / 4) = 1 + 4 * u := by
    rw [hsm4]; dsimp [c]; field_simp [hsqrt_pos.ne']; ring
  have hterm2_exp : -c * (√((m : ℝ) / 4) * √(m : ℝ) / (√((m : ℝ) / 4) + √(m : ℝ))) =
      -(u * (m : ℝ) / 3) := by
    rw [hsm4]; dsimp [c]
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc -(u * √(m : ℝ)) * (√(m : ℝ) / 2 * √(m : ℝ) / (√(m : ℝ) / 2 + √(m : ℝ)))
        = -(u * ((√(m : ℝ) * √(m : ℝ)) * √(m : ℝ))) / (3 * √(m : ℝ)) := by ring
      _ = -(u * ((m : ℝ) * √(m : ℝ))) / (3 * √(m : ℝ)) := by rw [hsq]
      _ = -(u * (m : ℝ) / 3) := by field_simp [hsqrt_pos.ne']
  have hterm2_base : 1 + 2 * c / (√((m : ℝ) / 4) + √(m : ℝ)) = 1 + 4 * u / 3 := by
    rw [hsm4]; dsimp [c]; field_simp [hsqrt_pos.ne']; ring
  have hterm3 : -c * √(m : ℝ) = -(u * (m : ℝ)) := by
    dsimp [c]; rw [neg_mul, mul_assoc, Real.mul_self_sqrt hm_pos.le]
  rw [hterm1, hterm2_exp, hterm2_base, hterm3] at hchi
  set T₁ := (1 + 4 * u) ^ (-(m : ℝ) / 2)
  set T₂ := Real.exp (-(u * (m : ℝ) / 3)) * (1 + 4 * u / 3) ^ (-(m : ℝ) / 2)
  set T₃ := Real.exp (-(u * (m : ℝ)))
  set M_T := max T₁ (max T₂ T₃)
  have hM_pos : 0 < M_T :=
    lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsum_le : T₁ + T₂ + T₃ ≤ 3 * M_T := by
    linarith [le_max_left T₁ (max T₂ T₃),
      (le_max_left T₂ T₃).trans (le_max_right T₁ (max T₂ T₃)),
      (le_max_right T₂ T₃).trans (le_max_right T₁ (max T₂ T₃))]
  have hchi_pos : 0 < ∫ x, Real.exp (-c * √x) ∂μχ2 :=
    mgf_pos (integrable_exp_neg_mul_sqrt_chiSquaredMeasure m hc.le)
  have hlog_chi : Real.log (∫ x, Real.exp (-c * √x) ∂μχ2) ≤ Real.log 3 + Real.log M_T := by
    refine (Real.log_le_log hchi_pos (hchi.trans hsum_le)).trans_eq ?_
    rw [Real.log_mul (by norm_num) hM_pos.ne']
  have hdiv_parisi : (parisiLogMoment μχ2 (-c) Real.sqrt - Real.log X.card / c) / √(m : ℝ) ≤
      (∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(m : ℝ) :=
    div_le_div_of_nonneg_right hparisi hsqrt_pos.le
  refine le_trans ?_ hdiv_parisi
  have hpm_eq : (parisiLogMoment μχ2 (-c) Real.sqrt - Real.log X.card / c) / √(m : ℝ) =
      -(Real.log (∫ x, Real.exp (-c * √x) ∂μχ2)) / (u * (m : ℝ)) -
        Real.log X.card / (u * (m : ℝ)) := by
    rw [parisiLogMoment_def]
    have hcm : c * √(m : ℝ) = u * (m : ℝ) := by
      dsimp [c]; rw [mul_assoc, Real.mul_self_sqrt hm_pos.le]
    field_simp [hc.ne', hsqrt_pos.ne', hu.ne', hm_pos.ne']
    have h_alg (Z : ℝ) : Z * u * (m : ℝ) = c * Z * √(m : ℝ) := by
      calc Z * u * (m : ℝ) = Z * (u * (m : ℝ)) := mul_assoc _ _ _
        _ = Z * (c * √(m : ℝ)) := by rw [← hcm]
        _ = c * Z * √(m : ℝ) := by ring
    exact h_alg _
  rw [hpm_eq]
  have hmin_le : min (Real.log (1 + 4 * u) / (2 * u))
        (min (1 / 3 + Real.log (1 + 4 * u / 3) / (2 * u)) 1) ≤
      -Real.log M_T / (u * (m : ℝ)) := by
    have hlog_T1 : Real.log T₁ = -((m : ℝ) / 2) * Real.log (1 + 4 * u) := by
      dsimp [T₁]; rw [Real.log_rpow (by linarith)]; ring
    have hlog_T2 : Real.log T₂ =
        -(u * (m : ℝ) / 3) + -((m : ℝ) / 2) * Real.log (1 + 4 * u / 3) := by
      dsimp [T₂]
      rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_exp, Real.log_rpow (by linarith)]
      ring
    have hlog_T3 : Real.log T₃ = -(u * (m : ℝ)) := by dsimp [T₃]; rw [Real.log_exp]
    have hMT_le : Real.log M_T ≤ max (Real.log T₁) (max (Real.log T₂) (Real.log T₃)) := by
      rcases le_total T₂ T₃ with h23 | h32
      · have hmax23 : max T₂ T₃ = T₃ := max_eq_right h23
        rcases le_total T₁ T₃ with h13 | h31
        · simp [M_T, hmax23, max_eq_right h13]
        · simp [M_T, hmax23, max_eq_left h31]
      · have hmax23 : max T₂ T₃ = T₂ := max_eq_left h32
        rcases le_total T₁ T₂ with h12 | h21
        · simp [M_T, hmax23, max_eq_right h12]
        · simp [M_T, hmax23, max_eq_left h21]
    set M_rhs := min (Real.log (1 + 4 * u) / (2 * u))
      (min (1 / 3 + Real.log (1 + 4 * u / 3) / (2 * u)) 1)
    have hum : 0 < u * (m : ℝ) := mul_pos hu hm_pos
    have h1_le : Real.log T₁ ≤ -(u * (m : ℝ)) * M_rhs := by
      have hmin1 : M_rhs ≤ Real.log (1 + 4 * u) / (2 * u) := min_le_left _ _
      have hm1 := mul_le_mul_of_nonpos_left hmin1 (neg_nonpos.mpr hum.le)
      refine le_trans ?_ hm1
      rw [hlog_T1]; field_simp [hu.ne']; ring_nf; rfl
    have h2_le : Real.log T₂ ≤ -(u * (m : ℝ)) * M_rhs := by
      have hmin2 : M_rhs ≤ 1 / 3 + Real.log (1 + 4 * u / 3) / (2 * u) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hm2 := mul_le_mul_of_nonpos_left hmin2 (neg_nonpos.mpr hum.le)
      refine le_trans ?_ hm2
      rw [hlog_T2]; field_simp [hu.ne']; ring_nf; rfl
    have h3_le : Real.log T₃ ≤ -(u * (m : ℝ)) * M_rhs := by
      have hmin3 : M_rhs ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hm3 := mul_le_mul_of_nonpos_left hmin3 (neg_nonpos.mpr hum.le)
      refine le_trans ?_ hm3
      rw [hlog_T3]; ring_nf; rfl
    rw [le_div_iff₀ hum, ← le_neg]
    exact hMT_le.trans ((max_le h1_le (max_le h2_le h3_le)).trans (by ring_nf; rfl))
  have hlog_neg : -(Real.log 3 + Real.log M_T) / (u * (m : ℝ)) ≤
      -(Real.log (∫ x, Real.exp (-c * √x) ∂μχ2)) / (u * (m : ℝ)) :=
    div_le_div_of_nonneg_right (neg_le_neg hlog_chi) (by positivity)
  have hsplit_lhs : -(Real.log 3 + Real.log M_T) / (u * (m : ℝ)) -
      Real.log X.card / (u * (m : ℝ)) =
      -Real.log M_T / (u * (m : ℝ)) - (Real.log 3 + Real.log X.card) / (u * (m : ℝ)) := by ring
  linarith

end HopfieldRSBBounds

/-! ### 3. Non-vacuity and sharpness witnesses -/

section HopfieldWitnesses

/-- **Exact 1D base-case evaluation (`m = n = 1`).** For `X = {e₀}` in `EuclideanSpace ℝ (Fin 1)`,
`∫ G, max_{x ∈ X} ‖G x‖ ∂(stdGaussianMatrix 1 1) = √(2 / π)`. -/
theorem integral_sup'_norm_stdGaussianMatrix_one_one :
    ∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        ({EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).sup'
          (Finset.singleton_nonempty _) (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix 1 1) =
      √(2 / Real.pi) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsup : (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦
        ({e₀} : Finset (EuclideanSpace ℝ (Fin 1))).sup' (Finset.singleton_nonempty _)
          (fun x ↦ ‖G.toEuclideanLin x‖)) =
      fun G ↦ ‖G.toEuclideanLin e₀‖ := by
    ext G; simp
  rw [hsup]
  have hmap := map_norm_toEuclideanLin_stdGaussianMatrix (m := 1) (n := 1) he₀
  have hcont : Continuous (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ ‖G.toEuclideanLin e₀‖) :=
    continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  have hmp : MeasurePreserving
      (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ ‖G.toEuclideanLin e₀‖)
      (TauCeti.Probability.stdGaussianMatrix 1 1) (TauCeti.Probability.chiMeasure (1 : ℕ) 1) :=
    ⟨hcont.measurable, hmap⟩
  have heq : ∫ G : Matrix (Fin 1) (Fin 1) ℝ, ‖G.toEuclideanLin e₀‖
        ∂(TauCeti.Probability.stdGaussianMatrix 1 1) =
      ∫ r : ℝ, r ∂(TauCeti.Probability.chiMeasure (1 : ℕ) 1) :=
    integral_comp_mp hmp measurable_id
  rw [heq, Nat.cast_one, TauCeti.Probability.integral_id_chiMeasure (k := 1) (s := 1)
    zero_le_one zero_lt_one]
  have hg12 : Real.Gamma (1 / 2 : ℝ) = √Real.pi := Real.Gamma_one_half_eq
  have hg1 : Real.Gamma 1 = 1 := Real.Gamma_one
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, hg1, hg12]
  rw [show 1 * √2 * 1 / √Real.pi = √(2 / Real.pi) by
    rw [one_mul, mul_one, Real.sqrt_div zero_le_two]]

/-- **Non-degenerate 2D binary Hopfield witness (`m = n = 2`).** There exists a 2-element subset
`X ⊂ EuclideanSpace ℝ (Fin 2)` of unit binary vectors `{±1/√2}^2` simultaneously satisfying both the
positive and negative non-asymptotic `1`-RSB Hopfield bounds. -/
theorem exists_fin_two_unit_binary_hopfield_witness :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX_ne : X.Nonempty),
      X.card = 2 ∧ (∀ x ∈ X, ‖x‖ = 1) ∧
        (∀ x ∈ X, ∀ j : Fin 2, x j = 1 / √2 ∨ x j = -(1 / √2)) ∧
        ((∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
            ∂(TauCeti.Probability.stdGaussianMatrix 2 2)) / √2 ≤
          (Real.log 2 / 2) / (1 / 2) - Real.log (1 - 1 / 2) / (2 * (1 / 2)) + 1 / 2) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, -(1 / √2)]
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hpos : (0 : ℝ) < 1 / √2 := by positivity
    simp only [x₁, x₂, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {x₁, x₂}
  have hX_ne : X.Nonempty := ⟨x₁, Finset.mem_insert_self x₁ _⟩
  have hcard : X.card = 2 := Finset.card_pair hx₁₂
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ X) : ‖x‖ = 1 := by
    have hsq : ∑ j : Fin 2, x j ^ 2 = 1 := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        simp [x₁, x₂, Fin.sum_univ_two, Real.sq_sqrt zero_le_two] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, hsq]
  have hbin (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ X) (j : Fin 2) :
      x j = 1 / √2 ∨ x j = -(1 / √2) := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> fin_cases j <;> simp [x₁, x₂]
  have hup := div_sqrt_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le (m := 2) (n := 2)
    two_pos X hX_ne (fun x hx ↦ (hnorm x hx).le) (u := 1 / 2) (by norm_num) (by norm_num)
  rw [hcard] at hup
  exact ⟨X, hX_ne, hcard, hnorm, hbin, hup⟩

/-- **Unit-norm hypothesis sharpness for the negative Hopfield lower bound.** When `X = {0}`
(violating `∀ x ∈ X, ‖x‖ = 1`), the expected infimum vanishes while the `1`-RSB negative-temperature
lower bound at `c = 8 / 3` is strictly positive. -/
theorem not_le_integral_inf'_norm_zero_set :
    ∫ G : Matrix (Fin 1) (Fin 1) ℝ,
        ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset _).inf' (Finset.singleton_nonempty _)
          (fun x ↦ ‖G.toEuclideanLin x‖) ∂(TauCeti.Probability.stdGaussianMatrix 1 1) <
      parisiLogMoment (TauCeti.Probability.chiSquaredMeasure 1) (-(8 / 3 : ℝ)) Real.sqrt -
        Real.log ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset _).card / (8 / 3 : ℝ) := by
  have hLHS : ∫ G : Matrix (Fin 1) (Fin 1) ℝ,
      ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset _).inf' (Finset.singleton_nonempty _)
        (fun x ↦ ‖G.toEuclideanLin x‖) ∂(TauCeti.Probability.stdGaussianMatrix 1 1) = 0 := by
    simp
  rw [hLHS, Finset.card_singleton, Nat.cast_one, Real.log_one, zero_div, sub_zero,
    parisiLogMoment_def]
  set μχ2 := TauCeti.Probability.chiSquaredMeasure (1 : ℝ)
  have : IsProbabilityMeasure μχ2 :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(8 / 3 : ℝ) * √x)) μχ2 := by
    simpa only [Nat.cast_one] using
      integrable_exp_neg_mul_sqrt_chiSquaredMeasure 1 (by norm_num : (0 : ℝ) ≤ 8 / 3)
  have hlt : ∫ x, Real.exp (-(8 / 3 : ℝ) * √x) ∂μχ2 < 1 := by
    have h8 : ∫ x, Real.exp (-(8 / 3 : ℝ) * √x) ∂μχ2 ≤
        (17 : ℝ) ^ (-(1 : ℝ) / 2) +
          Real.exp (-2 / 3) * (5 : ℝ) ^ (-(1 : ℝ) / 2) + Real.exp (-8 / 3) := by
      simpa only [Nat.cast_one] using integral_exp_neg_eight_thirds_sqrt_chiSquaredMeasure_le 1
    have hrhs_lt : (17 : ℝ) ^ (-(1 : ℝ) / 2) +
        Real.exp (-2 / 3) * (5 : ℝ) ^ (-(1 : ℝ) / 2) + Real.exp (-8 / 3) < 1 := by
      have h17 : (17 : ℝ) ^ (-(1 : ℝ) / 2) < 1 / 4 := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
          inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
        norm_num
      have h5 : (5 : ℝ) ^ (-(1 : ℝ) / 2) < 1 / 2 := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
          inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
        norm_num
      have he23 : Real.exp (-2 / 3 : ℝ) < 3 / 5 := by
        rw [show (-2 / 3 : ℝ) = -(2 / 3) by ring, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      have he83 : Real.exp (-8 / 3 : ℝ) < 3 / 11 := by
        rw [show (-8 / 3 : ℝ) = -(8 / 3) by ring, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (8 / 3 : ℝ) ≠ 0)]
      nlinarith [Real.exp_pos (-2 / 3 : ℝ)]
    exact h8.trans_lt hrhs_lt
  have hpos : 0 < ∫ x, Real.exp (-(8 / 3 : ℝ) * √x) ∂μχ2 := mgf_pos hexp_int
  have hlog_neg : Real.log (∫ x, Real.exp (-(8 / 3 : ℝ) * √x) ∂μχ2) < 0 := Real.log_neg hpos hlt
  have hneg_inv : (-(8 / 3 : ℝ))⁻¹ < 0 := by norm_num
  exact mul_pos_of_neg_of_neg hneg_inv hlog_neg

/-- **Spherical threshold sharpness (`c = θ` boundary).** At the boundary exponent `1 / 2` for
`‖G e₀‖ ^ 2` under `stdGaussianMatrix 1 1`, `exp ((1 / 2) * ‖G e₀‖ ^ 2)` is not integrable. -/
theorem not_integrable_exp_norm_sq_div_gamma_threshold :
    ¬ Integrable (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦
      Real.exp ((1 / 2 : ℝ) * ‖G.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2))
      (TauCeti.Probability.stdGaussianMatrix 1 1) := by
  intro hint
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcont : Continuous (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ ‖G.toEuclideanLin e₀‖ ^ 2) :=
    (continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)).pow 2
  have h1 : Integrable (fun y : ℝ ↦ Real.exp ((1 / 2 : ℝ) * y))
      ((TauCeti.Probability.stdGaussianMatrix 1 1).map fun G ↦ ‖G.toEuclideanLin e₀‖ ^ 2) :=
    (integrable_map_measure (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
      hcont.measurable.aemeasurable).mpr hint
  rw [map_norm_sq_toEuclideanLin_stdGaussianMatrix (m := 1) (n := 1) he₀, Nat.cast_one] at h1
  have hmem : (1 / 2 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 1) := h1
  rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure one_pos] at hmem
  norm_num at hmem

end HopfieldWitnesses

end ProbabilityTheory
