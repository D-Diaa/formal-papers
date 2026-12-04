module

public import PaperLib.Probability.StochasticProcess.GaussianJetCovariance

/-!
# Witnesses for Smooth Gaussian Field Jet Covariance Identities

This module provides non-vacuity and sharpness witnesses for
`PaperLib.Probability.StochasticProcess.GaussianJetCovariance`:

* `ProbabilityTheory.cosineGaussianField` on `stdGaussianProd`: a smooth centered stationary
  unit-variance Gaussian field (`IsSmoothGaussianField`) with covariance `Real.cos ((t - s) 0)`,
  giving an active witness for all unit-variance and stationary jet covariance theorems.
* `ProbabilityTheory.rampGaussianField` on `gaussianReal 0 1`: a smooth centered nonstationary
  Gaussian field (`IsSmoothGaussianField`) with `E[Y(0) * ∂₀Y(0)] = 1 ≠ 0`, separating
  constant variance / stationarity from general `IsSmoothGaussianField`.
* `ProbabilityTheory.not_isSmoothGaussianField_uncentered`: a smooth unit-variance Gaussian field
  failing centeredness (`E[Y(0)] = 1 ≠ 0`), showing `integral_eq_zero` is nontrivial.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Positive and negative witnesses: non-vacuity and sharpness -/

section Witnesses

/-- **Cosine Gaussian field** `X(t, ω) = g₁(ω) * cos(t₀) + g₂(ω) * sin(t₀)` where `(g₁, g₂)` are
independent standard normal variables (`gaussianReal 0 1`) on `ℝ × ℝ` equipped with
`stdGaussianProd`. -/
noncomputable def cosineGaussianField {N : ℕ} [NeZero N] :
    EuclideanSpace ℝ (Fin N) → (ℝ × ℝ) → ℝ :=
  fun t ω ↦ ω.1 * Real.cos (t 0) + ω.2 * Real.sin (t 0)

/-- Definitional unfolding of `cosineGaussianField`. -/
theorem cosineGaussianField_def {N : ℕ} [NeZero N] (t : EuclideanSpace ℝ (Fin N)) (ω : ℝ × ℝ) :
    cosineGaussianField t ω = ω.1 * Real.cos (t 0) + ω.2 * Real.sin (t 0) :=
  rfl

@[simp, grind =]
theorem cosineGaussianField_apply {N : ℕ} [NeZero N] (t : EuclideanSpace ℝ (Fin N)) (ω : ℝ × ℝ) :
    cosineGaussianField t ω = ω.1 * Real.cos (t 0) + ω.2 * Real.sin (t 0) :=
  rfl

/-- The canonical product standard normal measure on `ℝ × ℝ`. -/
noncomputable def stdGaussianProd : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Definitional unfolding of `stdGaussianProd`. -/
@[simp, grind =]
theorem stdGaussianProd_def :
    stdGaussianProd = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
  rfl

/-- `stdGaussianProd` is a probability measure. -/
instance instIsProbabilityMeasure_stdGaussianProd : IsProbabilityMeasure stdGaussianProd :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

/-- Under `stdGaussianProd`, the coordinates `Prod.fst` and `Prod.snd` are centered, have unit
second moments, and are orthogonal. -/
private lemma stdGaussianProd_moments :
    (∫ ω : ℝ × ℝ, ω.1 ∂stdGaussianProd = 0) ∧
    (∫ ω : ℝ × ℝ, ω.2 ∂stdGaussianProd = 0) ∧
    (∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂stdGaussianProd = 1) ∧
    (∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂stdGaussianProd = 1) ∧
    (∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂stdGaussianProd = 0) := by
  have h1 : ∫ ω : ℝ × ℝ, ω.1 ∂stdGaussianProd = 0 := by
    have heq := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (id : ℝ → ℝ)
    simpa [stdGaussianProd, integral_id_gaussianReal] using heq
  have h2 : ∫ ω : ℝ × ℝ, ω.2 ∂stdGaussianProd = 0 := by
    have heq := integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (id : ℝ → ℝ)
    simpa [stdGaussianProd, integral_id_gaussianReal] using heq
  have h1sq : ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂stdGaussianProd = 1 := by
    have heq := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x ^ 2)
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [integral_id_gaussianReal, sub_zero, id_eq] at hv
    change (∫ ω : ℝ × ℝ, (fun x : ℝ ↦ x ^ 2) ω.1
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 1
    rw [heq]
    simp only [measure_univ, measureReal_def, ENNReal.toReal_one, one_smul]
    exact hv
  have h2sq : ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂stdGaussianProd = 1 := by
    have heq := integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x ^ 2)
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [integral_id_gaussianReal, sub_zero, id_eq] at hv
    change (∫ ω : ℝ × ℝ, (fun x : ℝ ↦ x ^ 2) ω.2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 1
    rw [heq]
    simp only [measure_univ, measureReal_def, ENNReal.toReal_one, one_smul]
    exact hv
  have h12 : ∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂stdGaussianProd = 0 := by
    have heq := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (id : ℝ → ℝ) (id : ℝ → ℝ)
    simpa [stdGaussianProd, integral_id_gaussianReal] using heq
  exact ⟨h1, h2, h1sq, h2sq, h12⟩

/-- `cosineGaussianField` is a smooth centered Gaussian field under `stdGaussianProd`. -/
theorem isSmoothGaussianField_cosineGaussianField {N : ℕ} [NeZero N] :
    IsSmoothGaussianField (cosineGaussianField (N := N)) stdGaussianProd where
  isGaussianProcess := by
    have hg1 : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) stdGaussianProd :=
      ⟨measurable_fst.aemeasurable, by
        rw [stdGaussianProd, Measure.map_fst_prod, measure_univ, one_smul]
        infer_instance⟩
    have hg2 : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) stdGaussianProd :=
      ⟨measurable_snd.aemeasurable, by
        rw [stdGaussianProd, Measure.map_snd_prod, measure_univ, one_smul]
        infer_instance⟩
    have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) stdGaussianProd :=
      indepFun_prod measurable_id measurable_id
    have hpair : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) stdGaussianProd :=
      hind.hasGaussianLaw hg1 hg2
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ × ℝ →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun t ↦
        Real.cos ((t : EuclideanSpace ℝ (Fin N)) 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Real.sin ((t : EuclideanSpace ℝ (Fin N)) 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have heq : (fun ω ↦ I.restrict (cosineGaussianField (N := N) · ω)) = L ∘ id := by
      ext ω t
      simp [cosineGaussianField, L, smul_eq_mul, mul_comm]
    rw [heq]
    exact hpair.map L
  integral_eq_zero t := by
    have ⟨h1, h2, _, _, _⟩ := stdGaussianProd_moments
    have hi_id : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by norm_num)
    have hi1 : Integrable (fun ω : ℝ × ℝ ↦ ω.1) stdGaussianProd :=
      hi_id.comp_fst (ν := gaussianReal 0 1)
    have hi2 : Integrable (fun ω : ℝ × ℝ ↦ ω.2) stdGaussianProd :=
      hi_id.comp_snd (μ := gaussianReal 0 1)
    simp only [cosineGaussianField]
    have h_add := integral_add (hi1.mul_const (Real.cos (t 0))) (hi2.mul_const (Real.sin (t 0)))
    change (∫ ω : ℝ × ℝ, (ω.1 * Real.cos (t 0) + ω.2 * Real.sin (t 0)) ∂stdGaussianProd) =
        (∫ ω : ℝ × ℝ, ω.1 * Real.cos (t 0) ∂stdGaussianProd) +
          (∫ ω : ℝ × ℝ, ω.2 * Real.sin (t 0) ∂stdGaussianProd) at h_add
    rw [h_add, integral_mul_const, integral_mul_const, h1, h2, zero_mul, zero_mul, add_zero]
  contDiff ω := by
    let p0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (0 : Fin N)
    have hcos : ContDiff ℝ 3 (fun t : EuclideanSpace ℝ (Fin N) ↦ Real.cos (p0 t)) :=
      Real.contDiff_cos.comp p0.contDiff
    have hsin : ContDiff ℝ 3 (fun t : EuclideanSpace ℝ (Fin N) ↦ Real.sin (p0 t)) :=
      Real.contDiff_sin.comp p0.contDiff
    exact (contDiff_const.mul hcos).add (contDiff_const.mul hsin)
  exists_memLp_two_bound R hR := by
    let p0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (0 : Fin N)
    have hp0_norm : ‖p0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
      simpa [p0] using PiLp.norm_apply_le (p := 2) t 0
    have h_lp1 : MemLp (fun ω : ℝ × ℝ ↦ |ω.1|) 2 stdGaussianProd :=
      (⟨measurable_fst.aemeasurable, by
        rw [stdGaussianProd, Measure.map_fst_prod, measure_univ, one_smul]
        infer_instance⟩ : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) stdGaussianProd).memLp_two.norm
    have h_lp2 : MemLp (fun ω : ℝ × ℝ ↦ |ω.2|) 2 stdGaussianProd :=
      (⟨measurable_snd.aemeasurable, by
        rw [stdGaussianProd, Measure.map_snd_prod, measure_univ, one_smul]
        infer_instance⟩ : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) stdGaussianProd).memLp_two.norm
    refine ⟨fun ω ↦ |ω.1| + |ω.2|, h_lp1.add h_lp2, fun k hk t _ ω ↦ ?_⟩
    let c1 : ContinuousLinearMap (RingHom.id ℝ) ℝ ℝ := ω.1 • ContinuousLinearMap.id ℝ ℝ
    let c2 : ContinuousLinearMap (RingHom.id ℝ) ℝ ℝ := ω.2 • ContinuousLinearMap.id ℝ ℝ
    have hfn : (cosineGaussianField (N := N) · ω) =
        (fun s ↦ c1 (Real.cos (p0 s))) + (fun s ↦ c2 (Real.sin (p0 s))) := by
      ext s; simp [cosineGaussianField, c1, c2, smul_eq_mul, p0]
    rw [hfn, iteratedFDeriv_add (by fun_prop) (by fun_prop)]
    simp only [Pi.add_apply]
    have h1 : iteratedFDeriv ℝ k (fun s ↦ c1 (Real.cos (p0 s))) t =
        c1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.cos ∘ p0) t) :=
      c1.iteratedFDeriv_comp_left ((Real.contDiff_cos.comp p0.contDiff).contDiffAt)
        (by exact_mod_cast le_top)
    have h2 : iteratedFDeriv ℝ k (fun s ↦ c2 (Real.sin (p0 s))) t =
        c2.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.sin ∘ p0) t) :=
      c2.iteratedFDeriv_comp_left ((Real.contDiff_sin.comp p0.contDiff).contDiffAt)
        (by exact_mod_cast le_top)
    rw [h1, h2]
    have hcos_bd : ‖iteratedFDeriv ℝ k (Real.cos ∘ p0) t‖ ≤ 1 := by
      rw [p0.iteratedFDeriv_comp_right Real.contDiff_cos t (by exact_mod_cast le_top)]
      calc
        ‖(iteratedFDeriv ℝ k Real.cos (p0 t)).compContinuousLinearMap (fun _ ↦ p0)‖
            ≤ ‖iteratedFDeriv ℝ k Real.cos (p0 t)‖ * ∏ _ : Fin k, ‖p0‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedDeriv k Real.cos (p0 t)‖ * 1 := by
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              gcongr
              simpa using pow_le_one₀ (norm_nonneg p0) hp0_norm (n := k)
        _ ≤ 1 * 1 := by
              gcongr
              simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one k (p0 t)
        _ = 1 := one_mul 1
    have hsin_bd : ‖iteratedFDeriv ℝ k (Real.sin ∘ p0) t‖ ≤ 1 := by
      rw [p0.iteratedFDeriv_comp_right Real.contDiff_sin t (by exact_mod_cast le_top)]
      calc
        ‖(iteratedFDeriv ℝ k Real.sin (p0 t)).compContinuousLinearMap (fun _ ↦ p0)‖
            ≤ ‖iteratedFDeriv ℝ k Real.sin (p0 t)‖ * ∏ _ : Fin k, ‖p0‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedDeriv k Real.sin (p0 t)‖ * 1 := by
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              gcongr
              simpa using pow_le_one₀ (norm_nonneg p0) hp0_norm (n := k)
        _ ≤ 1 * 1 := by
              gcongr
              simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one k (p0 t)
        _ = 1 := one_mul 1
    have hc1_norm : ‖c1‖ ≤ |ω.1| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg ω.1) fun x ↦ ?_
      simp [c1, smul_eq_mul, Real.norm_eq_abs]
    have hc2_norm : ‖c2‖ ≤ |ω.2| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg ω.2) fun x ↦ ?_
      simp [c2, smul_eq_mul, Real.norm_eq_abs]
    calc
      ‖c1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.cos ∘ p0) t) +
          c2.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.sin ∘ p0) t)‖
          ≤ ‖c1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.cos ∘ p0) t)‖ +
              ‖c2.compContinuousMultilinearMap (iteratedFDeriv ℝ k (Real.sin ∘ p0) t)‖ :=
            norm_add_le _ _
      _ ≤ ‖c1‖ * ‖iteratedFDeriv ℝ k (Real.cos ∘ p0) t‖ +
            ‖c2‖ * ‖iteratedFDeriv ℝ k (Real.sin ∘ p0) t‖ :=
          add_le_add (c1.norm_compContinuousMultilinearMap_le _)
            (c2.norm_compContinuousMultilinearMap_le _)
      _ ≤ |ω.1| * 1 + |ω.2| * 1 := by gcongr
      _ = |ω.1| + |ω.2| := by ring

/-- `cosineGaussianField` is stationary with covariance `Real.cos ((t - s) 0)` and constant unit
variance. -/
theorem integral_cosineGaussianField_mul {N : ℕ} [NeZero N]
    (t s : EuclideanSpace ℝ (Fin N)) :
    ∫ ω : ℝ × ℝ, cosineGaussianField (N := N) t ω * cosineGaussianField (N := N) s ω
        ∂stdGaussianProd =
      Real.cos ((t - s) 0) := by
  have ⟨_, _, h1sq, h2sq, h12⟩ := stdGaussianProd_moments
  have hi_id2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hi1 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 ^ 2) stdGaussianProd :=
    hi_id2.comp_fst (ν := gaussianReal 0 1)
  have hi2 : Integrable (fun ω : ℝ × ℝ ↦ ω.2 ^ 2) stdGaussianProd :=
    hi_id2.comp_snd (μ := gaussianReal 0 1)
  have hp1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 stdGaussianProd :=
    (⟨measurable_fst.aemeasurable, by
      rw [stdGaussianProd, Measure.map_fst_prod, measure_univ, one_smul]
      infer_instance⟩ : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) stdGaussianProd).memLp_two
  have hp2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 stdGaussianProd :=
    (⟨measurable_snd.aemeasurable, by
      rw [stdGaussianProd, Measure.map_snd_prod, measure_univ, one_smul]
      infer_instance⟩ : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) stdGaussianProd).memLp_two
  have hi12 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) stdGaussianProd := hp1.integrable_mul hp2
  have hexpand : (fun ω : ℝ × ℝ ↦
      cosineGaussianField (N := N) t ω * cosineGaussianField (N := N) s ω) =
      fun ω ↦ (Real.cos (t 0) * Real.cos (s 0)) * ω.1 ^ 2 +
        (Real.sin (t 0) * Real.sin (s 0)) * ω.2 ^ 2 +
        (Real.cos (t 0) * Real.sin (s 0) + Real.sin (t 0) * Real.cos (s 0)) * (ω.1 * ω.2) := by
    ext ω; simp [cosineGaussianField]; ring
  rw [hexpand]
  have ha := integral_add ((hi1.const_mul (Real.cos (t 0) * Real.cos (s 0))).add
      (hi2.const_mul (Real.sin (t 0) * Real.sin (s 0))))
    (hi12.const_mul (Real.cos (t 0) * Real.sin (s 0) + Real.sin (t 0) * Real.cos (s 0)))
  have hb := integral_add (hi1.const_mul (Real.cos (t 0) * Real.cos (s 0)))
    (hi2.const_mul (Real.sin (t 0) * Real.sin (s 0)))
  change (∫ ω : ℝ × ℝ, ((Real.cos (t 0) * Real.cos (s 0) * ω.1 ^ 2 +
      Real.sin (t 0) * Real.sin (s 0) * ω.2 ^ 2) +
      (Real.cos (t 0) * Real.sin (s 0) + Real.sin (t 0) * Real.cos (s 0)) * (ω.1 * ω.2))
        ∂stdGaussianProd) =
      (∫ ω : ℝ × ℝ, (Real.cos (t 0) * Real.cos (s 0) * ω.1 ^ 2 +
        Real.sin (t 0) * Real.sin (s 0) * ω.2 ^ 2) ∂stdGaussianProd) +
      (∫ ω : ℝ × ℝ, (Real.cos (t 0) * Real.sin (s 0) + Real.sin (t 0) * Real.cos (s 0)) *
        (ω.1 * ω.2) ∂stdGaussianProd) at ha
  change (∫ ω : ℝ × ℝ, (Real.cos (t 0) * Real.cos (s 0) * ω.1 ^ 2 +
      Real.sin (t 0) * Real.sin (s 0) * ω.2 ^ 2) ∂stdGaussianProd) =
      (∫ ω : ℝ × ℝ, Real.cos (t 0) * Real.cos (s 0) * ω.1 ^ 2 ∂stdGaussianProd) +
      (∫ ω : ℝ × ℝ, Real.sin (t 0) * Real.sin (s 0) * ω.2 ^ 2 ∂stdGaussianProd) at hb
  rw [ha, hb, integral_const_mul, integral_const_mul, integral_const_mul, h1sq, h2sq, h12,
    mul_one, mul_one, mul_zero, add_zero]
  simpa only [PiLp.sub_apply] using (Real.cos_sub (t 0) (s 0)).symm

/-- `cosineGaussianField` has constant unit variance `∫ ω, cosineGaussianField t ω ^ 2 ∂P = 1`. -/
theorem integral_cosineGaussianField_sq {N : ℕ} [NeZero N]
    (t : EuclideanSpace ℝ (Fin N)) :
    ∫ ω : ℝ × ℝ, cosineGaussianField (N := N) t ω ^ 2 ∂stdGaussianProd = 1 := by
  have h := integral_cosineGaussianField_mul t t
  simpa only [sq, sub_self, PiLp.zero_apply, Real.cos_zero] using h

/-- `cosineGaussianField` witnesses the field–gradient orthogonality and independence theorems. -/
theorem indepFun_cosineGaussianField_fieldGrad {N : ℕ} [NeZero N]
    (t : EuclideanSpace ℝ (Fin N)) :
    IndepFun (cosineGaussianField (N := N) t)
      (fieldGrad (cosineGaussianField (N := N)) t) stdGaussianProd :=
  isSmoothGaussianField_cosineGaussianField.indepFun_eval_fieldGrad_of_unit_variance
    integral_cosineGaussianField_sq t

/-- Nonstationary smooth centered Gaussian field witness `Y(t, ω) = g * (1 + t 0)` on `ℝ`:
it satisfies `IsSmoothGaussianField`, yet `E[Y(0) * ∂₀Y(0)] = 1 ≠ 0`, demonstrating that
constant variance / stationarity is genuinely required for field–gradient orthogonality. -/
noncomputable def rampGaussianField {N : ℕ} [NeZero N] :
    EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
  fun t g ↦ g * (1 + t 0)

/-- Definitional unfolding of `rampGaussianField`. -/
theorem rampGaussianField_def {N : ℕ} [NeZero N] (t : EuclideanSpace ℝ (Fin N)) (g : ℝ) :
    rampGaussianField t g = g * (1 + t 0) :=
  rfl

@[simp, grind =]
theorem rampGaussianField_apply {N : ℕ} [NeZero N] (t : EuclideanSpace ℝ (Fin N)) (g : ℝ) :
    rampGaussianField t g = g * (1 + t 0) :=
  rfl

/-- `rampGaussianField` is a smooth centered Gaussian field under `gaussianReal 0 1`, yet its
field–gradient covariance at `t = 0` equals `1 ≠ 0`. -/
theorem isSmoothGaussianField_rampGaussianField {N : ℕ} [NeZero N] :
    IsSmoothGaussianField (rampGaussianField (N := N)) (gaussianReal 0 1) ∧
      ∫ g : ℝ, rampGaussianField (N := N) 0 g *
          fieldGrad (rampGaussianField (N := N)) 0 g 0 ∂gaussianReal 0 1 = 1 := by
  have h1 : IsSmoothGaussianField (rampGaussianField (N := N)) (gaussianReal 0 1) := by
    refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun g ↦ ?_, fun R hR ↦ ?_⟩
    · have hid : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
        ⟨measurable_id.aemeasurable, by rw [Measure.map_id]; infer_instance⟩
      let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t ↦
        (1 + (t : EuclideanSpace ℝ (Fin N)) 0) • ContinuousLinearMap.id ℝ ℝ
      have heq : (fun g ↦ I.restrict (rampGaussianField (N := N) · g)) = L ∘ id := by
        ext g t; simp [rampGaussianField, L, smul_eq_mul, mul_comm]
      rw [heq]
      exact hid.map L
    · simp only [rampGaussianField, integral_mul_const, integral_id_gaussianReal, zero_mul]
    · let p0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (0 : Fin N)
      exact contDiff_const.mul (contDiff_const.add p0.contDiff)
    · let p0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (0 : Fin N)
      have hp0_norm : ‖p0‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
        simpa [p0] using PiLp.norm_apply_le (p := 2) t 0
      have h_lp : MemLp (fun g : ℝ ↦ (1 + R) * |g|) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).norm.const_mul (1 + R)
      refine ⟨fun g ↦ (1 + R) * |g|, h_lp, fun k hk t ht g ↦ ?_⟩
      have hfn : (rampGaussianField (N := N) · g) = fun s ↦ g * (1 + p0 s) := rfl
      rw [hfn]
      rcases k with _ | _ | k
      · have ht0 : |t 0| ≤ R := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) t 0).trans ht
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
        have h1t : |(1 : ℝ) + t 0| ≤ 1 + R :=
          (abs_add_le (1 : ℝ) (t 0)).trans (by linarith [abs_one (α := ℝ), ht0])
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h1t (abs_nonneg g)
      · have hfd : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin N) ↦ g * (1 + p0 s))
            (g • p0) t := by
          simpa using ((p0.hasFDerivAt.const_add 1).const_mul g)
        rw [norm_iteratedFDeriv_one, hfd.fderiv, norm_smul, Real.norm_eq_abs]
        calc
          |g| * ‖p0‖ ≤ |g| * 1 := by gcongr
          _ ≤ (1 + R) * |g| := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + R) (abs_nonneg g)
      · have hzero :
            iteratedFDeriv ℝ (k + 2) (fun s : EuclideanSpace ℝ (Fin N) ↦ g * (1 + p0 s)) t = 0 := by
          have haff : (fun s : EuclideanSpace ℝ (Fin N) ↦ g * (1 + p0 s)) =
              fun s ↦ g + (g • p0) s := by
            ext s; simp [smul_eq_mul]; ring
          rw [haff]
          have hfderiv1 : fderiv ℝ (fun s : EuclideanSpace ℝ (Fin N) ↦ g + (g • p0) s) =
              fun _ ↦ g • p0 := by
            ext s v
            have hfd := ((g • p0).hasFDerivAt (x := s)).const_add g
            exact congrArg (fun L ↦ L v) hfd.fderiv
          rw [iteratedFDeriv_succ_eq_comp_right, hfderiv1]
          simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        rw [hzero, norm_zero]
        have h1R : (0 : ℝ) ≤ 1 + R := by linarith
        exact mul_nonneg h1R (abs_nonneg g)
  refine ⟨h1, ?_⟩
  have hgrad0 : ∀ g : ℝ, fieldGrad (rampGaussianField (N := N)) 0 g 0 = g := fun g ↦ by
    let p0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (0 : Fin N)
    have hfd : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin N) ↦ g * (1 + p0 s)) (g • p0) 0 := by
      simpa using (p0.hasFDerivAt.const_add 1).const_mul g
    change fderiv ℝ (fun s ↦ g * (1 + p0 s)) 0 (EuclideanSpace.single 0 1) = g
    rw [hfd.fderiv]
    simp [p0, smul_eq_mul]
  have hval0 : ∀ g : ℝ, rampGaussianField (N := N) 0 g = g := fun g ↦ by
    simp [rampGaussianField]
  simp_rw [hval0, hgrad0]
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa [sq, integral_id_gaussianReal] using hv

/-- Uncentered smooth unit-variance negative witness: `Y(t, g) = 1 + g * cos(t 0)` is `C³`, has
Gaussian marginals and constant second moment `E[Y(t)²] = 2`, yet `E[Y(t)] = 1 ≠ 0`, so it
fails `IsSmoothGaussianField`. -/
theorem not_isSmoothGaussianField_uncentered {N : ℕ} [NeZero N] :
    ¬ IsSmoothGaussianField (fun (t : EuclideanSpace ℝ (Fin N)) (g : ℝ) ↦ 1 + g * Real.cos (t 0))
        (gaussianReal 0 1) := by
  intro h
  have h0 := h.integral_eq_zero 0
  have hint_g : Integrable (fun g : ℝ ↦ g) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  simp only [PiLp.zero_apply, Real.cos_zero, mul_one] at h0
  rw [integral_add (integrable_const (1 : ℝ)) hint_g] at h0
  simp [integral_id_gaussianReal] at h0

end Witnesses

end ProbabilityTheory
