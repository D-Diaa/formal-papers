module

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Fokker–Planck PDE, Classical Time Derivative, and Full Dynkin Identity

This module lifts the characteristic-function Dynkin identities via Fourier uniqueness and formal
adjoint duality to the pointwise Fokker–Planck integral equation
`ρ_t(y) - ρ_ε(y) = ∫_ε^t (L_s^* ρ_s)(y) ds`, deduces the classical time derivative
`∂_t ρ_t(y) = (L_t^* ρ_t)(y)` for `t > 0`, and extends the integrated Kolmogorov / Dynkin forward
identity from trigonometric plane waves to every `IsAdmissibleObservable F` on `[0, t]`.

## Main declarations

- `ProbabilityTheory.isAdmissibleObservable_cos_dotProduct`,
  `ProbabilityTheory.isAdmissibleObservable_sin_dotProduct`: admissibility of plane waves.
- `BoundaryLangevinDiffusion.continuousOn_integral_unscaledGeneratorAt_evolvedMeasure`,
  `BoundaryLangevinDiffusion.integrableOn_integral_unscaledGeneratorAt_evolvedMeasure`:
  time continuity and integrability of generator expectations along `B.evolvedMeasure f₀`.
- `ProbabilityTheory.BoundaryLangevinDiffusion.evolvedRho_sub_eq_integral_adjointAt`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.hasDerivAt_evolvedRho`: pointwise Fokker–Planck
  integral equation and classical time derivative `∂_t ρ_t = L_t^* ρ_t` for `t > 0`.
- `ProbabilityTheory.BoundaryLangevinDiffusion.integral_evolvedMeasure_sub_eq`: full `[0, t]`
  Dynkin forward identity for every `IsAdmissibleObservable F`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace ProbabilityTheory

section PointwiseFokkerPlanckAndDynkin

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- Cosine plane waves `y ↦ Real.cos (ξ · y)` are admissible observables. -/
theorem isAdmissibleObservable_cos_dotProduct (ξ : ι → ℝ) :
    IsAdmissibleObservable (fun y : ι → ℝ ↦ Real.cos (dotProduct ξ y)) := by
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, ξ i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  have hL_eq : ∀ y : ι → ℝ, L y = dotProduct ξ y := fun y ↦ by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  have hfun : (fun y : ι → ℝ ↦ Real.cos (dotProduct ξ y)) = fun y ↦ Real.cos (L y) :=
    funext fun y ↦ by rw [hL_eq]
  rw [hfun, isAdmissibleObservable_iff]
  have hfd1 : fderiv ℝ (fun y ↦ Real.cos (L y)) = fun y ↦ (-Real.sin (L y)) • L :=
    funext fun y ↦ ((Real.hasDerivAt_cos (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv.trans
      (by ext v; simp [mul_comm])
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ Real.cos (L y))) =
      fun y ↦ (-Real.cos (L y)) • L.smulRight L := funext fun y ↦ by
    rw [hfd1]
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.cos (L y))).comp L =
        (-Real.cos (L y)) • L := by
      ext v; simp [mul_comm]
    have hd : HasFDerivAt (fun z ↦ -Real.sin (L z)) ((-Real.cos (L y)) • L) y := by
      rw [← hclm]
      exact (Real.hasDerivAt_sin (L y)).neg.hasFDerivAt.comp y L.hasFDerivAt
    have hsm := hd.smul_const L
    exact hsm.fderiv.trans (by ext u v; simp [mul_assoc])
  refine ⟨Real.contDiff_cos.comp L.contDiff, ?_, ?_, ?_⟩
  · exact (hasPolynomialGrowth_iff _).mpr ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [Real.abs_cos_le_one (L y)]⟩
  · rw [hfd1]
    exact (hasPolynomialGrowth_iff _).mpr ⟨‖L‖, 0, norm_nonneg L, fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_zero, norm_smul,
        Real.norm_eq_abs, abs_neg]
      have h1 : |Real.sin (L y)| * ‖L‖ ≤ 1 * ‖L‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (L y)) (norm_nonneg L)
      linarith [norm_nonneg L]⟩
  · rw [hfd2]
    exact (hasPolynomialGrowth_iff _).mpr ⟨‖L.smulRight L‖, 0, norm_nonneg _, fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_zero, norm_smul,
        Real.norm_eq_abs, abs_neg]
      have h1 : |Real.cos (L y)| * ‖L.smulRight L‖ ≤ 1 * ‖L.smulRight L‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (L y)) (norm_nonneg _)
      linarith [norm_nonneg (L.smulRight L)]⟩

omit [DecidableEq ι] in
/-- Sine plane waves `y ↦ Real.sin (ξ · y)` are admissible observables. -/
theorem isAdmissibleObservable_sin_dotProduct (ξ : ι → ℝ) :
    IsAdmissibleObservable (fun y : ι → ℝ ↦ Real.sin (dotProduct ξ y)) := by
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, ξ i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  have hL_eq : ∀ y : ι → ℝ, L y = dotProduct ξ y := fun y ↦ by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  have hfun : (fun y : ι → ℝ ↦ Real.sin (dotProduct ξ y)) = fun y ↦ Real.sin (L y) :=
    funext fun y ↦ by rw [hL_eq]
  rw [hfun, isAdmissibleObservable_iff]
  have hfd1 : fderiv ℝ (fun y ↦ Real.sin (L y)) = fun y ↦ (Real.cos (L y)) • L :=
    funext fun y ↦ ((Real.hasDerivAt_sin (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv.trans
      (by ext v; simp [mul_comm])
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ Real.sin (L y))) =
      fun y ↦ (-Real.sin (L y)) • L.smulRight L := funext fun y ↦ by
    rw [hfd1]
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (L y))).comp L =
        (-Real.sin (L y)) • L := by
      ext v; simp [mul_comm]
    have hd : HasFDerivAt (fun z ↦ Real.cos (L z)) ((-Real.sin (L y)) • L) y := by
      rw [← hclm]
      exact (Real.hasDerivAt_cos (L y)).hasFDerivAt.comp y L.hasFDerivAt
    have hsm := hd.smul_const L
    exact hsm.fderiv.trans (by ext u v; simp [mul_assoc])
  refine ⟨Real.contDiff_sin.comp L.contDiff, ?_, ?_, ?_⟩
  · exact (hasPolynomialGrowth_iff _).mpr ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [Real.abs_sin_le_one (L y)]⟩
  · rw [hfd1]
    exact (hasPolynomialGrowth_iff _).mpr ⟨‖L‖, 0, norm_nonneg L, fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_zero, norm_smul, Real.norm_eq_abs]
      have h1 : |Real.cos (L y)| * ‖L‖ ≤ 1 * ‖L‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (L y)) (norm_nonneg L)
      linarith [norm_nonneg L]⟩
  · rw [hfd2]
    exact (hasPolynomialGrowth_iff _).mpr ⟨‖L.smulRight L‖, 0, norm_nonneg _, fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_zero, norm_smul,
        Real.norm_eq_abs, abs_neg]
      have h1 : |Real.sin (L y)| * ‖L.smulRight L‖ ≤ 1 * ‖L.smulRight L‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (L y)) (norm_nonneg _)
      linarith [norm_nonneg (L.smulRight L)]⟩

/-- Continuity on `[0, ∞)` of `s ↦ ∫ y, B.unscaledGeneratorAt s F y ∂(B.evolvedMeasure f₀ s)`
for every admissible observable `F`. -/
theorem BoundaryLangevinDiffusion.continuousOn_integral_unscaledGeneratorAt_evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ContinuousOn
      (fun s ↦ ∫ y, B.unscaledGeneratorAt s F y ∂(B.evolvedMeasure f₀ s)) (Set.Ici 0) := by
  let G₁ : (ι → ℝ) → ℝ := B.unscaledGeneratorAt 0 F
  let G₂ : (ι → ℝ) → ℝ := coordPartial B.iPlus F
  have hG₁_c : Continuous G₁ := (B.contDiff_unscaledGeneratorAt 0 hF.contDiff).continuous
  have hG₁_p : HasPolynomialGrowth G₁ := B.hasPolynomialGrowth_unscaledGeneratorAt 0 hF
  obtain ⟨hc2, hp2, _, _⟩ := hF.coordPartial_contDiff_and_poly B.iPlus
  have hcont : ContinuousOn (fun s ↦ (∫ y, G₁ y ∂(B.evolvedMeasure f₀ s)) +
      (B.τExt s - B.τExt 0) * (∫ y, G₂ y ∂(B.evolvedMeasure f₀ s))) (Set.Ici 0) :=
    (B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ hG₁_c hG₁_p).add
      (((B.contDiff_τExt.continuous.sub continuous_const).continuousOn).mul
        (B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ hc2.continuous hp2))
  refine hcont.congr fun s hs ↦ ?_
  have hdecomp : B.unscaledGeneratorAt s F = fun y ↦ G₁ y + (B.τExt s - B.τExt 0) * G₂ y :=
    funext fun y ↦ by
      have hdF := hF.contDiff.differentiable (by simp) y
      have hdiff_v : vecFieldAct (B.driftAt s) F y - vecFieldAct (B.driftAt 0) F y =
          (B.τExt s - B.τExt 0) * coordPartial B.iPlus F y := by
        rw [vecFieldAct_apply, vecFieldAct_apply, hdF.lineDeriv_eq_fderiv, hdF.lineDeriv_eq_fderiv,
          ← map_sub]
        have hsub : B.driftAt s y - B.driftAt 0 y =
            (B.τExt s - B.τExt 0) • Pi.single B.iPlus (1 : ℝ) := by
          simp only [BoundaryLangevinDiffusion.driftAt_apply, add_sub_add_left_eq_sub, sub_smul]
        rw [hsub, map_smul, smul_eq_mul, coordPartial_apply, hdF.lineDeriv_eq_fderiv]
      dsimp only [G₁, G₂]
      simp only [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply]
      linarith
  have hi1 := (B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀ hG₁_c hG₁_p hs).1
  have hi2 :=
    (B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀ hc2.continuous hp2 hs).1
  rw [hdecomp]
  dsimp only
  rw [integral_add hi1 (hi2.const_mul _), integral_const_mul]

/-- Time integrability on `[0, t]` of `s ↦ ∫ y, B.unscaledGeneratorAt s F y ∂(B.evolvedMeasure
f₀ s)` for every admissible observable `F` and `t ≥ 0`. -/
theorem BoundaryLangevinDiffusion.integrableOn_integral_unscaledGeneratorAt_evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {t : ℝ} (_ht : 0 ≤ t) :
    IntegrableOn
      (fun s ↦ ∫ y, B.unscaledGeneratorAt s F y ∂(B.evolvedMeasure f₀ s)) (Set.Icc 0 t) volume :=
  ((B.continuousOn_integral_unscaledGeneratorAt_evolvedMeasure hA₀ hX hf₀ hF).mono
    Set.Icc_subset_Ici_self).integrableOn_Icc

/-- Joint `L¹` integrability of `(s, y) ↦ F y * B.adjointAt s (B.evolvedRho f₀ s) y` on
`(volume.restrict (Set.Icc ε t)).prod volume` for polynomial-growth continuous `F`. -/
private lemma integrable_mul_adjointAt_prod
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F : (ι → ℝ) → ℝ} (hF_c : Continuous F) (hF_p : HasPolynomialGrowth F)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    Integrable
      (fun q : ℝ × (ι → ℝ) ↦ F q.2 * B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2)
      ((volume.restrict (Set.Icc ε t)).prod volume) := by
  obtain ⟨CF, hCF_nn, mF, hCF⟩ := hF_p.exists_le_mul_one_add_dotProduct_pow
  obtain ⟨M, _, hM⟩ := B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le
    hA₀ hX hf₀ hε hεt (Fintype.card ι + mF)
  have hcont_adj : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2)
      (Set.Icc ε t ×ˢ Set.univ) :=
    (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).mono
      fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, trivial⟩
  have hasm : AEStronglyMeasurable
      (fun q : ℝ × (ι → ℝ) ↦ F q.2 * B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2)
      ((volume.restrict (Set.Icc ε t)).prod volume) := by
    have hres : (volume.restrict (Set.Icc ε t)).prod (volume : Measure (ι → ℝ)) =
        (volume : Measure (ℝ × (ι → ℝ))).restrict (Set.Icc ε t ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod]
      conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure (ι → ℝ)))]
      rw [Measure.prod_restrict]
    rw [hres]
    exact ((hF_c.comp continuous_snd).continuousOn.mul hcont_adj).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hdom : Integrable (fun q : ℝ × (ι → ℝ) ↦
      (CF * M) * (1 + dotProduct q.2 q.2)⁻¹ ^ Fintype.card ι)
      ((volume.restrict (Set.Icc ε t)).prod volume) :=
    (integrableOn_const (by simp) : Integrable (fun _ : ℝ ↦ CF * M)
      (volume.restrict (Set.Icc ε t))).mul_prod (integrable_inv_one_add_dotProduct_pow (ι := ι))
  refine hdom.mono' hasm ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Set.Icc ε t)).prod (volume : Measure (ι → ℝ))),
      q.1 ∈ Set.Icc ε t :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with q hq
  have hpos : 0 < (1 + dotProduct q.2 q.2) ^ Fintype.card ι := by
    have := dotProduct_self_nonneg q.2; positivity
  have hF_le : |F q.2| ≤ CF * (1 + dotProduct q.2 q.2) ^ mF := by
    simpa only [Real.norm_eq_abs] using hCF q.2
  rw [Real.norm_eq_abs, abs_mul, inv_pow]
  calc |F q.2| * |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2|
      ≤ (CF * (1 + dotProduct q.2 q.2) ^ mF) *
          |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2| :=
        mul_le_mul_of_nonneg_right hF_le (abs_nonneg _)
    _ = (CF * ((1 + dotProduct q.2 q.2) ^ (Fintype.card ι + mF) *
          |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2|)) *
        ((1 + dotProduct q.2 q.2) ^ Fintype.card ι)⁻¹ := by
          rw [pow_add]; field_simp [hpos.ne']
    _ ≤ (CF * M) * ((1 + dotProduct q.2 q.2) ^ Fintype.card ι)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM q.1 hq q.2) hCF_nn)
            (inv_nonneg.mpr hpos.le)

/-- Continuity and `L¹(volume)` integrability of the time-integrated adjoint density
`z ↦ ∫ s in Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z`. -/
private lemma continuous_and_integrable_integral_adjointAt
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    Continuous (fun z ↦ ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) ∧
      Integrable (fun z ↦ ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) volume := by
  obtain ⟨M₀, _, hM₀⟩ :=
    B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le hA₀ hX hf₀ hε hεt 0
  obtain ⟨Md, _, hMd⟩ :=
    B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le hA₀ hX hf₀ hε hεt (Fintype.card ι)
  let adj : ℝ × (ι → ℝ) → ℝ := fun q ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2
  have hcont_adj : ContinuousOn adj (Set.Icc ε t ×ˢ Set.univ) :=
    (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).mono
      fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, trivial⟩
  have hcont_s (z : ι → ℝ) : ContinuousOn (fun s ↦ adj (s, z)) (Set.Icc ε t) :=
    hcont_adj.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, trivial⟩
  have hcont : Continuous (fun z ↦ ∫ s in Set.Icc ε t, adj (s, z)) := by
    refine continuous_of_dominated (bound := fun _ : ℝ ↦ M₀)
      (fun z ↦ (hcont_s z).aestronglyMeasurable measurableSet_Icc) (fun z ↦ ?_)
      (integrableOn_const (by simp)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      simpa only [adj, pow_zero, one_mul] using hM₀ s hs z
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hcont_adj.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hs, trivial⟩
  refine ⟨hcont, integrable_of_weighted_bound hcont.aestronglyMeasurable (M := Md * (t - ε))
    fun z ↦ ?_⟩
  have hpos : 0 < (1 + dotProduct z z) ^ Fintype.card ι := by
    have := dotProduct_self_nonneg z; positivity
  have hle : ‖∫ s in Set.Icc ε t, adj (s, z)‖ ≤
      ∫ _s in Set.Icc ε t, Md * ((1 + dotProduct z z) ^ Fintype.card ι)⁻¹ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hcont_s z).norm.integrableOn_Icc (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    calc |adj (s, z)|
        = ((1 + dotProduct z z) ^ Fintype.card ι * |adj (s, z)|) *
          ((1 + dotProduct z z) ^ Fintype.card ι)⁻¹ := by
            rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ Md * ((1 + dotProduct z z) ^ Fintype.card ι)⁻¹ :=
            mul_le_mul_of_nonneg_right (hMd s hs z) (inv_nonneg.mpr hpos.le)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hεt)] at hle
  have hm := mul_le_mul_of_nonneg_left hle hpos.le
  calc (1 + dotProduct z z) ^ Fintype.card ι * ‖∫ s in Set.Icc ε t, adj (s, z)‖
      ≤ (1 + dotProduct z z) ^ Fintype.card ι *
          ((t - ε) * (Md * ((1 + dotProduct z z) ^ Fintype.card ι)⁻¹)) := hm
    _ = Md * (t - ε) := by field_simp [hpos.ne']

/-- Pointwise Fokker–Planck integral equation on `[ε, t]` (`0 < ε ≤ t`):
`ρ_t(y) - ρ_ε(y) = ∫_{ε}^{t} (L_s^* ρ_s)(y) ds` for every `y : ι → ℝ`. -/
theorem BoundaryLangevinDiffusion.evolvedRho_sub_eq_integral_adjointAt
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (y : ι → ℝ) :
    B.evolvedRho f₀ t y - B.evolvedRho f₀ ε y =
      ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) y := by
  let Δ : (ι → ℝ) → ℝ := fun z ↦
    B.evolvedRho f₀ t z - B.evolvedRho f₀ ε z -
      ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z
  obtain ⟨hcont3, hi3⟩ := continuous_and_integrable_integral_adjointAt B hA₀ hX hf₀ hε hεt
  have hΔ_cont : Continuous Δ :=
    ((B.contDiff_evolvedRho hA₀ hX hf₀ (hε.le.trans hεt)).continuous.sub
      (B.contDiff_evolvedRho hA₀ hX hf₀ hε.le).continuous).sub hcont3
  have hΔ_int : Integrable Δ volume :=
    ((B.integrable_evolvedRho_and_integral_eq_one hA₀ hX hf₀ (hε.le.trans hεt)).1.sub
      (B.integrable_evolvedRho_and_integral_eq_one hA₀ hX hf₀ hε.le).1).sub hi3
  have hchar (F : (ι → ℝ) → ℝ) (hF : IsAdmissibleObservable F)
      (hDyn : ∀ r ≥ 0, (∫ z, F z ∂(B.evolvedMeasure f₀ r)) - (∫ z, F z ∂(B.evolvedMeasure f₀ 0)) =
        ∫ s in Set.Icc 0 r, (∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s))) :
      ∫ z, F z * Δ z = 0 := by
    have hF_c : Continuous F := hF.contDiff.continuous
    have hF_p : HasPolynomialGrowth F := hF.hasPolynomialGrowth
    have hprod_int := integrable_mul_adjointAt_prod B hA₀ hX hf₀ hF_c hF_p hε hεt
    have hfub : ∫ z, F z * (∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) =
        ∫ s in Set.Icc ε t, (∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s)) := by
      calc ∫ z, F z * (∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z)
          = ∫ z, ∫ s in Set.Icc ε t, F z * B.adjointAt s (B.evolvedRho f₀ s) z := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm)
        _ = ∫ s in Set.Icc ε t, ∫ z, F z * B.adjointAt s (B.evolvedRho f₀ s) z :=
            (integral_prod_symm _ hprod_int).symm.trans (integral_prod _ hprod_int)
        _ = ∫ s in Set.Icc ε t, ∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s) := by
            refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
            have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
            rw [← B.integral_generatorAt_mul_evolvedRho_eq hA₀ hX hf₀ hF hs_pos,
              ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀
                (B.generatorAt s F) hs_pos.le]
    have hsplit : ∫ s in Set.Icc 0 t, (∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s)) =
        (∫ s in Set.Icc 0 ε, (∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s))) +
        (∫ s in Set.Icc ε t, (∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s))) := by
      have hint_g : IntegrableOn
          (fun s ↦ ∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s)) (Set.Icc 0 t) volume := by
        have hrew : (fun s ↦ ∫ z, B.generatorAt s F z ∂(B.evolvedMeasure f₀ s)) =
            fun s ↦ B.scale * ∫ z, B.unscaledGeneratorAt s F z ∂(B.evolvedMeasure f₀ s) :=
          funext fun s ↦ by
            simp_rw [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul]
        rw [hrew]
        exact (B.integrableOn_integral_unscaledGeneratorAt_evolvedMeasure hA₀ hX hf₀ hF
          (hε.le.trans hεt)).const_mul B.scale
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
      have hunion : Set.Ioc 0 ε ∪ Set.Ioc ε t = Set.Ioc 0 t := Set.Ioc_union_Ioc_eq_Ioc hε.le hεt
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_g.mono_set (fun _ hx ↦ ⟨hx.1.le, hx.2.trans hεt⟩))
        (hint_g.mono_set (fun _ hx ↦ ⟨hε.le.trans hx.1.le, hx.2⟩))]
    have hi_t := (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hF_c hF_p
      (lt_of_lt_of_le hε hεt)).1
    have hi_ε := (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hF_c hF_p hε).1
    have hi_int : Integrable
        (fun z ↦ F z * ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) volume := by
      have hrew : (fun z ↦ F z * ∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) =
          fun z ↦ ∫ s in Set.Icc ε t, F z * B.adjointAt s (B.evolvedRho f₀ s) z :=
        funext fun z ↦ (integral_const_mul _ _).symm
      rw [hrew]; exact hprod_int.integral_prod_right
    have hΔ_rew : (fun z ↦ F z * Δ z) = fun z ↦
        (F z * B.evolvedRho f₀ t z - F z * B.evolvedRho f₀ ε z) -
          F z * (∫ s in Set.Icc ε t, B.adjointAt s (B.evolvedRho f₀ s) z) :=
      funext fun z ↦ by dsimp only [Δ]; ring
    have hi_sub : Integrable
        (fun z ↦ F z * B.evolvedRho f₀ t z - F z * B.evolvedRho f₀ ε z) volume :=
      hi_t.sub hi_ε
    rw [hΔ_rew, integral_sub hi_sub hi_int, integral_sub hi_t hi_ε, hfub,
      ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ F (hε.le.trans hεt),
      ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ F hε.le]
    have hDt := hDyn t (hε.le.trans hεt)
    have hDε := hDyn ε hε.le
    linarith
  have hcos : ∀ ξ : ι → ℝ, ∫ z, Real.cos (dotProduct ξ z) * Δ z = 0 := fun ξ ↦
    hchar _ (isAdmissibleObservable_cos_dotProduct ξ)
      (fun r hr ↦ B.integral_cos_evolvedMeasure_sub_eq hA₀ hX hf₀ ξ hr)
  have hsin : ∀ ξ : ι → ℝ, ∫ z, Real.sin (dotProduct ξ z) * Δ z = 0 := fun ξ ↦
    hchar _ (isAdmissibleObservable_sin_dotProduct ξ)
      (fun r hr ↦ B.integral_sin_evolvedMeasure_sub_eq hA₀ hX hf₀ ξ hr)
  have hzero := eq_zero_of_continuous_integrable_charFun_zero hΔ_cont hΔ_int hcos hsin y
  dsimp only [Δ] at hzero
  linarith

/-- Classical time derivative `∂_t ρ_t(y) = (L_t^* ρ_t)(y)` for every `s > 0` and `y : ι → ℝ`. -/
theorem BoundaryLangevinDiffusion.hasDerivAt_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (y : ι → ℝ) :
    HasDerivAt (fun r ↦ B.evolvedRho f₀ r y) (B.adjointAt s (B.evolvedRho f₀ s) y) s := by
  let ε : ℝ := s / 2
  have hε : 0 < ε := half_pos hs
  have hεs : ε < s := half_lt_self hs
  let g : ℝ → ℝ := fun r ↦ B.adjointAt r (B.evolvedRho f₀ r) y
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, trivial⟩
  have hg_int : IntervalIntegrable g volume ε s :=
    (hg_cont.mono (show Set.Icc ε s ⊆ Set.Ioi 0 from
      fun _ hr ↦ lt_of_lt_of_le hε hr.1)).intervalIntegrable_of_Icc hεs.le
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
    hg_cont.stronglyMeasurableAtFilter isOpen_Ioi s hs
  have hg_cat : ContinuousAt g s := hg_cont.continuousAt (isOpen_Ioi.mem_nhds hs)
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_cat).const_add
    (B.evolvedRho f₀ ε y)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hεs] with r hr
  have hεr : ε ≤ r := le_of_lt hr
  have hfp := B.evolvedRho_sub_eq_integral_adjointAt hA₀ hX hf₀ hε hεr y
  rw [intervalIntegral.integral_of_le hεr, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  linarith

/-- Full `[0, t]` Kolmogorov / Dynkin forward identity for every admissible observable `F` and
every `t ≥ 0`. -/
theorem BoundaryLangevinDiffusion.integral_evolvedMeasure_sub_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, F y ∂(B.evolvedMeasure f₀ t) - ∫ y, F y ∂(B.evolvedMeasure f₀ 0) =
      ∫ s in Set.Icc 0 t, (∫ y, B.generatorAt s F y ∂(B.evolvedMeasure f₀ s)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hF_c : Continuous F := hF.contDiff.continuous
  have hF_p : HasPolynomialGrowth F := hF.hasPolynomialGrowth
  have hIcc_eq (ε : ℝ) (hε : 0 < ε) (hεt : ε ≤ t) :
      ∫ y, F y ∂(B.evolvedMeasure f₀ t) - ∫ y, F y ∂(B.evolvedMeasure f₀ ε) =
        ∫ s in Set.Icc ε t, (∫ y, B.generatorAt s F y ∂(B.evolvedMeasure f₀ s)) := by
    have hprod_int := integrable_mul_adjointAt_prod B hA₀ hX hf₀ hF_c hF_p hε hεt
    have hi_t := (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hF_c hF_p ht_pos).1
    have hi_ε := (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hF_c hF_p hε).1
    rw [B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ F ht,
      B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ F hε.le,
      ← integral_sub hi_t hi_ε]
    have hpt : (fun y ↦ F y * B.evolvedRho f₀ t y - F y * B.evolvedRho f₀ ε y) =
        fun y ↦ ∫ s in Set.Icc ε t, F y * B.adjointAt s (B.evolvedRho f₀ s) y := funext fun y ↦ by
      rw [← mul_sub, B.evolvedRho_sub_eq_integral_adjointAt hA₀ hX hf₀ hε hεt y, integral_const_mul]
    rw [hpt, (integral_prod_symm _ hprod_int).symm.trans (integral_prod _ hprod_int)]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    rw [← B.integral_generatorAt_mul_evolvedRho_eq hA₀ hX hf₀ hF hs_pos,
      ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀
        (B.generatorAt s F) hs_pos.le]
  let g : ℝ → ℝ := fun s ↦ ∫ y, B.generatorAt s F y ∂(B.evolvedMeasure f₀ s)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hrew : g = fun s ↦ B.scale * ∫ y, B.unscaledGeneratorAt s F y ∂(B.evolvedMeasure f₀ s) :=
      funext fun s ↦ by
        dsimp only [g]; simp_rw [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul]
    rw [hrew]
    exact continuousOn_const.mul
      (B.continuousOn_integral_unscaledGeneratorAt_evolvedMeasure hA₀ hX hf₀ hF)
  have hLHS : Tendsto (fun ε ↦ ∫ y, F y ∂(B.evolvedMeasure f₀ t) -
      ∫ y, F y ∂(B.evolvedMeasure f₀ ε)) (𝓝[>] 0)
      (𝓝 (∫ y, F y ∂(B.evolvedMeasure f₀ t) - ∫ y, F y ∂(B.evolvedMeasure f₀ 0))) := by
    have hc0 : ContinuousWithinAt (fun ε ↦ ∫ y, F y ∂(B.evolvedMeasure f₀ ε)) (Set.Ioi 0) 0 :=
      ((B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ hF_c hF_p) 0 Set.self_mem_Ici).mono
        Set.Ioi_subset_Ici_self
    exact tendsto_const_nhds.sub hc0
  have hRHS : Tendsto (fun ε ↦ ∫ s in Set.Icc ε t, g s) (𝓝[>] 0)
      (𝓝 (∫ s in Set.Icc 0 t, g s)) := by
    have hg_on : IntegrableOn g (Set.Icc 0 t) volume :=
      (hg_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hg_uIcc : IntegrableOn g (Set.uIcc 0 t) volume := by
      rwa [Set.uIcc_of_le ht]
    have hsub_t : Tendsto (fun ε ↦ (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..ε, g s) (𝓝[>] 0)
        (𝓝 ((∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..(0 : ℝ), g s)) := by
      refine tendsto_const_nhds.sub ?_
      have hc : ContinuousOn (fun ε ↦ ∫ s in (0 : ℝ)..ε, g s) (Set.Icc 0 t) := by
        simpa only [Set.uIcc_of_le ht] using
          intervalIntegral.continuousOn_primitive_interval hg_uIcc
      exact (hc 0 ⟨le_rfl, ht⟩).mono_left (by
        rw [nhdsWithin_le_iff]
        exact mem_nhdsWithin.mpr ⟨Set.Iio t, isOpen_Iio, ht_pos,
          fun x hx ↦ ⟨le_of_lt hx.2, le_of_lt hx.1⟩⟩)
    rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hsub_t
    refine hsub_t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    have hε0 : 0 ≤ ε := hε.1.le
    have hεt : ε ≤ t := hε.2.le
    rw [intervalIntegral.integral_of_le hε0, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsplit : ∫ s in Set.Icc 0 t, g s =
        (∫ s in Set.Icc 0 ε, g s) + ∫ s in Set.Icc ε t, g s := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
      have hunion : Set.Ioc 0 ε ∪ Set.Ioc ε t = Set.Ioc 0 t := Set.Ioc_union_Ioc_eq_Ioc hε0 hεt
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_on.mono_set fun _ hx ↦ ⟨hx.1.le, hx.2.trans hεt⟩)
        (hg_on.mono_set fun _ hx ↦ ⟨hε0.trans hx.1.le, hx.2⟩)]
    linarith
  have heq_ev : (fun ε ↦ ∫ y, F y ∂(B.evolvedMeasure f₀ t) -
      ∫ y, F y ∂(B.evolvedMeasure f₀ ε)) =ᶠ[𝓝[>] 0] fun ε ↦ ∫ s in Set.Icc ε t, g s := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    exact hIcc_eq ε hε.1 hε.2.le
  exact tendsto_nhds_unique (hLHS.congr' heq_ev) hRHS

end PointwiseFokkerPlanckAndDynkin

end ProbabilityTheory
