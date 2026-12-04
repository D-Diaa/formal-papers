module

public import PaperLib.Probability.HypoellipticDiffusion.TransitionRegularity

/-!
# Instantaneous Fisher Information and Bulk Dirichlet Integrability

This module proves that for every strictly positive time `t > 0`, the evolved hypoelliptic density
`B.evolvedRho f₀ t` and relative density `B.evolvedDensity f₀ t` have finite coordinate Fisher
information, finite tilted left-bath Fisher information, finite bulk directional Dirichlet
dissipation, and finite `(1 + y · y)`-weighted coordinate Fisher information.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion
  Filter Topology Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

private lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_add_le_two_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    dotProduct (a + b) (a + b) ≤ 2 * dotProduct a a + 2 * dotProduct b b := by
  have hsub : 0 ≤ dotProduct (a - b) (a - b) := dotProduct_self_nonneg' _
  have hid : dotProduct (a + b) (a + b) + dotProduct (a - b) (a - b) =
      2 * dotProduct a a + 2 * dotProduct b b := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-! ### Section 1: Cauchy–Schwarz and Gaussian Mixture Product Representations -/

section ProductRepresentations

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Elementary integral Cauchy–Schwarz inequality `(∫ g)^2 / (∫ p) ≤ ∫ g^2 / p` for strictly
positive integrable weights `p`. -/
lemma sq_integral_div_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g p : Ω → ℝ} (hp_pos : ∀ᵐ ω ∂μ, 0 < p ω) (hp_int : Integrable p μ)
    (hg_int : Integrable g μ) (hdiv_int : Integrable (fun ω ↦ (g ω) ^ 2 / p ω) μ)
    (hP_pos : 0 < ∫ ω, p ω ∂μ) :
    (∫ ω, g ω ∂μ) ^ 2 / (∫ ω, p ω ∂μ) ≤ ∫ ω, (g ω) ^ 2 / p ω ∂μ := by
  let c : ℝ := (∫ ω, g ω ∂μ) / (∫ ω, p ω ∂μ)
  have hnonneg : 0 ≤ ∫ ω, (g ω - c * p ω) ^ 2 / p ω ∂μ :=
    integral_nonneg_of_ae (hp_pos.mono fun ω hω ↦ div_nonneg (sq_nonneg _) hω.le)
  have hexpand : (fun ω ↦ (g ω - c * p ω) ^ 2 / p ω) =ᵐ[μ]
      fun ω ↦ (g ω) ^ 2 / p ω - 2 * c * g ω + c ^ 2 * p ω := by
    filter_upwards [hp_pos] with ω hω
    have hne : p ω ≠ 0 := hω.ne'
    field_simp [hne]; ring
  have h1 : Integrable (fun ω ↦ (g ω) ^ 2 / p ω - 2 * c * g ω) μ :=
    hdiv_int.sub (hg_int.const_mul (2 * c))
  have h2 : Integrable (fun ω ↦ c ^ 2 * p ω) μ := hp_int.const_mul (c ^ 2)
  rw [integral_congr_ae hexpand, integral_add h1 h2,
    integral_sub hdiv_int (hg_int.const_mul (2 * c)),
    integral_const_mul, integral_const_mul] at hnonneg
  have hP_ne : ∫ ω, p ω ∂μ ≠ 0 := hP_pos.ne'
  have halg : 2 * c * (∫ ω, g ω ∂μ) - c ^ 2 * (∫ ω, p ω ∂μ) =
      (∫ ω, g ω ∂μ) ^ 2 / (∫ ω, p ω ∂μ) := by
    dsimp only [c]; field_simp [hP_ne]; ring
  linarith

private lemma isOpen_det_pos_domain :
    IsOpen (((Set.univ : Set (ι → ℝ)) ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ
      (Set.univ : Set (ι → ℝ))) :=
  (isOpen_univ.prod (isOpen_lt continuous_const
    (Continuous.matrix_det (continuous_id : Continuous (fun C : ι → ι → ℝ ↦ C))))).prod
    isOpen_univ

private lemma nonempty_det_pos_domain :
    (((Set.univ : Set (ι → ℝ)) ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ
      (Set.univ : Set (ι → ℝ))).Nonempty :=
  ⟨((0, ((1 : Matrix ι ι ℝ) : ι → ι → ℝ)), 0),
    ⟨⟨trivial, by change 0 < Matrix.det (1 : Matrix ι ι ℝ); simp⟩, trivial⟩⟩

/-- Squared norm bound `‖C⁻¹ (A z)‖² ≤ (minQuadForm C)⁻¹ ‖z‖²` where `A = posDefFactor hC`. -/
private lemma dotProduct_inv_mulVec_posDefFactor_self_le [Nonempty ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (z : ι → ℝ) :
    dotProduct (C⁻¹.mulVec ((posDefFactor hC).mulVec z))
        (C⁻¹.mulVec ((posDefFactor hC).mulVec z)) ≤
      (minQuadForm C)⁻¹ * dotProduct z z := by
  set w : ι → ℝ := C⁻¹.mulVec ((posDefFactor hC).mulVec z)
  have hCw : C.mulVec w = (posDefFactor hC).mulVec z := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),
      Matrix.one_mulVec]
  have hquad : dotProduct w (C.mulVec w) = dotProduct z z := by
    rw [hCw, dotProduct_comm]
    exact dotProduct_inv_mulVec_posDefFactor hC z
  have hmin := minQuadForm_mul_dotProduct_le C w
  rw [hquad] at hmin
  have hmin_pos : 0 < minQuadForm C := minQuadForm_pos_of_posDef hC
  have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hmin_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hmin_pos.ne', one_mul] at hmul

/-- Integral representation of `coordPartial i (B.evolvedRho f₀ t) y` over `ν_{T_+} ⊗ P`. -/
private lemma coordPartial_evolvedRho_eq_prod_integral
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (i : ι) (y : ι → ℝ) :
    coordPartial i (B.evolvedRho f₀ t) y =
      ∫ z : (ι → ℝ) × MultiWienerSpace κ,
        f₀ z.1 * coordPartial i
          (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y
        ∂((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ)) ∧
      Integrable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
        f₀ z.1 * coordPartial i
          (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y)
        ((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ)) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  let ν := gaussianRefMeasure ι B.TPlus
  let P := multiWienerMeasure κ
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ (fun _ ↦ Pi.single i (1 : ℝ))
  obtain ⟨K, _, hmaj⟩ := B.exists_uniform_gaussDensity_majorant hA₀ hX ht le_rfl 1 0
  let bd_ω : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (gramianMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + 1))
  have hbd_ω_int : Integrable bd_ω P :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX ht' (Fintype.card ι + 1))).const_mul K
  have hf₀_int : Integrable f₀ ν := by
    simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  have hint_prod : Integrable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
      f₀ z.1 * coordPartial i
        (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y)
      (ν.prod P) := by
    have hdom := hf₀_int.mul_prod hbd_ω_int
    have hmap_meas : Measurable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
        (((B.condMean t.toNNReal z.2 z.1, (covMat B t.toNNReal z.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
      ((B.measurable_condMean hA₀ hX t.toNNReal).prodMk
        ((B.measurable_covMat t.toNNReal).comp measurable_snd)).prodMk measurable_const
    have hae_mem : ∀ᵐ z ∂(ν.prod P),
        (((B.condMean t.toNNReal z.2 z.1, (covMat B t.toNNReal z.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈
          (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((B.ae_forall_covMat_posDef hA₀ hX).mono fun ω hpos ↦
          (hpos t.toNNReal ht').det_pos)).mono
        fun _ hz ↦ ⟨⟨trivial, hz⟩, trivial⟩
    have hcont_ev : ContinuousOn (fun p : ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ) ↦
        ev (iteratedFDeriv ℝ 1 (gaussDensity p.1.1 p.1.2) p.2))
        ((Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ) :=
      ev.continuous.comp_continuousOn (continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 1)
    have hcp_asm : AEStronglyMeasurable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
        coordPartial i
          (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y)
        (ν.prod P) :=
      (aestronglyMeasurable_comp_of_continuousOn isOpen_det_pos_domain nonempty_det_pos_domain
        hcont_ev hmap_meas hae_mem).congr
        (ae_of_all _ fun z ↦ (coordPartial_eq_iteratedFDeriv_one
          (((contDiff_gaussDensity _ _).differentiable (by simp)) y) i).symm)
    refine hdom.mono' ((hf₀.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      hcp_asm) ?_
    have hmaj_prod : ∀ᵐ z ∂(ν.prod P),
        ‖iteratedFDeriv ℝ 1
          (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y‖ ≤
          bd_ω z.2 :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (hmaj.mono fun ω hω ↦ fun x ↦ by
          simpa only [pow_zero, one_mul, mul_one] using hω t ⟨le_rfl, le_rfl⟩ x y)).mono
        fun z hz ↦ hz z.1
    filter_upwards [hmaj_prod] with z hz
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 z.1)]
    have hcp_le := norm_coordPartial_le_iteratedFDeriv_one
      (((contDiff_gaussDensity (B.condMean t.toNNReal z.2 z.1)
        (covMat B t.toNNReal z.2)).differentiable (by simp)) y) i
    exact mul_le_mul_of_nonneg_left (hcp_le.trans hz) (hf₀.2.1 z.1).le
  refine ⟨?_, hint_prod⟩
  rw [integral_prod _ hint_prod]
  have hd_rho := ((B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).differentiable (by simp)) y
  rw [coordPartial_eq_iteratedFDeriv_one hd_rho i,
    B.iteratedFDeriv_evolvedRho hA₀ hX hf₀ ht y 1]
  have hint_x : Integrable (fun x ↦ f₀ x • iteratedFDeriv ℝ 1 (B.transitionKernel t x) y) ν := by
    obtain ⟨M₁, _, hM₁⟩ := B.exists_norm_iteratedFDeriv_transitionKernel_le hA₀ hX ht 1
    refine (hf₀_int.const_mul M₁).mono'
      (hf₀.1.continuous.smul (B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX ht y 1)
        ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₁ x y) (hf₀.2.1 x).le
  change ev (∫ x, f₀ x • iteratedFDeriv ℝ 1 (B.transitionKernel t x) y ∂ν) = _
  rw [← ev.integral_comp_comm hint_x]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [map_smul, smul_eq_mul, B.iteratedFDeriv_transitionKernel hA₀ hX ht x y 1]
  have hint_ω : Integrable (fun ω ↦ iteratedFDeriv ℝ 1
      (gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω)) y) P := by
    refine hbd_ω_int.mono'
      (B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht x y 1) ?_
    filter_upwards [hmaj] with ω hω
    simpa only [pow_zero, one_mul, mul_one] using hω t ⟨le_rfl, le_rfl⟩ x y
  rw [← ev.integral_comp_comm hint_ω, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [ev, ContinuousMultilinearMap.apply_apply]
  rw [coordPartial_eq_iteratedFDeriv_one
    (((contDiff_gaussDensity _ _).differentiable (by simp)) y) i]

/-- Integral representation of `B.evolvedRho f₀ t y` over `ν_{T_+} ⊗ P`. -/
private lemma evolvedRho_eq_prod_integral
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    B.evolvedRho f₀ t y =
      ∫ z : (ι → ℝ) × MultiWienerSpace κ,
        f₀ z.1 * gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y
        ∂((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ)) ∧
      Integrable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
        f₀ z.1 * gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y)
        ((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ)) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  let ν := gaussianRefMeasure ι B.TPlus
  let P := multiWienerMeasure κ
  obtain ⟨K, _, hmaj⟩ := B.exists_uniform_gaussDensity_majorant hA₀ hX ht le_rfl 0 0
  let bd_ω : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (gramianMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + 0))
  have hbd_ω_int : Integrable bd_ω P :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX ht' (Fintype.card ι + 0))).const_mul K
  have hf₀_int : Integrable f₀ ν := by
    simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  have hint_prod : Integrable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
      f₀ z.1 * gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y)
      (ν.prod P) := by
    have hdom := hf₀_int.mul_prod hbd_ω_int
    have hmap_meas : Measurable (fun z : (ι → ℝ) × MultiWienerSpace κ ↦
        (((B.condMean t.toNNReal z.2 z.1, (covMat B t.toNNReal z.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
      ((B.measurable_condMean hA₀ hX t.toNNReal).prodMk
        ((B.measurable_covMat t.toNNReal).comp measurable_snd)).prodMk measurable_const
    have hae_mem : ∀ᵐ z ∂(ν.prod P),
        (((B.condMean t.toNNReal z.2 z.1, (covMat B t.toNNReal z.2 : ι → ι → ℝ)), y) :
          ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈
          (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((B.ae_forall_covMat_posDef hA₀ hX).mono fun ω hpos ↦
          (hpos t.toNNReal ht').det_pos)).mono
        fun _ hz ↦ ⟨⟨trivial, hz⟩, trivial⟩
    have hcont_gd : ContinuousOn (fun p : ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ) ↦
        gaussDensity p.1.1 p.1.2 p.2)
        ((Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ) :=
      ((continuous_eval_const (0 : Fin 0 → ι → ℝ)).comp_continuousOn
        (continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 0)).congr fun _ _ ↦ by
        simp only [Function.comp_apply, iteratedFDeriv_zero_apply]
    have hasm := (hf₀.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_of_continuousOn isOpen_det_pos_domain nonempty_det_pos_domain
        hcont_gd hmap_meas hae_mem)
    refine hdom.mono' hasm ?_
    have hmaj_prod : ∀ᵐ z ∂(ν.prod P),
        ‖gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y‖ ≤
          bd_ω z.2 :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (hmaj.mono fun ω hω ↦ fun x ↦ by
          simpa only [pow_zero, one_mul, mul_one, norm_iteratedFDeriv_zero] using
            hω t ⟨le_rfl, le_rfl⟩ x y)).mono fun z hz ↦ hz z.1
    filter_upwards [hmaj_prod] with z hz
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 z.1)]
    exact mul_le_mul_of_nonneg_left hz (hf₀.2.1 z.1).le
  refine ⟨?_, hint_prod⟩
  rw [integral_prod _ hint_prod, B.evolvedRho_of_pos f₀ ht y]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [BoundaryLangevinDiffusion.transitionKernel_apply, ← integral_const_mul]

end ProductRepresentations

/-! ### Section 2: Weighted Coordinate and Bulk Fisher Integrability on `volume` -/

section VolumeFisherBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Joint `AEStronglyMeasurable` for the weighted Gaussian Fisher integrand on
`volume × (ν_{T_+} × P)`. -/
private lemma aestronglyMeasurable_weighted_sq_coordPartial_gaussDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (i : ι) :
    AEStronglyMeasurable
      (fun q : (ι → ℝ) × ((ι → ℝ) × MultiWienerSpace κ) ↦
        (1 + dotProduct q.1 q.1) * (f₀ q.2.1 * (coordPartial i
          (gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1) (covMat B t.toNNReal q.2.2)) q.1) ^ 2 /
          gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1) (covMat B t.toNNReal q.2.2) q.1))
      (volume.prod ((gaussianRefMeasure ι B.TPlus).prod (multiWienerMeasure κ))) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  let ν := gaussianRefMeasure ι B.TPlus
  let P := multiWienerMeasure κ
  let μp := ν.prod P
  have hcont_w : Continuous (fun y : ι → ℝ ↦ 1 + dotProduct y y) :=
    continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).fun_mul (continuous_apply j))
  have hmap_meas : Measurable (fun q : (ι → ℝ) × ((ι → ℝ) × MultiWienerSpace κ) ↦
      (((B.condMean t.toNNReal q.2.2 q.2.1, (covMat B t.toNNReal q.2.2 : ι → ι → ℝ)), q.1) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
    (((B.measurable_condMean hA₀ hX t.toNNReal).comp measurable_snd).prodMk
      ((B.measurable_covMat t.toNNReal).comp (measurable_snd.comp measurable_snd))).prodMk
      measurable_fst
  have hae_mem : ∀ᵐ q ∂(volume.prod μp),
      (((B.condMean t.toNNReal q.2.2 q.2.1, (covMat B t.toNNReal q.2.2 : ι → ι → ℝ)), q.1) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈
        (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ := by
    have hpos_p : ∀ᵐ z ∂μp, 0 < Matrix.det (covMat B t.toNNReal z.2) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((B.ae_forall_covMat_posDef hA₀ hX).mono fun ω hpos ↦
          (hpos t.toNNReal ht').det_pos)
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hpos_p).mono
      fun _ hC ↦ ⟨⟨trivial, hC⟩, trivial⟩
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ (fun _ ↦ Pi.single i (1 : ℝ))
  have hcp_asm : AEStronglyMeasurable (fun q : (ι → ℝ) × ((ι → ℝ) × MultiWienerSpace κ) ↦
      coordPartial i (gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1)
        (covMat B t.toNNReal q.2.2)) q.1) (volume.prod μp) :=
    (aestronglyMeasurable_comp_of_continuousOn isOpen_det_pos_domain nonempty_det_pos_domain
      (ev.continuous.comp_continuousOn (continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 1))
      hmap_meas hae_mem).congr
      (ae_of_all _ fun q ↦ (coordPartial_eq_iteratedFDeriv_one
        (((contDiff_gaussDensity _ _).differentiable (by simp)) q.1) i).symm)
  have hgd_asm : AEStronglyMeasurable (fun q : (ι → ℝ) × ((ι → ℝ) × MultiWienerSpace κ) ↦
      gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1) (covMat B t.toNNReal q.2.2) q.1)
      (volume.prod μp) :=
    (aestronglyMeasurable_comp_of_continuousOn isOpen_det_pos_domain nonempty_det_pos_domain
      ((continuous_eval_const (0 : Fin 0 → ι → ℝ)).comp_continuousOn
        (continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 0)) hmap_meas hae_mem).congr
      (ae_of_all _ fun _ ↦ iteratedFDeriv_zero_apply _)
  have hnum_asm := (hcp_asm.pow 2).mul hgd_asm.aemeasurable.inv.aestronglyMeasurable
  have hbase := (hcont_w.measurable.comp measurable_fst).aestronglyMeasurable.mul
    ((hf₀.1.continuous.measurable.comp (measurable_fst.comp measurable_snd)
      ).aestronglyMeasurable.mul hnum_asm)
  refine hbase.congr (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Function.comp_apply]
  rw [← div_eq_mul_inv, mul_div_assoc]

/-- Weighted `L¹(volume)` integrability of `(1 + y · y) * (coordPartial i ρ_t y)^2 / ρ_t y` for
every `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_one_add_dot_mul_sq_coordPartial_evolvedRho_div
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (i : ι) :
    Integrable
      (fun y ↦ (1 + dotProduct y y) *
        ((coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y))
      volume := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  let ν := gaussianRefMeasure ι B.TPlus
  let P := multiWienerMeasure κ
  let μp := ν.prod P
  let H : (ι → ℝ) × ((ι → ℝ) × MultiWienerSpace κ) → ℝ := fun q ↦
    (1 + dotProduct q.1 q.1) * (f₀ q.2.1 * (coordPartial i
      (gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1) (covMat B t.toNNReal q.2.2)) q.1) ^ 2 /
      gaussDensity (B.condMean t.toNNReal q.2.2 q.2.1) (covMat B t.toNNReal q.2.2) q.1)
  have hcont_w : Continuous (fun y : ι → ℝ ↦ 1 + dotProduct y y) :=
    continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).fun_mul (continuous_apply j))
  have hpoly_w : HasPolynomialGrowth (fun y : ι → ℝ ↦ 1 + dotProduct y y) :=
    (hasPolynomialGrowth_const 1).add (HasPolynomialGrowth.finsetSum Finset.univ fun j _ ↦ by
      simpa only [sq] using (isAdmissibleObservable_eval j).hasPolynomialGrowth.sq)
  have hH_asm : AEStronglyMeasurable H (volume.prod μp) :=
    aestronglyMeasurable_weighted_sq_coordPartial_gaussDensity B hA₀ hX hf₀ ht i
  obtain ⟨KF, hKF_nn, hKF⟩ := B.exists_forcingIntegral_dot_le_mul_sq t.toNNReal
  let M_C : ℝ := max (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hMC_pos : 0 < M_C :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)) (le_max_right _ _)
  let J2 : ℝ := ∫ u : ι → ℝ, dotProduct u u ∂(gaussianRefMeasure ι 1)
  let J4 : ℝ := ∫ u : ι → ℝ, (dotProduct u u) ^ 2 ∂(gaussianRefMeasure ι 1)
  have hint_u2 : Integrable (fun u : ι → ℝ ↦ dotProduct u u) (gaussianRefMeasure ι 1) := by
    have hrew : (fun u : ι → ℝ ↦ dotProduct u u) = fun u ↦ ∑ j : ι, u j ^ 2 :=
      funext fun u ↦ Finset.sum_congr rfl fun j _ ↦ (sq (u j)).symm
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (isAdmissibleObservable_eval_sq j).contDiff.continuous
        (isAdmissibleObservable_eval_sq j).hasPolynomialGrowth
  have hint_u4 : Integrable (fun u : ι → ℝ ↦ (dotProduct u u) ^ 2) (gaussianRefMeasure ι 1) := by
    have hcont : Continuous (fun u : ι → ℝ ↦ (dotProduct u u) ^ 2) :=
      (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).fun_mul (continuous_apply j)).pow 2
    have hpoly : HasPolynomialGrowth (fun u : ι → ℝ ↦ (dotProduct u u) ^ 2) :=
      (HasPolynomialGrowth.finsetSum Finset.univ fun j _ ↦ by
        simpa only [sq] using (isAdmissibleObservable_eval j).hasPolynomialGrowth.sq).sq
    exact integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 hcont hpoly
  have hJ2_nn : 0 ≤ J2 := integral_nonneg fun u ↦ dotProduct_self_nonneg' u
  have hJ4_nn : 0 ≤ J4 := integral_nonneg fun u ↦ sq_nonneg _
  let Kx_const : ℝ := (1 + 4 * KF * t ^ 2 + 4) * J2 + 2 * M_C * J4
  have hH_int : Integrable H (volume.prod μp) := by
    rw [integrable_prod_iff' hH_asm]
    have hgood_ω : ∀ᵐ ω ∂P,
        (covMat B t.toNNReal ω).PosDef ∧
        (∀ v : ι → ℝ, dotProduct ((flowMat B t.toNNReal ω).mulVec v)
          ((flowMat B t.toNNReal ω).mulVec v) ≤ dotProduct v v) ∧
        (∀ v : ι → ℝ, dotProduct v ((covMat B t.toNNReal ω).mulVec v) ≤
          M_C * dotProduct v v) := by
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, ae_forall_flowMat_props B hA₀ hX,
        ae_forall_covMat_identity_and_bounds B hA₀ hX] with ω hpos hflow hcov
      exact ⟨hpos t.toNNReal ht', fun v ↦ (hflow.2.2.2.2.2.1 t.toNNReal v).2.1,
        fun v ↦ (hcov t.toNNReal).2 v |>.2.2.2⟩
    have hgood_p : ∀ᵐ z ∂μp,
        (covMat B t.toNNReal z.2).PosDef ∧
        (∀ v : ι → ℝ, dotProduct ((flowMat B t.toNNReal z.2).mulVec v)
          ((flowMat B t.toNNReal z.2).mulVec v) ≤ dotProduct v v) ∧
        (∀ v : ι → ℝ, dotProduct v ((covMat B t.toNNReal z.2).mulVec v) ≤
          M_C * dotProduct v v) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hgood_ω
    have hslice (z : (ι → ℝ) × MultiWienerSpace κ)
        (hC : (covMat B t.toNNReal z.2).PosDef)
        (hflow_z : ∀ v : ι → ℝ, dotProduct ((flowMat B t.toNNReal z.2).mulVec v)
          ((flowMat B t.toNNReal z.2).mulVec v) ≤ dotProduct v v)
        (hMC_z : ∀ v : ι → ℝ, dotProduct v ((covMat B t.toNNReal z.2).mulVec v) ≤
          M_C * dotProduct v v) :
        Integrable (fun y ↦ H (y, z)) volume ∧
        ∫ y, ‖H (y, z)‖ ≤
          (Kx_const * (1 + dotProduct z.1 z.1) * f₀ z.1) *
            (minQuadForm (covMat B t.toNNReal z.2))⁻¹ := by
      set m := B.condMean t.toNNReal z.2 z.1
      set C := covMat B t.toNNReal z.2
      have hCt : Matrix.transpose C = C := covMat_transpose B t.toNNReal z.2
      have hH_eq : (fun y ↦ H (y, z)) =
          fun y ↦ ((1 + dotProduct y y) * (f₀ z.1 * ((C⁻¹.mulVec (y - m)) i) ^ 2)) *
            gaussDensity m C y :=
        funext fun y ↦ by
          change (1 + dotProduct y y) *
              (f₀ z.1 * coordPartial i (gaussDensity m C) y ^ 2 / gaussDensity m C y) = _
          rw [coordPartial_gaussDensity hCt i y]
          have hgd_ne : gaussDensity m C y ≠ 0 := (gaussDensity_pos hC y).ne'
          field_simp [hgd_ne]
      have hg_cont : Continuous (fun y : ι → ℝ ↦
          (1 + dotProduct y y) * (f₀ z.1 * ((C⁻¹.mulVec (y - m)) i) ^ 2)) := by
        refine hcont_w.mul (continuous_const.mul (Continuous.pow ?_ 2))
        have hrew : (fun y : ι → ℝ ↦ (C⁻¹.mulVec (y - m)) i) =
            fun y ↦ ∑ j : ι, C⁻¹ i j * (y j - m j) :=
          funext fun y ↦ by simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        rw [hrew]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).sub continuous_const)
      have hg_poly : HasPolynomialGrowth (fun y : ι → ℝ ↦
          (1 + dotProduct y y) * (f₀ z.1 * ((C⁻¹.mulVec (y - m)) i) ^ 2)) := by
        have hlin : HasPolynomialGrowth (fun y : ι → ℝ ↦ (C⁻¹.mulVec (y - m)) i) := by
          have hrew : (fun y : ι → ℝ ↦ (C⁻¹.mulVec (y - m)) i) =
              fun y ↦ ∑ j : ι, C⁻¹ i j * (y j - m j) :=
            funext fun y ↦ by simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
          rw [hrew]
          exact HasPolynomialGrowth.finsetSum Finset.univ fun j _ ↦
            (((isAdmissibleObservable_eval j).hasPolynomialGrowth).sub
              (hasPolynomialGrowth_const (m j))).const_mul (C⁻¹ i j)
        exact hpoly_w.mul (hlin.sq.const_mul (f₀ z.1))
      have hint_y : Integrable (fun y ↦ H (y, z)) volume := by
        rw [hH_eq]
        exact integrable_mul_gaussDensity_of_hasPolynomialGrowth hC hg_cont hg_poly
      refine ⟨hint_y, ?_⟩
      have hnn_y : ∀ y, 0 ≤ H (y, z) := fun y ↦ by
        rw [congrFun hH_eq y]
        have := dotProduct_self_nonneg' y; have := hf₀.2.1 z.1
        exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg this.le (sq_nonneg _)))
          (gaussDensity_nonneg hC y)
      have hnorm_eq : (fun y ↦ ‖H (y, z)‖) = fun y ↦ H (y, z) :=
        funext fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn_y y)]
      rw [hnorm_eq, hH_eq, integral_mul_gaussDensity_eq hC]
      have hm_dot : dotProduct m m ≤ 2 * dotProduct z.1 z.1 + 2 * KF * t ^ 2 := by
        dsimp only [m]; rw [BoundaryLangevinDiffusion.condMean_def]
        have h1 := hflow_z (z.1 + B.forcingIntegral t.toNNReal z.2)
        have h2 := dotProduct_add_le_two_mul z.1 (B.forcingIntegral t.toNNReal z.2)
        have hF_bd := hKF t.toNNReal le_rfl z.2
        rw [Real.coe_toNNReal t ht.le] at hF_bd
        linarith
      have htrans (u : ι → ℝ) :
          (1 + dotProduct (m + (posDefFactor hC).mulVec u) (m + (posDefFactor hC).mulVec u)) *
            (f₀ z.1 * ((C⁻¹.mulVec (m + (posDefFactor hC).mulVec u - m)) i) ^ 2) ≤
          f₀ z.1 * ((minQuadForm C)⁻¹ *
            ((1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * dotProduct u u +
              2 * M_C * (dotProduct u u) ^ 2)) := by
        rw [add_sub_cancel_left]
        have hsq_le : ((C⁻¹.mulVec ((posDefFactor hC).mulVec u)) i) ^ 2 ≤
            (minQuadForm C)⁻¹ * dotProduct u u := by
          have h1 : ((C⁻¹.mulVec ((posDefFactor hC).mulVec u)) i) ^ 2 ≤
              dotProduct (C⁻¹.mulVec ((posDefFactor hC).mulVec u))
                (C⁻¹.mulVec ((posDefFactor hC).mulVec u)) := by
            have h2 := Finset.single_le_sum (f := fun j : ι ↦
                ((C⁻¹.mulVec ((posDefFactor hC).mulVec u)) j) ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
            simpa only [dotProduct, sq] using h2
          exact h1.trans (dotProduct_inv_mulVec_posDefFactor_self_le hC u)
        have hA_dot : dotProduct ((posDefFactor hC).mulVec u) ((posDefFactor hC).mulVec u) ≤
            M_C * dotProduct u u := dotProduct_posDefFactor_mulVec_le hC hMC_z u
        have hy_dot : 1 + dotProduct (m + (posDefFactor hC).mulVec u)
            (m + (posDefFactor hC).mulVec u) ≤
            1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2 + 2 * M_C * dotProduct u u := by
          have h2 := dotProduct_add_le_two_mul m ((posDefFactor hC).mulVec u)
          linarith
        have hnn1 : 0 ≤ 1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2 + 2 * M_C * dotProduct u u := by
          have := dotProduct_self_nonneg' z.1; have := dotProduct_self_nonneg' u; positivity
        calc (1 + dotProduct (m + (posDefFactor hC).mulVec u) (m + (posDefFactor hC).mulVec u)) *
              (f₀ z.1 * ((C⁻¹.mulVec ((posDefFactor hC).mulVec u)) i) ^ 2)
            ≤ (1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2 + 2 * M_C * dotProduct u u) *
                (f₀ z.1 * ((minQuadForm C)⁻¹ * dotProduct u u)) :=
              mul_le_mul hy_dot (mul_le_mul_of_nonneg_left hsq_le (hf₀.2.1 z.1).le)
                (mul_nonneg (hf₀.2.1 z.1).le (sq_nonneg _)) hnn1
          _ = f₀ z.1 * ((minQuadForm C)⁻¹ *
                ((1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * dotProduct u u +
                  2 * M_C * (dotProduct u u) ^ 2)) := by ring
      have hint_lhs : Integrable (fun u ↦
          (1 + dotProduct (m + (posDefFactor hC).mulVec u) (m + (posDefFactor hC).mulVec u)) *
            (f₀ z.1 * ((C⁻¹.mulVec (m + (posDefFactor hC).mulVec u - m)) i) ^ 2))
          (gaussianRefMeasure ι 1) :=
        (integrable_mul_gaussDensity_iff hC _).mp (hH_eq ▸ hint_y)
      have hint_rhs : Integrable (fun u : ι → ℝ ↦
          f₀ z.1 * ((minQuadForm C)⁻¹ *
            ((1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * dotProduct u u +
              2 * M_C * (dotProduct u u) ^ 2))) (gaussianRefMeasure ι 1) :=
        (((hint_u2.const_mul _).add (hint_u4.const_mul _)).const_mul _).const_mul _
      calc ∫ u, (1 + dotProduct (m + (posDefFactor hC).mulVec u)
              (m + (posDefFactor hC).mulVec u)) *
              (f₀ z.1 * ((C⁻¹.mulVec (m + (posDefFactor hC).mulVec u - m)) i) ^ 2)
              ∂(gaussianRefMeasure ι 1)
          ≤ ∫ u, f₀ z.1 * ((minQuadForm C)⁻¹ *
              ((1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * dotProduct u u +
                2 * M_C * (dotProduct u u) ^ 2)) ∂(gaussianRefMeasure ι 1) :=
            integral_mono hint_lhs hint_rhs htrans
        _ = f₀ z.1 * ((minQuadForm C)⁻¹ *
              ((1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * J2 + 2 * M_C * J4)) := by
            rw [integral_const_mul, integral_const_mul,
              integral_add (hint_u2.const_mul _) (hint_u4.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (Kx_const * (1 + dotProduct z.1 z.1) * f₀ z.1) * (minQuadForm C)⁻¹ := by
            have hx_nn : 0 ≤ dotProduct z.1 z.1 := dotProduct_self_nonneg' z.1
            have hmin_nn : 0 ≤ (minQuadForm C)⁻¹ := inv_nonneg.mpr (minQuadForm_pos_of_posDef hC).le
            have hf_nn : 0 ≤ f₀ z.1 := (hf₀.2.1 z.1).le
            have hKFt : 0 ≤ KF * t ^ 2 := by positivity
            have hinner : (1 + 4 * dotProduct z.1 z.1 + 4 * KF * t ^ 2) * J2 + 2 * M_C * J4 ≤
                Kx_const * (1 + dotProduct z.1 z.1) := by
              dsimp only [Kx_const]
              nlinarith [mul_nonneg hJ2_nn hx_nn, mul_nonneg (mul_nonneg hKFt hJ2_nn) hx_nn,
                mul_nonneg (mul_nonneg hMC_pos.le hJ4_nn) hx_nn]
            have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hf_nn hmin_nn)
            linarith
    refine ⟨hgood_p.mono fun z hz ↦ (hslice z hz.1 hz.2.1 hz.2.2).1, ?_⟩
    have hint_x : Integrable (fun x ↦ Kx_const * (1 + dotProduct x x) * f₀ x) ν :=
      hf₀.2.2.2.1 (continuous_const.mul hcont_w) (hpoly_w.const_mul Kx_const)
    have hcov_int : Integrable (fun ω ↦ (minQuadForm (covMat B t.toNNReal ω))⁻¹) P := by
      simpa only [pow_one] using B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' 1
    refine (hint_x.mul_prod hcov_int).mono' hH_asm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hgood_p] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hslice z hz.1 hz.2.1 hz.2.2).2
  obtain ⟨hH_slice_y, hH_int_y⟩ := (integrable_prod_iff hH_asm).mp hH_int
  have hcont_f : Continuous (fun y ↦
      (1 + dotProduct y y) *
        ((coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y)) := by
    have hcp_cont : Continuous (coordPartial i (B.evolvedRho f₀ t)) :=
      (contDiff_coordPartial i (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le)).continuous
    exact hcont_w.mul ((hcp_cont.pow 2).div (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).continuous
      fun y ↦ (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne')
  refine hH_int_y.mono' hcont_f.aestronglyMeasurable ?_
  filter_upwards [hH_slice_y] with y hy
  have hy_pos : 0 < 1 + dotProduct y y := by have := dotProduct_self_nonneg' y; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy_pos.le
    (div_nonneg (sq_nonneg _) (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).le))]
  obtain ⟨hcp_eq, hcp_int⟩ := coordPartial_evolvedRho_eq_prod_integral B hA₀ hX hf₀ ht i y
  obtain ⟨hrho_eq, hrho_int⟩ := evolvedRho_eq_prod_integral B hA₀ hX hf₀ ht y
  have hp_pos : ∀ᵐ z ∂μp,
      0 < f₀ z.1 * gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y := by
    dsimp only [μp]
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      ((B.ae_forall_covMat_posDef hA₀ hX).mono fun ω hpos ↦ hpos t.toNNReal ht')).mono
      fun z hz ↦ mul_pos (hf₀.2.1 z.1) (gaussDensity_pos hz y)
  have hdiv_eq : (fun z ↦
      (f₀ z.1 * coordPartial i
        (gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2)) y) ^ 2 /
      (f₀ z.1 * gaussDensity (B.condMean t.toNNReal z.2 z.1) (covMat B t.toNNReal z.2) y)) =
      fun z ↦ (1 + dotProduct y y)⁻¹ * H (y, z) := funext fun z ↦ by
    dsimp only [H]
    have hfne : f₀ z.1 ≠ 0 := (hf₀.2.1 z.1).ne'
    have hwne : 1 + dotProduct y y ≠ 0 := hy_pos.ne'
    field_simp [hfne, hwne]
  have hcs := sq_integral_div_integral_le hp_pos hrho_int hcp_int
    (hdiv_eq.symm ▸ hy.const_mul (1 + dotProduct y y)⁻¹)
    (hrho_eq ▸ B.evolvedRho_pos hA₀ hX hf₀ ht.le y)
  rw [← hcp_eq, ← hrho_eq, hdiv_eq, integral_const_mul] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs hy_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at hmul
  exact hmul.trans (integral_mono_ae hy hy.norm (ae_of_all _ fun _ ↦ le_abs_self _))

/-- Instantaneous `L¹(volume)` integrability of `(coordPartial i ρ_t)^2 / ρ_t` for `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_sq_coordPartial_evolvedRho_div
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (i : ι) :
    Integrable (fun y ↦ (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y)
      volume := by
  have hcont : Continuous (fun y ↦
      (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y) :=
    ((contDiff_coordPartial i (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le)).continuous.pow 2).div
      (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).continuous
      fun y ↦ (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne'
  refine (B.integrable_one_add_dot_mul_sq_coordPartial_evolvedRho_div hA₀ hX hf₀ ht i).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hnn : 0 ≤ (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y :=
    div_nonneg (sq_nonneg _) (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1 : (1 : ℝ) ≤ 1 + dotProduct y y := by have := dotProduct_self_nonneg' y; linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hnn

/-- Instantaneous `L¹(volume)` integrability of `(vecFieldAct (B.X k) ρ_t)^2 / ρ_t` for `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_sq_vecFieldAct_X_evolvedRho_div
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (k : κ) :
    Integrable
      (fun y ↦ (vecFieldAct (B.X k) (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y) volume := by
  let LX : (ι → ℝ) →L[ℝ] (ι → ℝ) := (IsLinearMap.mk' (B.X k) (hX k)).toContinuousLinearMap
  let CX : ℝ := (Fintype.card ι : ℝ) * ‖LX‖ ^ 2
  have hCX_nn : 0 ≤ CX := by positivity
  have hX_dot (y : ι → ℝ) : dotProduct (B.X k y) (B.X k y) ≤ CX * dotProduct y y := by
    have hnorm : ‖B.X k y‖ ≤ ‖LX‖ * ‖y‖ := by
      simpa only [LX, LinearMap.coe_toContinuousLinearMap', IsLinearMap.mk'_apply] using
        LX.le_opNorm y
    have h1 : dotProduct (B.X k y) (B.X k y) ≤ (Fintype.card ι : ℝ) * ‖B.X k y‖ ^ 2 := by
      calc dotProduct (B.X k y) (B.X k y) = ∑ i : ι, (B.X k y i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq _).symm
        _ ≤ ∑ _i : ι, ‖B.X k y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
        _ = (Fintype.card ι : ℝ) * ‖B.X k y‖ ^ 2 := by simp
    calc dotProduct (B.X k y) (B.X k y)
        ≤ (Fintype.card ι : ℝ) * ‖B.X k y‖ ^ 2 := h1
      _ ≤ (Fintype.card ι : ℝ) * (‖LX‖ * ‖y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (Nat.cast_nonneg _)
      _ = CX * ‖y‖ ^ 2 := by dsimp only [CX]; ring
      _ ≤ CX * dotProduct y y := mul_le_mul_of_nonneg_left (norm_sq_le_dotProduct_self y) hCX_nn
  have hdom : Integrable (fun y ↦ CX * ∑ i : ι,
      (1 + dotProduct y y) *
        ((coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y)) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      B.integrable_one_add_dot_mul_sq_coordPartial_evolvedRho_div hA₀ hX hf₀ ht i).const_mul CX
  have hcont_f : Continuous (fun y ↦
      (vecFieldAct (B.X k) (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y) :=
    ((contDiff_vecFieldAct (B.contDiff_X k)
      (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le)).continuous.pow 2).div
      (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).continuous
      fun y ↦ (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne'
  refine hdom.mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hρ_pos : 0 < B.evolvedRho f₀ t y := B.evolvedRho_pos hA₀ hX hf₀ ht.le y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hρ_pos.le)]
  have hd_rho := ((B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).differentiable (by simp)) y
  rw [vecFieldAct_eq_sum_coordPartial hd_rho]
  have hcs : (∑ i : ι, B.X k y i * coordPartial i (B.evolvedRho f₀ t) y) ^ 2 ≤
      dotProduct (B.X k y) (B.X k y) *
        ∑ i : ι, (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ B.X k y i) (fun i ↦ coordPartial i (B.evolvedRho f₀ t) y)
    have hdot : ∑ i : ι, (B.X k y i) ^ 2 = dotProduct (B.X k y) (B.X k y) :=
      Finset.sum_congr rfl fun i _ ↦ sq (B.X k y i)
    rwa [hdot] at h1
  have hdot_le : dotProduct (B.X k y) (B.X k y) ≤ CX * (1 + dotProduct y y) :=
    (hX_dot y).trans (mul_le_mul_of_nonneg_left (by linarith) hCX_nn)
  calc (∑ i : ι, B.X k y i * coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y
      ≤ (dotProduct (B.X k y) (B.X k y) *
          ∑ i : ι, (coordPartial i (B.evolvedRho f₀ t) y) ^ 2) / B.evolvedRho f₀ t y :=
        div_le_div_of_nonneg_right hcs hρ_pos.le
    _ ≤ (CX * (1 + dotProduct y y) *
          ∑ i : ι, (coordPartial i (B.evolvedRho f₀ t) y) ^ 2) / B.evolvedRho f₀ t y :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdot_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hρ_pos.le
    _ = CX * ∑ i : ι, (1 + dotProduct y y) *
          ((coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

end VolumeFisherBounds

/-! ### Section 3: Gaussian-Reference Fisher and Bulk Dirichlet Integrability -/

section GaussianReferenceFisher

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Coordinate partial derivative of `gaussianRefDensity ι T`:
`∂_i g_T(y) = -(y_i / T) g_T(y)`. -/
lemma coordPartial_gaussianRefDensity {T : ℝ≥0} (hT : T ≠ 0) (i : ι) (y : ι → ℝ) :
    coordPartial i (gaussianRefDensity ι T) y =
      -(y i / (T : ℝ)) * gaussianRefDensity ι T y := by
  have hfun : gaussianRefDensity ι T =
      gaussDensity (0 : ι → ℝ) ((T : ℝ) • (1 : Matrix ι ι ℝ)) :=
    funext fun z ↦ (gaussDensity_zero_smul_one hT z).symm
  rw [hfun]
  have hsym : Matrix.transpose ((T : ℝ) • (1 : Matrix ι ι ℝ)) = (T : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [coordPartial_gaussDensity hsym i y]
  have hT_ne : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
  have hinv : ((T : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (T : ℝ)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hT_ne, one_smul]
  rw [hinv, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Coordinate derivative of a ratio `ρ / g_T`:
`∂_i (ρ / g_T)(y) = (∂_i ρ(y) + (y_i / T) ρ(y)) / g_T(y)`. -/
lemma coordPartial_div_gaussianRefDensity {T : ℝ≥0} (hT : T ≠ 0) {ρ : (ι → ℝ) → ℝ}
    (hρ : Differentiable ℝ ρ) (i : ι) (y : ι → ℝ) :
    coordPartial i (fun z ↦ ρ z / gaussianRefDensity ι T z) y =
      (coordPartial i ρ y + (y i / (T : ℝ)) * ρ y) / gaussianRefDensity ι T y := by
  rw [coordPartial_eq_deriv_update]
  have hd1 : DifferentiableAt ℝ (fun r : ℝ ↦ ρ (Function.update y i r)) (y i) :=
    (hρ.comp (differentiable_update_coord y i)).differentiableAt
  have hd2 : DifferentiableAt ℝ
      (fun r : ℝ ↦ gaussianRefDensity ι T (Function.update y i r)) (y i) :=
    (((contDiff_gaussianRefDensity T).differentiable (by simp)).comp
      (differentiable_update_coord y i)).differentiableAt
  have hg_ne : gaussianRefDensity ι T y ≠ 0 := (gaussianRefDensity_pos hT y).ne'
  have hdiv := hd1.hasDerivAt.fun_div hd2.hasDerivAt (by rw [Function.update_eq_self]; exact hg_ne)
  simp only [Function.update_eq_self] at hdiv
  rw [hdiv.deriv, ← coordPartial_eq_deriv_update, ← coordPartial_eq_deriv_update,
    coordPartial_gaussianRefDensity hT i y]
  field_simp [hg_ne]; ring

/-- Unified coordinate Fisher integrability of `ρ_t / g_T` under `gaussianRefMeasure ι T` for any
positive temperature `T ≠ 0` and any `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_sq_coordPartial_div_gaussianRefDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (i : ι) {T : ℝ≥0} (hT : T ≠ 0) :
    Integrable
      (fun y ↦ (coordPartial i (fun z ↦ B.evolvedRho f₀ t z / gaussianRefDensity ι T z) y) ^ 2 /
        (B.evolvedRho f₀ t y / gaussianRefDensity ι T y))
      (gaussianRefMeasure ι T) := by
  have hm_g : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι T x)) :=
    (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
  rw [gaussianRefMeasure_eq_withDensity hT,
    integrable_withDensity_iff hm_g (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ t) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).differentiable (by simp)
  have hrew : (fun y ↦ (coordPartial i
        (fun z ↦ B.evolvedRho f₀ t z / gaussianRefDensity ι T z) y) ^ 2 /
        (B.evolvedRho f₀ t y / gaussianRefDensity ι T y) *
        (ENNReal.ofReal (gaussianRefDensity ι T y)).toReal) =
      fun y ↦ (coordPartial i (B.evolvedRho f₀ t) y + (y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2 /
        B.evolvedRho f₀ t y := funext fun y ↦ by
    rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg T y),
      coordPartial_div_gaussianRefDensity hT hρ_diff i y]
    have hg_ne : gaussianRefDensity ι T y ≠ 0 := (gaussianRefDensity_pos hT y).ne'
    have hρ_ne : B.evolvedRho f₀ t y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne'
    field_simp [hg_ne, hρ_ne]
  rw [hrew]
  have h1 := B.integrable_sq_coordPartial_evolvedRho_div hA₀ hX hf₀ ht i
  have hcont_q : Continuous (fun y : ι → ℝ ↦ (y i / (T : ℝ)) ^ 2) :=
    (continuous_pow 2).comp ((continuous_apply (A := fun _ : ι ↦ ℝ) i).div_const (T : ℝ))
  have hpoly_q : HasPolynomialGrowth (fun y : ι → ℝ ↦ (y i / (T : ℝ)) ^ 2) := by
    have hlin : HasPolynomialGrowth (fun y : ι → ℝ ↦ (T : ℝ)⁻¹ * y i) :=
      (isAdmissibleObservable_eval i).hasPolynomialGrowth.const_mul (T : ℝ)⁻¹
    simpa only [div_eq_inv_mul] using hlin.sq
  have h2 : Integrable (fun y ↦ (y i / (T : ℝ)) ^ 2 * B.evolvedRho f₀ t y) volume :=
    (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hcont_q hpoly_q ht).1
  have hcont_lhs : Continuous (fun y ↦
      (coordPartial i (B.evolvedRho f₀ t) y + (y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2 /
        B.evolvedRho f₀ t y) := by
    have hc1 := (contDiff_coordPartial i (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le)).continuous
    have hc2 := (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).continuous
    exact ((hc1.add (((continuous_apply i).div_const _).mul hc2)).pow 2).div hc2
      fun y ↦ (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne'
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hcont_lhs.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  have hρ_pos : 0 < B.evolvedRho f₀ t y := B.evolvedRho_pos hA₀ hX hf₀ ht.le y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hρ_pos.le)]
  have hsq_le : (coordPartial i (B.evolvedRho f₀ t) y + (y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2 ≤
      2 * (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 +
        2 * ((y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2 := by
    nlinarith [sq_nonneg (coordPartial i (B.evolvedRho f₀ t) y -
      (y i / (T : ℝ)) * B.evolvedRho f₀ t y)]
  calc (coordPartial i (B.evolvedRho f₀ t) y + (y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2 /
          B.evolvedRho f₀ t y
      ≤ (2 * (coordPartial i (B.evolvedRho f₀ t) y) ^ 2 +
          2 * ((y i / (T : ℝ)) * B.evolvedRho f₀ t y) ^ 2) / B.evolvedRho f₀ t y :=
        div_le_div_of_nonneg_right hsq_le hρ_pos.le
    _ = 2 * ((coordPartial i (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y) +
          2 * ((y i / (T : ℝ)) ^ 2 * B.evolvedRho f₀ t y) := by
        have hne : B.evolvedRho f₀ t y ≠ 0 := hρ_pos.ne'
        field_simp [hne]

/-- Right-bath coordinate Fisher integrability for `B.evolvedDensity f₀ t` at every `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_coordFisher_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun y ↦ (coordPartial B.iPlus (B.evolvedDensity f₀ t) y) ^ 2 / B.evolvedDensity f₀ t y)
      (gaussianRefMeasure ι B.TPlus) := by
  have hfun : B.evolvedDensity f₀ t =
      fun z ↦ B.evolvedRho f₀ t z / gaussianRefDensity ι B.TPlus z :=
    funext fun z ↦ B.evolvedDensity_of_pos f₀ ht z
  rw [hfun]
  exact B.integrable_sq_coordPartial_div_gaussianRefDensity hA₀ hX hf₀ ht B.iPlus B.TPlus_ne_zero

/-- Left-bath tilted coordinate Fisher integrability for `B.evolvedDensity f₀ t` at `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_tiltedCoordFisher_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun y ↦
        (coordPartial B.iMinus
          (fun z ↦ B.evolvedDensity f₀ t z / gaussianRefRatio ι B.TMinus B.TPlus z) y) ^ 2 /
        (B.evolvedDensity f₀ t y / gaussianRefRatio ι B.TMinus B.TPlus y))
      (gaussianRefMeasure ι B.TMinus) := by
  have hpt (z : ι → ℝ) :
      B.evolvedDensity f₀ t z / gaussianRefRatio ι B.TMinus B.TPlus z =
        B.evolvedRho f₀ t z / gaussianRefDensity ι B.TMinus z := by
    rw [B.evolvedDensity_of_pos f₀ ht z, gaussianRefRatio_apply]
    have hp : gaussianRefDensity ι B.TPlus z ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero z).ne'
    have hm : gaussianRefDensity ι B.TMinus z ≠ 0 := (gaussianRefDensity_pos B.TMinus_ne_zero z).ne'
    field_simp [hp, hm]
  simp_rw [hpt]
  exact B.integrable_sq_coordPartial_div_gaussianRefDensity hA₀ hX hf₀ ht B.iMinus B.TMinus_ne_zero

/-- Bulk directional Dirichlet integrability for `B.evolvedDensity f₀ t` at every `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_dirichlet_X_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (k : κ) :
    Integrable
      (fun y ↦ (vecFieldAct (B.X k) (B.evolvedDensity f₀ t) y) ^ 2 / B.evolvedDensity f₀ t y)
      (gaussianRefMeasure ι B.TPlus) := by
  have hm_g : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι B.TPlus x)) :=
    (contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal
  rw [gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero,
    integrable_withDensity_iff hm_g (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ t) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ ht.le).differentiable (by simp)
  have hf_eq : B.evolvedDensity f₀ t =
      fun z ↦ B.evolvedRho f₀ t z / gaussianRefDensity ι B.TPlus z :=
    funext fun z ↦ B.evolvedDensity_of_pos f₀ ht z
  have hvf_eq (y : ι → ℝ) :
      vecFieldAct (B.X k) (B.evolvedDensity f₀ t) y =
        vecFieldAct (B.X k) (B.evolvedRho f₀ t) y / gaussianRefDensity ι B.TPlus y := by
    have hd_f := ((B.contDiff_evolvedDensity hA₀ hX hf₀ ht.le).differentiable (by simp)) y
    rw [vecFieldAct_eq_sum_coordPartial hd_f, vecFieldAct_eq_sum_coordPartial (hρ_diff y),
      Finset.sum_div]
    have hsplit : ∑ i : ι, B.X k y i * coordPartial i (B.evolvedDensity f₀ t) y =
        ∑ i : ι, (B.X k y i * coordPartial i (B.evolvedRho f₀ t) y /
            gaussianRefDensity ι B.TPlus y +
          ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ * (y i * B.X k y i) *
            B.evolvedRho f₀ t y) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf_eq, coordPartial_div_gaussianRefDensity B.TPlus_ne_zero hρ_diff i y]
      have hTp : (B.TPlus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TPlus_ne_zero
      have hg : gaussianRefDensity ι B.TPlus y ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
      field_simp [hTp, hg]
    rw [hsplit, Finset.sum_add_distrib]
    have hzero : ∑ i : ι, ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ *
        (y i * B.X k y i) * B.evolvedRho f₀ t y = 0 := by
      have hfac : (∑ i : ι, ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ *
            (y i * B.X k y i) * B.evolvedRho f₀ t y) =
          (((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ * B.evolvedRho f₀ t y) *
            ∑ i : ι, y i * B.X k y i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, B.sum_mul_X_eq_zero k y, mul_zero]
    rw [hzero, add_zero]
  have hrew : (fun y ↦
      (vecFieldAct (B.X k) (B.evolvedDensity f₀ t) y) ^ 2 / B.evolvedDensity f₀ t y *
        (ENNReal.ofReal (gaussianRefDensity ι B.TPlus y)).toReal) =
      fun y ↦ (vecFieldAct (B.X k) (B.evolvedRho f₀ t) y) ^ 2 / B.evolvedRho f₀ t y :=
    funext fun y ↦ by
      rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), hvf_eq y,
        congrFun hf_eq y]
      have hg : gaussianRefDensity ι B.TPlus y ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
      have hρ : B.evolvedRho f₀ t y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ ht.le y).ne'
      field_simp [hg, hρ]
  rw [hrew]
  exact B.integrable_sq_vecFieldAct_X_evolvedRho_div hA₀ hX hf₀ ht k

end GaussianReferenceFisher

end ProbabilityTheory
