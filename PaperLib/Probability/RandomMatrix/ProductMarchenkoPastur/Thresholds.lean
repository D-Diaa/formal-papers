module

public import PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur.Density
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur.Stieltjes

/-!
# Closed-Form Product Marchenko–Pastur Spike Thresholds and Bulk-Edge Factorization

Closed-form formulas for the second-stage Silverstein threshold `τ(γ, σ²)`
(`PaperLib.ProbabilityTheory.productMPTau`), the first-stage singular-value spike threshold
`λ*(γ, σ²)` (`PaperLib.ProbabilityTheory.productMPSpikeThreshold`), exact Silverstein threshold
integrals and spike transfer evaluations, and the bulk-edge factorization
`b(γ, σ²) = ψ_{γ, δ_{σ⁴}}((λ*)²) / λ*`. All results are proved under standard Lean axioms.

## Main declarations

- `productMPTau`, `productMPSpikeThreshold` (with `_def`, zero-scale, and scaling lemmas).
- `productMPTau_eq_sq_div_eight`, `productMPTau_quadratic`,
  `marchenkoPasturUpperEdge_lt_productMPTau`, `eq_productMPTau_of_quadratic`,
  `productMPTau_unique`.
- `silversteinThresholdIntegral_mp_productMPTau_one`,
  `silversteinThresholdIntegral_mp_productMPTau`, `mul_integral_sq_div_sub_productMPTau`,
  `silversteinSpikeThreshold_mp_eq_productMPTau`.
- `silversteinSpikeThreshold_dirac_lt_sq_spikeThreshold`,
  `silversteinPsi_dirac_productMPSpikeThreshold`, `generalizedMPBulkEdge_mp_eq_sq_upperEdge`,
  `productMPUpperEdge_eq_psi_div_threshold`, `silversteinPsi_mp_productMPTau`,
  `productMPSpikeThreshold_lt_iff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

private lemma isCompactNonnegProbMeasure_mp {γ : ℝ} (hγ : 0 < γ) :
    IsCompactNonnegProbMeasure (marchenkoPasturMeasure γ) := by
  have h1 : generalizedMarchenkoPasturMeasure γ (Measure.dirac 1) =
      marchenkoPasturMeasure γ := by
    rw [generalizedMarchenkoPasturMeasure_dirac hγ zero_le_one]; simp
  rw [← h1]
  exact isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
    (isCompactNonnegProbMeasure_dirac zero_le_one)

/-! ### Part 4: Closed-form second-stage threshold `τ` and spike threshold `λ*` -/

section Thresholds

/-- Closed-form second-stage Silverstein threshold
`τ(γ, σ²) = (σ²)² · (4 + 5 γ + 3 √(γ (γ + 8))) / 4`. -/
noncomputable def productMPTau (γ σSq : ℝ) : ℝ :=
  σSq ^ 2 * ((4 + 5 * γ + 3 * Real.sqrt (γ * (γ + 8))) / 4)

/-- Definitional formula for `productMPTau`. -/
theorem productMPTau_def (γ σSq : ℝ) :
    productMPTau γ σSq = σSq ^ 2 * ((4 + 5 * γ + 3 * Real.sqrt (γ * (γ + 8))) / 4) := (rfl)

/-- Closed-form singular-value spike threshold
`λ*(γ, σ²) = σ² √((2 + γ + √(γ (γ + 8))) / 2)`. -/
noncomputable def productMPSpikeThreshold (γ σSq : ℝ) : ℝ :=
  σSq * Real.sqrt ((2 + γ + Real.sqrt (γ * (γ + 8))) / 2)

/-- Definitional formula for `productMPSpikeThreshold`. -/
theorem productMPSpikeThreshold_def (γ σSq : ℝ) :
    productMPSpikeThreshold γ σSq =
      σSq * Real.sqrt ((2 + γ + Real.sqrt (γ * (γ + 8))) / 2) := (rfl)

/-- `productMPTau γ 0 = 0`. -/
@[simp] theorem productMPTau_zero_right (γ : ℝ) : productMPTau γ 0 = 0 := by
  rw [productMPTau_def]; simp

/-- `productMPSpikeThreshold γ 0 = 0`. -/
@[simp] theorem productMPSpikeThreshold_zero_right (γ : ℝ) : productMPSpikeThreshold γ 0 = 0 := by
  rw [productMPSpikeThreshold_def]; simp

/-- Scaling of `productMPTau` in `σSq`. -/
theorem productMPTau_scale (γ σSq : ℝ) : productMPTau γ σSq = σSq ^ 2 * productMPTau γ 1 := by
  rw [productMPTau_def, productMPTau_def]; ring

/-- Scaling of `productMPSpikeThreshold` in `σSq`. -/
theorem productMPSpikeThreshold_scale (γ σSq : ℝ) :
    productMPSpikeThreshold γ σSq = σSq * productMPSpikeThreshold γ 1 := by
  rw [productMPSpikeThreshold_def, productMPSpikeThreshold_def]; ring

/-- Alternative squared-sum form `τ(γ, σ²) = (3 √γ + √(γ + 8))² / 8 · (σ²)²` for `0 ≤ γ`. -/
theorem productMPTau_eq_sq_div_eight {γ : ℝ} (hγ : 0 ≤ γ) (σSq : ℝ) :
    productMPTau γ σSq = (3 * Real.sqrt γ + Real.sqrt (γ + 8)) ^ 2 / 8 * σSq ^ 2 := by
  rw [productMPTau_def]
  have hprod : Real.sqrt γ * Real.sqrt (γ + 8) = Real.sqrt (γ * (γ + 8)) := by
    rw [← Real.sqrt_mul hγ]
  linear_combination (σSq ^ 2 / 8) * (-9 * Real.sq_sqrt hγ -
    Real.sq_sqrt (by linarith : 0 ≤ γ + 8) - 6 * hprod)

/-- Quadratic equation satisfied by `τ = productMPTau γ σSq` (RHS is `0`, not `1`):
`2 τ² - (4 + 5 γ) (σ²)² τ + 2 (1 - γ)² (σ²)⁴ = 0` for `0 ≤ γ`. -/
theorem productMPTau_quadratic {γ : ℝ} (hγ : 0 ≤ γ) (σSq : ℝ) :
    2 * productMPTau γ σSq ^ 2 - (4 + 5 * γ) * σSq ^ 2 * productMPTau γ σSq +
      2 * (1 - γ) ^ 2 * σSq ^ 4 = 0 := by
  rw [productMPTau_def]
  linear_combination (9 * σSq ^ 4 / 8) * Real.sq_sqrt (by positivity : 0 ≤ γ * (γ + 8))

/-- Strict separation above the Stage-1 Marchenko–Pastur upper edge. -/
theorem marchenkoPasturUpperEdge_lt_productMPTau {γ : ℝ} (hγ : 0 < γ) :
    marchenkoPasturUpperEdge γ < productMPTau γ 1 := by
  rw [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le, productMPTau_def, one_pow, one_mul]
  have : (8 * Real.sqrt γ) ^ 2 < (3 * Real.sqrt (γ * (γ + 8))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [Real.sqrt_nonneg γ, Real.sqrt_nonneg (γ * (γ + 8))]

/-- Exact Stage-2 threshold integral identity for unit scale `σSq = 1`. -/
theorem silversteinThresholdIntegral_mp_productMPTau_one {γ : ℝ} (hγ : 0 < γ) :
    silversteinThresholdIntegral γ (marchenkoPasturMeasure γ) (productMPTau γ 1) = 1 := by
  set τ := productMPTau γ 1
  have hτ_gt : marchenkoPasturUpperEdge γ < τ := marchenkoPasturUpperEdge_lt_productMPTau hγ
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  have hderiv_eq : ∫ t, (t - τ)⁻¹ ^ 2 ∂marchenkoPasturMeasure γ =
      -(marchenkoPasturStieltjes γ τ * (1 + γ * marchenkoPasturStieltjes γ τ)) /
        Real.sqrt ((τ - marchenkoPasturLowerEdge γ) * (τ - marchenkoPasturUpperEdge γ)) :=
    (hasDerivAt_marchenkoPasturStieltjes_integral hγ.le hτ_gt).unique
      (hasDerivAt_marchenkoPasturStieltjes hγ.le hτ_gt)
  have hint1 := integrable_sub_inv_marchenkoPasturMeasure hτ_gt
  have hint2 : Integrable (fun t : ℝ ↦ (t - τ)⁻¹ ^ 2) (marchenkoPasturMeasure γ) := by
    have hMP_cnp := isCompactNonnegProbMeasure_mp hγ
    have hu_le : upperSupportEdge (marchenkoPasturMeasure γ) ≤ marchenkoPasturUpperEdge γ := by
      rw [upperSupportEdge_def]
      exact csSup_le hMP_cnp.support_nonempty fun t ht ↦
        (support_marchenkoPasturMeasure_subset γ ht).2
    exact hMP_cnp.integrable_of_continuousOn <| (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun t ht ↦
        sub_ne_zero.mpr (ht.2.trans_lt (hu_le.trans_lt hτ_gt)).ne).pow 2
  have hsplit : ∫ t : ℝ, (t / (t - τ)) ^ 2 ∂marchenkoPasturMeasure γ =
      1 + 2 * τ * marchenkoPasturStieltjes γ τ +
        τ ^ 2 * ∫ t : ℝ, (t - τ)⁻¹ ^ 2 ∂marchenkoPasturMeasure γ := by
    rw [integral_congr_ae (show (fun t : ℝ ↦ (t / (t - τ)) ^ 2) =ᵐ[marchenkoPasturMeasure γ]
        fun t : ℝ ↦ (1 + 2 * τ * (t - τ)⁻¹) + τ ^ 2 * (t - τ)⁻¹ ^ 2 by
        filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with t ht
        field_simp [sub_ne_zero.mpr (ht.2.trans_lt hτ_gt).ne]; ring),
      integral_add (f := fun t ↦ 1 + 2 * τ * (t - τ)⁻¹) (g := fun t ↦ τ ^ 2 * (t - τ)⁻¹ ^ 2)
        ((integrable_const (1 : ℝ)).add (hint1.const_mul _)) (hint2.const_mul _),
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ 2 * τ * (t - τ)⁻¹)
        (integrable_const _) (hint1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_sub_inv_marchenkoPasturMeasure hγ.le hτ_gt]
  set R := Real.sqrt ((τ - marchenkoPasturLowerEdge γ) * (τ - marchenkoPasturUpperEdge γ))
  have hrad_pos : 0 < (τ - marchenkoPasturLowerEdge γ) * (τ - marchenkoPasturUpperEdge γ) :=
    mul_pos (sub_pos.mpr ((marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ).trans_lt hτ_gt))
      (sub_pos.mpr hτ_gt)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR2 : R ^ 2 = (τ + γ - 1) ^ 2 - 4 * γ * τ := by
    rw [show R ^ 2 = _ from Real.sq_sqrt hrad_pos.le,
      sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ.le]
  set m := marchenkoPasturStieltjes γ τ
  have hm_rel := two_mul_mul_marchenkoPasturStieltjes_add hγ hτ_gt.le
  set A : ℝ := R * (τ - (γ - 1) / 2)
  set B : ℝ := τ ^ 2 - 3 / 2 * (γ + 1) * τ + (γ - 1) ^ 2 / 2
  have hA_pos : 0 < A := mul_pos hR_pos (sub_pos.mpr <| by
    have := marchenkoPasturUpperEdge_eq_of_nonneg hγ.le; nlinarith [Real.sqrt_nonneg γ])
  have hB_pos : 0 < B := by
    set r := Real.sqrt (γ * (γ + 8)); have hr2 := Real.sq_sqrt (by positivity : 0 ≤ γ * (γ + 8))
    rw [show B = (6 * γ ^ 2 + 21 * γ + 6 * γ * r + 3 * r) / 8 by
      dsimp only [B]; rw [show τ = (4 + 5 * γ + 3 * r) / 4 by simp [τ, productMPTau_def, r]]
      linear_combination (9 / 16 : ℝ) * hr2]
    nlinarith [Real.sqrt_nonneg (γ * (γ + 8))]
  have hAB : A = B := by
    have hquad : 2 * τ ^ 2 - (4 + 5 * γ) * τ + 2 * (1 - γ) ^ 2 = 0 := by
      simpa using productMPTau_quadratic hγ.le 1
    have hAB_sq : A ^ 2 = B ^ 2 := by
      dsimp only [A, B]; rw [mul_pow, hR2]; linear_combination τ * hquad
    nlinarith
  rw [silversteinThresholdIntegral_def, hsplit, hderiv_eq]
  change γ * (1 + 2 * τ * m + τ ^ 2 * (-(m * (1 + γ * m)) / R)) = 1
  have hclear : (γ * (1 + 2 * τ * m + τ ^ 2 * (-(m * (1 + γ * m)) / R)) - 1) * (4 * γ * R) = 0 := by
    rw [show (γ * (1 + 2 * τ * m + τ ^ 2 * (-(m * (1 + γ * m)) / R)) - 1) * (4 * γ * R) =
        4 * γ * R * (γ - 1 + 2 * γ * τ * m) -
          (2 * γ * τ * m) * (2 * γ * τ + γ * (2 * γ * τ * m)) by field_simp [hR_pos.ne']; ring,
      show 4 * γ * R * (γ - 1 + 2 * γ * τ * m) -
          (2 * γ * τ * m) * (2 * γ * τ + γ * (2 * γ * τ * m)) =
        γ * (4 * R * (R - τ) - (R - (τ + γ - 1)) * (R + (τ - γ + 1))) by
        linear_combination (4 * γ * R - 2 * γ * τ - γ * (2 * γ * τ * m) -
          γ * (R - (τ + γ - 1))) * hm_rel,
      show 4 * R * (R - τ) - (R - (τ + γ - 1)) * (R + (τ - γ + 1)) = 0 by
        dsimp only [A, B] at hAB; linear_combination 3 * hR2 - 4 * hAB, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hclear).resolve_right (by positivity))

/-- Exact Stage-2 threshold integral identity for general `0 < σSq`. -/
theorem silversteinThresholdIntegral_mp_productMPTau {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    silversteinThresholdIntegral γ
      (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2)))
      (productMPTau γ σSq) = 1 := by
  have hσ2 := sq_pos_of_pos hσ
  rw [generalizedMarchenkoPasturMeasure_dirac hγ hσ2.le,
    silversteinThresholdIntegral_def,
    integral_map (by fun_prop) (by fun_prop : Measurable _).aestronglyMeasurable,
    show (∫ x : ℝ, (σSq ^ 2 * x / (σSq ^ 2 * x - productMPTau γ σSq)) ^ 2
        ∂marchenkoPasturMeasure γ) =
      ∫ x : ℝ, (x / (x - productMPTau γ 1)) ^ 2 ∂marchenkoPasturMeasure γ from
      integral_congr_ae <| ae_of_all _ fun x ↦ by
        dsimp only; rw [productMPTau_scale γ σSq, ← mul_sub, mul_div_mul_left _ _ hσ2.ne'],
    ← silversteinThresholdIntegral_def]
  exact silversteinThresholdIntegral_mp_productMPTau_one hγ

/-- Explicit Bochner-integral form of the Stage-2 threshold identity. -/
theorem mul_integral_sq_div_sub_productMPTau {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    γ * (∫ t : ℝ, (t / (t - productMPTau γ σSq)) ^ 2
        ∂generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) = 1 := by
  rw [← silversteinThresholdIntegral_def]; exact silversteinThresholdIntegral_mp_productMPTau hγ hσ

/-- **Closed-form second-stage Silverstein spike threshold**:
`silversteinSpikeThreshold γ F_{γ, δ_{σ⁴}} = productMPTau γ σSq`. -/
theorem silversteinSpikeThreshold_mp_eq_productMPTau {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    silversteinSpikeThreshold γ
        (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) =
      productMPTau γ σSq := by
  have hσ2 := sq_pos_of_pos hσ
  set H := generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))
  have hH := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
    (isCompactNonnegProbMeasure_dirac (sq_nonneg σSq))
  have hu : upperSupportEdge H = σSq ^ 2 * marchenkoPasturUpperEdge γ := by
    rw [upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge
        (isCompactNonnegProbMeasure_dirac (sq_nonneg σSq)) hγ,
      generalizedMPBulkEdge_dirac hγ.le (sq_nonneg σSq)]
  have hu_pos : 0 < upperSupportEdge H := by
    rw [hu]; exact mul_pos hσ2 (marchenkoPasturUpperEdge_pos _)
  have hτ_gt : upperSupportEdge H < productMPTau γ σSq := by
    rw [hu, productMPTau_scale]
    exact mul_lt_mul_of_pos_left (marchenkoPasturUpperEdge_lt_productMPTau hγ) hσ2
  have hJ_eq := silversteinThresholdIntegral_mp_productMPTau hγ hσ
  refine le_antisymm ?_ ?_
  · rw [silversteinSpikeThreshold_def]
    exact csInf_le ⟨upperSupportEdge H, fun _ hx ↦ hx.1.le⟩ ⟨hτ_gt, hJ_eq.le⟩
  · rw [silversteinSpikeThreshold_def]
    refine le_csInf ⟨productMPTau γ σSq, hτ_gt, hJ_eq.le⟩ fun x ⟨hx_gt, hx_J⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    linarith [strictAntiOn_silversteinThresholdIntegral hH hu_pos hγ hx_gt hτ_gt hlt]

/-- Stage-1 Dirac spike threshold lies strictly below `(λ*(γ, σ²))²`. -/
theorem silversteinSpikeThreshold_dirac_lt_sq_spikeThreshold {γ σSq : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) :
    silversteinSpikeThreshold γ (Measure.dirac (σSq ^ 2)) <
      productMPSpikeThreshold γ σSq ^ 2 := by
  have hσ2 := sq_pos_of_pos hσ
  rw [silversteinSpikeThreshold_dirac hγ.le hσ2.le, productMPSpikeThreshold_def, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (2 + γ + Real.sqrt (γ * (γ + 8))) / 2)]
  refine mul_lt_mul_of_pos_left ?_ hσ2
  have : (2 * Real.sqrt γ) ^ 2 < (γ + Real.sqrt (γ * (γ + 8))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ γ * (γ + 8)),
      show 0 ≤ γ * Real.sqrt (γ * (γ + 8)) by positivity]
  nlinarith [Real.sqrt_nonneg γ, Real.sqrt_nonneg (γ * (γ + 8))]

/-- **Exact Stage-1 spike transfer identity**: `ψ_{γ, δ_{σ⁴}}((λ*(γ, σ²))²) = τ(γ, σ²)`. -/
theorem silversteinPsi_dirac_productMPSpikeThreshold {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    silversteinPsi γ (Measure.dirac (σSq ^ 2)) (productMPSpikeThreshold γ σSq ^ 2) =
      productMPTau γ σSq := by
  have hσ2 := sq_pos_of_pos hσ; set r := Real.sqrt (γ * (γ + 8))
  have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
  rw [silversteinPsi_dirac, show productMPSpikeThreshold γ σSq ^ 2 = σSq ^ 2 * ((2 + γ + r) / 2) by
      rw [productMPSpikeThreshold_def, mul_pow, Real.sq_sqrt (by positivity)],
    productMPTau_def, show Real.sqrt (γ * (γ + 8)) = r from rfl,
    show σSq ^ 2 * ((2 + γ + r) / 2) - σSq ^ 2 = σSq ^ 2 * ((γ + r) / 2) by ring,
    show γ * σSq ^ 2 / (σSq ^ 2 * ((γ + r) / 2)) = (σSq ^ 2 * γ) / (σSq ^ 2 * ((γ + r) / 2)) by
      ring,
    mul_div_mul_left _ _ hσ2.ne']
  have hγr : 0 < γ + r := by linarith [Real.sqrt_nonneg (γ * (γ + 8))]
  field_simp [hγr.ne']; linear_combination -2 * hr2

/-- **Closed-form Stage-2 bulk edge**: `generalizedMPBulkEdge γ F_{γ, δ_{σ⁴}} = β(γ, σ²)`. -/
theorem generalizedMPBulkEdge_mp_eq_sq_upperEdge {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    generalizedMPBulkEdge γ
        (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) =
      productMPSqUpperEdge γ σSq := by
  have hH := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
    (isCompactNonnegProbMeasure_dirac (sq_nonneg σSq))
  rw [← upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hH hγ,
    ← productMPSqMeasure_def]
  exact upperSupportEdge_productMPSqMeasure hγ hσ

/-- **Singular-value upper bulk edge factorization**:
`b(γ, σ²) = ψ_{γ, δ_{σ⁴}}((λ*(γ, σ²))²) / λ*(γ, σ²)`. -/
theorem productMPUpperEdge_eq_psi_div_threshold {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPUpperEdge γ σSq =
      silversteinPsi γ (Measure.dirac (σSq ^ 2)) (productMPSpikeThreshold γ σSq ^ 2) /
        productMPSpikeThreshold γ σSq := by
  rw [silversteinPsi_dirac_productMPSpikeThreshold hγ hσ]
  set r := Real.sqrt (γ * (γ + 8))
  have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
  have h2γr : 0 < (2 + γ + r) / 2 := by linarith [Real.sqrt_nonneg (γ * (γ + 8))]
  rw [productMPUpperEdge_def, productMPSpikeThreshold_def, productMPTau_def,
    show Real.sqrt (γ * (γ + 8)) = r from rfl,
    eq_div_iff (mul_pos hσ (Real.sqrt_pos.mpr h2γr)).ne']
  calc σSq * Real.sqrt ((2 + γ + r) / 2) * ((4 - γ + r) / 4) *
        (σSq * Real.sqrt ((2 + γ + r) / 2))
      = σSq ^ 2 * (Real.sqrt ((2 + γ + r) / 2) * Real.sqrt ((2 + γ + r) / 2)) *
          ((4 - γ + r) / 4) := by ring
    _ = σSq ^ 2 * ((2 + γ + r) / 2) * ((4 - γ + r) / 4) := by rw [Real.mul_self_sqrt h2γr.le]
    _ = σSq ^ 2 * ((4 + 5 * γ + 3 * r) / 4) := by linear_combination (σSq ^ 2 / 8) * hr2

/-- **Stage-2 spike transfer evaluated at `τ`**: `ψ_{γ, F_{γ, δ_{σ⁴}}}(τ) = β(γ, σ²)`. -/
theorem silversteinPsi_mp_productMPTau {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    silversteinPsi γ
        (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2)))
        (productMPTau γ σSq) =
      productMPSqUpperEdge γ σSq := by
  have hself := silversteinPsi_generalizedMarchenkoPasturMeasure_self
    (isCompactNonnegProbMeasure_dirac (sq_nonneg σSq)) hγ
    (silversteinSpikeThreshold_dirac_lt_sq_spikeThreshold hγ hσ)
  have hb := productMPUpperEdge_eq_psi_div_threshold hγ hσ
  rw [silversteinPsi_dirac_productMPSpikeThreshold hγ hσ] at hself hb
  rw [hself, ← productMPUpperEdge_sq hγ.le σSq, hb, div_pow]

/-- Any root strictly above `σSq ^ 2 * marchenkoPasturUpperEdge γ` of the Stage-2 quadratic
`2 τ² - (4 + 5 γ) (σ²)² τ + 2 (1 - γ)² (σ²)⁴ = 0` equals `productMPTau γ σSq`. -/
theorem eq_productMPTau_of_quadratic {γ σSq τ : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq)
    (hgt : σSq ^ 2 * marchenkoPasturUpperEdge γ < τ)
    (hquad : 2 * τ ^ 2 - (4 + 5 * γ) * σSq ^ 2 * τ + 2 * (1 - γ) ^ 2 * σSq ^ 4 = 0) :
    τ = productMPTau γ σSq := by
  have hσ2 : 0 < σSq ^ 2 := sq_pos_of_pos hσ
  set r := Real.sqrt (γ * (γ + 8))
  have hr2 : r ^ 2 = γ * (γ + 8) := Real.sq_sqrt (by positivity)
  have hfac : (τ - productMPTau γ σSq) *
      (τ - σSq ^ 2 * ((4 + 5 * γ - 3 * r) / 4)) = 0 := by
    rw [productMPTau_def, show Real.sqrt (γ * (γ + 8)) = r from rfl]
    linear_combination hquad / 2 - (9 * σSq ^ 4 / 16) * hr2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hτ_eq : τ = σSq ^ 2 * ((4 + 5 * γ - 3 * r) / 4) := sub_eq_zero.mp h2
    rw [hτ_eq, marchenkoPasturUpperEdge_eq_of_nonneg hγ.le] at hgt
    have hlt := lt_of_mul_lt_mul_left hgt hσ2.le
    have hγr : γ < r := by
      have : γ ^ 2 < r ^ 2 := by rw [hr2]; nlinarith
      nlinarith [Real.sqrt_nonneg (γ * (γ + 8))]
    linarith [Real.sqrt_nonneg γ]

/-- `productMPTau γ σSq` is the unique root strictly exceeding
`σSq ^ 2 * marchenkoPasturUpperEdge γ` of
`2 τ² - (4 + 5 γ) (σ²)² τ + 2 (1 - γ)² (σ²)⁴ = 0`. -/
theorem productMPTau_unique {γ σSq τ : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    (σSq ^ 2 * marchenkoPasturUpperEdge γ < τ ∧
      2 * τ ^ 2 - (4 + 5 * γ) * σSq ^ 2 * τ + 2 * (1 - γ) ^ 2 * σSq ^ 4 = 0) ↔
      τ = productMPTau γ σSq := by
  refine ⟨fun ⟨hgt, hquad⟩ ↦ eq_productMPTau_of_quadratic hγ hσ hgt hquad, ?_⟩
  rintro rfl
  exact ⟨by rw [productMPTau_scale]
            exact mul_lt_mul_of_pos_left (marchenkoPasturUpperEdge_lt_productMPTau hγ)
              (sq_pos_of_pos hσ),
    productMPTau_quadratic hγ.le σSq⟩

/-- Doubly supercritical characterization of `productMPSpikeThreshold`: for `0 < γ`, `0 < σSq`,
and `0 < α`, `α` is doubly supercritical for the two-stage iteration if and only if
`productMPSpikeThreshold γ σSq < α`. -/
theorem productMPSpikeThreshold_lt_iff {γ σSq α : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) (hα : 0 < α) :
    (silversteinSpikeThreshold γ (Measure.dirac (σSq ^ 2)) < α ^ 2 ∧
      silversteinSpikeThreshold γ
          (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) <
        silversteinPsi γ (Measure.dirac (σSq ^ 2)) (α ^ 2)) ↔
      productMPSpikeThreshold γ σSq < α := by
  have hH₂ := isCompactNonnegProbMeasure_dirac (sq_nonneg σSq)
  have hlam_pos : 0 < productMPSpikeThreshold γ σSq := by
    rw [productMPSpikeThreshold_def]
    exact mul_pos hσ (Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg (γ * (γ + 8))]))
  have h1_lam := silversteinSpikeThreshold_dirac_lt_sq_spikeThreshold hγ hσ
  rw [silversteinSpikeThreshold_mp_eq_productMPTau hγ hσ,
    ← silversteinPsi_dirac_productMPSpikeThreshold hγ hσ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    have hsq_le : α ^ 2 ≤ productMPSpikeThreshold γ σSq ^ 2 := pow_le_pow_left₀ hα.le hle 2
    rcases hsq_le.eq_or_lt with heq | hsq_lt
    · rw [heq] at h2; exact lt_irrefl _ h2
    · exact not_lt_of_ge (strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₂ hγ.le h1 h1_lam
        hsq_lt).le h2
  · have hsq_gt : productMPSpikeThreshold γ σSq ^ 2 < α ^ 2 :=
      pow_lt_pow_left₀ hlt hlam_pos.le two_ne_zero
    exact ⟨h1_lam.trans hsq_gt,
      strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₂ hγ.le h1_lam (h1_lam.trans hsq_gt) hsq_gt⟩

end Thresholds

/-! ### Sharpness witness -/

section Witnesses

/-- Sharpness witness for the homogeneous quadratic equation of `τ = productMPTau γ σSq`:
at `(γ, σ²) = (1, 1)`, `2 τ² - (4 + 5 γ) σ⁴ τ + 2(1 - γ)² σ⁸ = 0 ≠ 1`. -/
theorem productMPTau_quadratic_one_one_ne_one :
    2 * productMPTau 1 1 ^ 2 - (4 + 5 * (1 : ℝ)) * 1 ^ 2 * productMPTau 1 1 +
      2 * (1 - (1 : ℝ)) ^ 2 * 1 ^ 4 ≠ 1 := by
  rw [productMPTau_quadratic zero_le_one 1]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
