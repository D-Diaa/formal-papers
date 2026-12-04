module

public import PaperLib.Probability.ParabolicSPDE.ShigaQuadVar
public import PaperLib.Probability.ParabolicSPDE.ShigaWiener

/-!
# Assembly of Shiga's Tempered 1D Parabolic SPDE Weak Solution

This module combines the Prokhorov limit probability measure `P` on `ShigaPathSpace`
(`ShigaTightness`), the cylindrical pre-Brownian limit coordinates `(shigaLimBeta, shigaLimW)`
(`ShigaLimit`), the nonnegative jointly continuous tempered field `shigaLimU` (`ShigaField`),
the limit martingale, cross-variation, and quadratic-variation identities (`ShigaIto`,
`ShigaQuadVar`), and the cylindrical Wiener integral construction (`ShigaWiener`) to assemble a
complete weak solution to Shiga's non-Lipschitz tempered 1D parabolic SPDE.

## Main declarations

* `ProbabilityTheory.Shiga.continuous_tsum_sq_shigaLimPhi2_of_mem_globalGood`: time continuity of
  the squared `ℓ²`-norm `r ↦ ∑' k, (shigaLimPhi2 u₀ h φ r z k) ^ 2` on `shigaGlobalGood u₀`.
* `ProbabilityTheory.Shiga.dom_shigaLimPhi1`, `dom_shigaLimPhi2`: local `L²(P)` domination of
  the two cylindrical integrand channels `shigaLimPhi1` and `shigaLimPhi2`.
* `ProbabilityTheory.Shiga.exists_shigaWienerPair_for_test`: construction of cylindrical Wiener
  integrals `I₁, I₂` and `L²`-identification `shigaLimMart u₀ φ t =ᵐ[P] I₁ t + I₂ t` for any
  test function `φ ∈ C_c^\infty(ℝ)`.
* `ProbabilityTheory.Shiga.shiga_tempered_spde_weak_existence_core`: complete (Lean with standard
  axioms) existence
  theorem producing a nontrivial filtered probability space carrying a weak solution to Shiga's
  tempered 1D parabolic SPDE.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.Probability.ParabolicSPDE ProbabilityTheory Real Set
  TauCeti Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Continuity and `L²(P)` Domination of Limit Integrand Channels -/

section IntegrandRegularity

/-- Time continuity of the squared `ℓ²`-norm `r ↦ ∑' k, (shigaLimPhi2 u₀ h φ r z k) ^ 2` for every
path `z ∈ shigaGlobalGood u₀`. -/
lemma continuous_tsum_sq_shigaLimPhi2_of_mem_globalGood
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Continuous (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  have hφ_abs_int : Integrable (fun x : ℝ ↦ |φ x|) volume :=
    hφ.abs.integrable_of_hasCompactSupport hsupp.abs
  have hcs (k : ℕ) : (∫ x : ℝ, |h k x| * |φ x|) ^ 2 ≤
      (∫ x : ℝ, (h k x) ^ 2 * |φ x|) * (∫ x : ℝ, |φ x|) := by
    let f1 : ℝ → ℝ := fun x ↦ |h k x| * √|φ x|
    let f2 : ℝ → ℝ := fun x ↦ √|φ x|
    have hf2 : MemLp f2 2 volume := by
      have hc : Continuous f2 := Real.continuous_sqrt.comp hφ.abs
      have hs : HasCompactSupport f2 := hsupp.abs.comp_left Real.sqrt_zero
      exact hc.memLp_of_hasCompactSupport hs
    have hf1 : MemLp f1 2 volume := by
      refine (hf2.const_mul (√(max M_h 0))).mono'
        (((continuous_abs.measurable.comp (hh_meas k)).aestronglyMeasurable).mul
          hf2.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hh_bdd k x) (Real.sqrt_nonneg _)
    have h1 := sq_integral_mul_le_sq hf1 hf2
    have heq1 : (fun x ↦ f1 x * f2 x) = fun x ↦ |h k x| * |φ x| := by
      ext x; dsimp only [f1, f2]; rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have heq2 : (fun x ↦ (f1 x) ^ 2) = fun x ↦ (h k x) ^ 2 * |φ x| := by
      ext x; dsimp only [f1]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    have heq3 : (fun x ↦ (f2 x) ^ 2) = fun x ↦ |φ x| := by
      ext x; dsimp only [f2]; rw [Real.sq_sqrt (abs_nonneg _)]
    rw [heq1, heq2, heq3] at h1
    exact h1
  have hsq_int (k : ℕ) : Integrable (fun x : ℝ ↦ (h k x) ^ 2 * |φ x|) volume :=
    hφ_abs_int.bdd_mul ((hh_meas k).pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hh_bdd k x) 2).trans
          (le_of_eq (Real.sq_sqrt (le_max_right _ _))))
  have hu_int (s : ℝ≥0) (k : ℕ) :
      Integrable (fun x : ℝ ↦ shigaLimU u₀ s z x * h k x * φ x) volume := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))).exists_bound_of_continuousOn
      (continuous_shigaLimU_space hu₀_cont hu₀_tem s z).continuousOn
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ shigaLimU u₀ s z x * h k x * φ x) volume :=
      (((continuous_shigaLimU_space hu₀_cont hu₀_tem s z).aestronglyMeasurable.mul
        (hh_meas k).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    refine ((integrable_env_mul_test hh_meas hh_bdd hφ hsupp k).norm.const_mul (max B 0)).mono'
      hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
    by_cases hx : |x| ≤ (R : ℝ)
    · have hbx : |shigaLimU u₀ s z x| ≤ max B 0 := by
        have h1 := hB x (abs_le.1 hx)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hbx (abs_nonneg _)
    · rw [hφR x (lt_of_not_ge hx), mul_zero, abs_zero, mul_zero, mul_zero]
  have hdiff_tsum {r r₀ : ℝ≥0} {δ : ℝ} (hδ0 : 0 ≤ δ)
      (hclose : ∀ x : ℝ, |x| ≤ (R : ℝ) → |shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x| ≤ δ) :
      Summable (fun k : ℕ ↦ (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2) ∧
        ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 ≤
          max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2 := by
    have hmode_le (k : ℕ) :
        |shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k| ≤
          δ * ∫ x : ℝ, |h k x| * |φ x| := by
      rw [shigaLimPhi2_def, shigaLimPhi2_def, ← integral_sub (hu_int r k) (hu_int r₀ k)]
      have hrew : (fun x : ℝ ↦
          shigaLimU u₀ r z x * h k x * φ x - shigaLimU u₀ r₀ z x * h k x * φ x) =
          fun x : ℝ ↦ (shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x) * (h k x * φ x) := by
        ext x; ring
      rw [hrew]
      have hdom_int : Integrable (fun x : ℝ ↦ δ * (|h k x| * |φ x|)) volume := by
        rw [show (fun x : ℝ ↦ δ * (|h k x| * |φ x|)) = fun x : ℝ ↦ δ * |h k x * φ x| by
          ext x; rw [abs_mul]]
        exact (integrable_env_mul_test hh_meas hh_bdd hφ hsupp k).abs.const_mul δ
      have hlhs_int : Integrable
          (fun x : ℝ ↦ |(shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x) * (h k x * φ x)|) volume := by
        have hsub_int : Integrable (fun x : ℝ ↦
            shigaLimU u₀ r z x * h k x * φ x - shigaLimU u₀ r₀ z x * h k x * φ x) volume :=
          (hu_int r k).sub (hu_int r₀ k)
        rw [hrew] at hsub_int
        exact hsub_int.abs
      calc |∫ x : ℝ, (shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x) * (h k x * φ x)|
          ≤ ∫ x : ℝ, |(shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x) * (h k x * φ x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, δ * (|h k x| * |φ x|) := by
            refine integral_mono hlhs_int hdom_int fun x ↦ ?_
            rw [abs_mul, abs_mul]
            by_cases hx : |x| ≤ (R : ℝ)
            · exact mul_le_mul_of_nonneg_right (hclose x hx)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            · rw [hφR x (lt_of_not_ge hx), abs_zero, mul_zero, mul_zero, mul_zero]
        _ = δ * ∫ x : ℝ, |h k x| * |φ x| := integral_const_mul _ _
    have hsum_range (K : ℕ) :
        ∑ k ∈ range K, (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 ≤
          max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2 := by
      calc ∑ k ∈ range K, (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2
          ≤ ∑ k ∈ range K, (δ ^ 2 * ∫ x : ℝ, |φ x|) * ∫ x : ℝ, (h k x) ^ 2 * |φ x| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 ≤
                (δ * ∫ x : ℝ, |h k x| * |φ x|) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hmode_le k) 2
            rw [mul_pow] at h1
            calc (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2
                ≤ δ ^ 2 * (∫ x : ℝ, |h k x| * |φ x|) ^ 2 := h1
              _ ≤ δ ^ 2 * ((∫ x : ℝ, (h k x) ^ 2 * |φ x|) * ∫ x : ℝ, |φ x|) :=
                  mul_le_mul_of_nonneg_left (hcs k) (sq_nonneg δ)
              _ = (δ ^ 2 * ∫ x : ℝ, |φ x|) * ∫ x : ℝ, (h k x) ^ 2 * |φ x| := by ring
        _ = (δ ^ 2 * ∫ x : ℝ, |φ x|) *
              ∫ x : ℝ, (∑ k ∈ range K, (h k x) ^ 2) * |φ x| := by
            rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ ↦ hsq_int k]
            congr 1
            exact integral_congr_ae (.of_forall fun x ↦ (Finset.sum_mul ..).symm)
        _ ≤ (δ ^ 2 * ∫ x : ℝ, |φ x|) * ∫ x : ℝ, max M_h 0 * |φ x| := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (sq_nonneg δ) (integral_nonneg fun _ ↦ abs_nonneg _))
            have hsum_int : Integrable (fun x : ℝ ↦
                (∑ k ∈ range K, (h k x) ^ 2) * |φ x|) volume := by
              have heq : (fun x : ℝ ↦ (∑ k ∈ range K, (h k x) ^ 2) * |φ x|) =
                  fun x ↦ ∑ k ∈ range K, (h k x) ^ 2 * |φ x| := by
                ext x; exact Finset.sum_mul ..
              rw [heq]
              exact integrable_finsetSum _ fun k _ ↦ hsq_int k
            refine integral_mono hsum_int (hφ_abs_int.const_mul _) fun x ↦ ?_
            have hle : ∑ k ∈ range K, (h k x) ^ 2 ≤ max M_h 0 :=
              (((hh_summ x).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _).trans
                (hh_sum x)).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2 := by
            rw [integral_const_mul]; ring
    have hsum := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hsum_range⟩
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set T_box : ℕ := shigaSliceT (r₀ + 1)
  obtain ⟨M, _, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR T_box
  set C_bd : ℝ := max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * (M + shigaBoxDom T_box R z) ^ 2
  have hC_bd0 : 0 ≤ C_bd := by
    refine mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _)
  have htsum_bd {r : ℝ≥0} (hr : r ≤ r₀ + 1) :
      ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ≤ C_bd := by
    have hr_le : (r : ℝ) ≤ ((T_box + 1 : ℕ) : ℝ) :=
      (NNReal.coe_le_coe.2 hr).trans (le_shigaSliceT_add_one (r₀ + 1))
    have hrew : ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 =
        ∑' k : ℕ, (shigaBoxModeH T_box R u₀ h φ k r z) ^ 2 :=
      tsum_congr fun k ↦ by
        rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp hφR hr_le k hz]
    rw [hrew]
    exact (summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
      hφ hsupp hφR hr_le z).tsum_le_of_sum_range_le fun K ↦ hM z hr_le K
  set η : ℝ := ε / (4 * (C_bd + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  set K_c : ℝ := (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2) + 1
  have hKc : 0 < K_c := by
    have h1 : 0 ≤ (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    linarith
  set δ : ℝ := √(ε / (4 * K_c))
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hε (by linarith))
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r₀ + 1)).prod
    (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))) |>.uniformContinuousOn_of_continuous
      (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz).continuousOn
  obtain ⟨ρ₀, hρ₀, hρ₀_bd⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  refine ⟨min 1 ρ₀, lt_min zero_lt_one hρ₀, fun r hr_dist ↦ ?_⟩
  have hr_lt1 : dist r r₀ < 1 := lt_of_lt_of_le hr_dist (min_le_left _ _)
  have hr_ltρ : dist r r₀ < ρ₀ := lt_of_lt_of_le hr_dist (min_le_right _ _)
  have hr_le : r ≤ r₀ + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    have h1 : |(r : ℝ) - (r₀ : ℝ)| < 1 := by simpa [NNReal.dist_eq, Real.dist_eq] using hr_lt1
    linarith [(abs_lt.1 h1).2]
  have hclose : ∀ x : ℝ, |x| ≤ (R : ℝ) → |shigaLimU u₀ r z x - shigaLimU u₀ r₀ z x| ≤ δ := by
    intro x hx
    have hmem1 : (r, x) ∈ Set.Icc (0 : ℝ≥0) (r₀ + 1) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ) :=
      ⟨⟨zero_le, hr_le⟩, abs_le.1 hx⟩
    have hmem2 : (r₀, x) ∈ Set.Icc (0 : ℝ≥0) (r₀ + 1) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ) :=
      ⟨⟨zero_le, le_self_add⟩, abs_le.1 hx⟩
    have hdp : dist (r, x) (r₀, x) < ρ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hr_ltρ
    exact (by simpa [Real.dist_eq] using hρ₀_bd (r, x) hmem1 (r₀, x) hmem2 hdp : _ < δ).le
  obtain ⟨hdiff_sum, hdiff_le⟩ := hdiff_tsum hδ.le hclose
  have hs_r := summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp r hz
  have hs_r₀ := summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp r₀ hz
  have hpt_le (k : ℕ) :
      |(shigaLimPhi2 u₀ h φ r z k) ^ 2 - (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2| ≤
        (1 / (2 * η)) * (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 +
          η * ((shigaLimPhi2 u₀ h φ r z k) ^ 2 + (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2) := by
    set a := shigaLimPhi2 u₀ h φ r z k
    set b := shigaLimPhi2 u₀ h φ r₀ z k
    have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [hfac]
    have h1 := abs_mul_le_half_weighted_sq hη (a - b) (a + b)
    have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h3 : (η / 2) * (a + b) ^ 2 ≤ η * (a ^ 2 + b ^ 2) := by nlinarith
    linarith
  have hdom_sum : Summable (fun k : ℕ ↦
      (1 / (2 * η)) * (shigaLimPhi2 u₀ h φ r z k - shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 +
        η * ((shigaLimPhi2 u₀ h φ r z k) ^ 2 + (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2)) :=
    (hdiff_sum.mul_left _).add ((hs_r.add hs_r₀).mul_left _)
  have habs_sum : Summable (fun k : ℕ ↦
      ‖(shigaLimPhi2 u₀ h φ r z k) ^ 2 - (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact hpt_le k) hdom_sum
  rw [Real.dist_eq, ← hs_r.tsum_sub hs_r₀]
  have hnorm_tsum : |∑' k : ℕ, ((shigaLimPhi2 u₀ h φ r z k) ^ 2 -
      (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2)| ≤
      ∑' k : ℕ, |(shigaLimPhi2 u₀ h φ r z k) ^ 2 - (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_sum
  have habs_sum' : Summable (fun k : ℕ ↦
      |(shigaLimPhi2 u₀ h φ r z k) ^ 2 - (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2|) := by
    simpa only [Real.norm_eq_abs] using habs_sum
  have htsum_bound : ∑' k : ℕ, |(shigaLimPhi2 u₀ h φ r z k) ^ 2 -
      (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2| ≤
      (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2) + 2 * η * C_bd := by
    calc ∑' k : ℕ, |(shigaLimPhi2 u₀ h φ r z k) ^ 2 - (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2|
        ≤ ∑' k : ℕ, ((1 / (2 * η)) * (shigaLimPhi2 u₀ h φ r z k -
              shigaLimPhi2 u₀ h φ r₀ z k) ^ 2 +
            η * ((shigaLimPhi2 u₀ h φ r z k) ^ 2 + (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2)) :=
          habs_sum'.tsum_le_tsum hpt_le hdom_sum
      _ = (1 / (2 * η)) * (∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k -
              shigaLimPhi2 u₀ h φ r₀ z k) ^ 2) +
            η * ((∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2) +
              (∑' k : ℕ, (shigaLimPhi2 u₀ h φ r₀ z k) ^ 2)) := by
          rw [(hdiff_sum.mul_left _).tsum_add ((hs_r.add hs_r₀).mul_left _),
            tsum_mul_left, tsum_mul_left, hs_r.tsum_add hs_r₀]
      _ ≤ (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2) +
            η * (C_bd + C_bd) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
            (mul_le_mul_of_nonneg_left
              (add_le_add (htsum_bd hr_le) (htsum_bd le_self_add)) hη.le)
      _ = (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2) + 2 * η * C_bd := by ring
  have hterm1 : (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2) ≤ ε / 4 := by
    have hδ2 : δ ^ 2 = ε / (4 * K_c) := Real.sq_sqrt (div_pos hε (by linarith)).le
    have hle_Kc : (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2) ≤ K_c := by
      dsimp only [K_c]; linarith
    calc (1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * δ ^ 2)
        = ((1 / (2 * η)) * (max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2)) * δ ^ 2 := by ring
      _ ≤ K_c * δ ^ 2 := mul_le_mul_of_nonneg_right hle_Kc (sq_nonneg _)
      _ = K_c * (ε / (4 * K_c)) := by rw [hδ2]
      _ = ε / 4 := by field_simp [hKc.ne']
  have hterm2 : 2 * η * C_bd < ε / 2 := by
    have h1 : 2 * η * C_bd = (ε / 2) * (C_bd / (C_bd + 1)) := by
      dsimp only [η]; field_simp [show C_bd + 1 ≠ 0 by linarith]; ring
    rw [h1]
    have hfrac : C_bd / (C_bd + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  linarith

/-- Local `L²(P)` domination of the squared `ℓ²`-norm of `shigaLimPhi1` on `[0, T]`. -/
lemma dom_shigaLimPhi1 {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℝ≥0) :
    ∃ D : ShigaPathSpace → ℝ, MemLp D 2 (P : Measure ShigaPathSpace) ∧
      ∀ᵐ z ∂(P : Measure ShigaPathSpace), ∀ r ≤ T,
        Summable (fun k : ℕ ↦ (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) ∧
          ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ≤ (D z) ^ 2 := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set TN : ℕ := shigaSliceT T
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem TN R
  have hsupp2 : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hφ2_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  set Iφ2 : ℝ := ∫ x : ℝ, (φ x) ^ 2
  have hIφ2_nn : 0 ≤ Iφ2 := integral_nonneg fun _ ↦ sq_nonneg _
  let D : ShigaPathSpace → ℝ := fun z ↦ √Iφ2 * (1 + 2 * Mu + 2 * shigaBoxDom TN R z)
  refine ⟨D, ((memLp_const (1 + 2 * Mu)).add
    ((memLp_shigaBoxDom hbox_mom TN R (by norm_num)).const_mul 2)).const_mul (√Iφ2), ?_⟩
  filter_upwards [hgood] with z hz r hr
  refine ⟨summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z, ?_⟩
  have hr_le : (r : ℝ) ≤ ((TN + 1 : ℕ) : ℝ) :=
    (NNReal.coe_le_coe.2 hr).trans (le_shigaSliceT_add_one T)
  rw [tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z,
    shigaLimQuad_def]
  have hq_int : Integrable (fun x : ℝ ↦ (shigaLimU u₀ r z x) ^ (2 * γ) * (φ x) ^ 2) volume :=
    (((continuous_shigaLimU_space hu₀_cont hu₀_tem r z).rpow_const
      fun _ ↦ Or.inr (by linarith)).mul (hφ.pow 2)).integrable_of_hasCompactSupport hsupp2.mul_left
  have hB0 : 0 ≤ shigaBoxDom TN R z := shigaBoxDom_nonneg TN R z
  calc ∫ x : ℝ, (shigaLimU u₀ r z x) ^ (2 * γ) * (φ x) ^ 2
      ≤ ∫ x : ℝ, (1 + 2 * Mu ^ 2 + 2 * (shigaBoxDom TN R z) ^ 2) * (φ x) ^ 2 := by
        refine integral_mono hq_int (hφ2_int.const_mul _) fun x ↦ ?_
        by_cases hx : |x| ≤ (R : ℝ)
        · have hu_nn := shigaLimU_nonneg hu₀_nn r z x
          have hu_le := hMu hz hr_le hx
          have hrp := rpow_two_mul_le_one_add_sq hγ₁ hγ₂ hu_nn
          have hsq : (shigaLimU u₀ r z x) ^ 2 ≤
              2 * Mu ^ 2 + 2 * (shigaBoxDom TN R z) ^ 2 := by
            have h2 := pow_le_pow_left₀ hu_nn hu_le 2
            nlinarith [sq_nonneg (Mu - shigaBoxDom TN R z)]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        · rw [hφR x (lt_of_not_ge hx), zero_pow (by norm_num), mul_zero, mul_zero]
    _ = Iφ2 * (1 + 2 * Mu ^ 2 + 2 * (shigaBoxDom TN R z) ^ 2) := by
        rw [integral_const_mul]; ring
    _ ≤ Iφ2 * (1 + 2 * Mu + 2 * shigaBoxDom TN R z) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hIφ2_nn
    _ = (D z) ^ 2 := by
        dsimp only [D]; rw [mul_pow, Real.sq_sqrt hIφ2_nn]

/-- Local `L²(P)` domination of the squared `ℓ²`-norm of `shigaLimPhi2` on `[0, T]`. -/
lemma dom_shigaLimPhi2
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℝ≥0) :
    ∃ D : ShigaPathSpace → ℝ, MemLp D 2 (P : Measure ShigaPathSpace) ∧
      ∀ᵐ z ∂(P : Measure ShigaPathSpace), ∀ r ≤ T,
        Summable (fun k : ℕ ↦ (shigaLimPhi2 u₀ h φ r z k) ^ 2) ∧
          ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ≤ (D z) ^ 2 := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set TN : ℕ := shigaSliceT T
  obtain ⟨M, _, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR TN
  let D : ShigaPathSpace → ℝ :=
    fun z ↦ (√(max M_h 0) * ∫ x : ℝ, |φ x|) * (M + shigaBoxDom TN R z)
  refine ⟨D, ((memLp_const M).add (memLp_shigaBoxDom hbox_mom TN R (by norm_num))).const_mul _, ?_⟩
  filter_upwards [hgood] with z hz r hr
  refine ⟨summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp r hz, ?_⟩
  have hr_le : (r : ℝ) ≤ ((TN + 1 : ℕ) : ℝ) :=
    (NNReal.coe_le_coe.2 hr).trans (le_shigaSliceT_add_one T)
  have htsum_eq : ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 =
      ∑' k : ℕ, (shigaBoxModeH TN R u₀ h φ k r z) ^ 2 :=
    tsum_congr fun k ↦ by
      rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp hφR hr_le k hz]
  rw [htsum_eq]
  have hle := (summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR hr_le z).tsum_le_of_sum_range_le fun K ↦ hM z hr_le K
  refine hle.trans_eq ?_
  dsimp only [D]
  rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]

end IntegrandRegularity

/-! ### Section 2: Per-Test-Function Wiener Integral Identification and Solution Assembly -/

section WeakSolutionAssembly

/-- For any `φ ∈ C_c^\infty(ℝ)`, constructs the two continuous cylindrical Wiener integrals
`I₁, I₂` against `shigaLimBeta` and `shigaLimW` and identifies
`shigaLimMart u₀ φ t =ᵐ[P] I₁ t + I₂ t` via exact `L²` cancellation of
`E[(M_t - I₁(t) - I₂(t))²] = 0`. -/
theorem exists_shigaWienerPair_for_test
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
      atTop (𝓝 P))
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    (hBW : IsCylindricalPreBrownian shigaFiltration (Sum.elim shigaLimBeta shigaLimW)
      (P : Measure ShigaPathSpace))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∃ I₁ I₂ : ℝ≥0 → ShigaPathSpace → ℝ,
      (∀ T : ℝ≥0, IsCylindricalWienerIntegral shigaFiltration (P : Measure ShigaPathSpace) T
        shigaLimBeta (shigaLimPhi1 γ u₀ b φ) I₁) ∧
      (∀ T : ℝ≥0, IsCylindricalWienerIntegral shigaFiltration (P : Measure ShigaPathSpace) T
        shigaLimW (shigaLimPhi2 u₀ h φ) I₂) ∧
      ∀ t : ℝ≥0, ∀ᵐ z ∂(P : Measure ShigaPathSpace),
        shigaLimMart u₀ φ t z = I₁ t z + I₂ t z := by
  have hγ0 : 0 < γ := by linarith
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hβ : IsCylindricalPreBrownian shigaFiltration shigaLimBeta (P : Measure ShigaPathSpace) :=
    hBW.comp_injective Sum.inl_injective
  have hw : IsCylindricalPreBrownian shigaFiltration shigaLimW (P : Measure ShigaPathSpace) :=
    hBW.comp_injective Sum.inr_injective
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  have hΦ₁_sm : ∀ r k, StronglyMeasurable[shigaFiltration r]
      (fun z ↦ shigaAdapPhi1 γ u₀ b φ R r z k) :=
    stronglyMeasurable_shigaAdapPhi1 hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp
  have hΦ₁_eq : ∀ r k, (fun z ↦ shigaAdapPhi1 γ u₀ b φ R r z k) =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimPhi1 γ u₀ b φ r z k := fun r k ↦
    hgood.mono fun _ hz ↦
      shigaAdapPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp hφR r k hz
  have hΦ₁_cont : ∀ k, ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Continuous (fun r ↦ shigaLimPhi1 γ u₀ b φ r z k) := fun k ↦
    hgood.mono fun _ hz ↦
      continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ.continuous hsupp
        k hz
  have hΦ₁_norm : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Continuous (fun r ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) := by
    filter_upwards [hgood] with z hz
    simp_rw [tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ.continuous
      hsupp _ z]
    exact continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem hφ.continuous
      hsupp hz
  have hΦ₁_dom := dom_shigaLimPhi1 hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hgood hbox_mom
    hφ.continuous hsupp
  obtain ⟨I₁, hI₁, hI₁_lim⟩ := exists_cylindricalWienerIntegral hβ continuous_shigaLimBeta_path
    hΦ₁_sm hΦ₁_eq hΦ₁_cont hΦ₁_norm hΦ₁_dom
  have hΦ₂_sm : ∀ r k, StronglyMeasurable[shigaFiltration r]
      (fun z ↦ shigaAdapPhi2 u₀ h φ R r z k) :=
    stronglyMeasurable_shigaAdapPhi2 hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous hsupp
  have hΦ₂_eq : ∀ r k, (fun z ↦ shigaAdapPhi2 u₀ h φ R r z k) =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimPhi2 u₀ h φ r z k := fun r k ↦
    hgood.mono fun _ hz ↦
      shigaAdapPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous hsupp hφR r k hz
  have hΦ₂_cont : ∀ k, ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Continuous (fun r ↦ shigaLimPhi2 u₀ h φ r z k) := fun k ↦
    hgood.mono fun _ hz ↦
      continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem hh_meas hh_bdd
        hφ.continuous hsupp k hz
  have hΦ₂_norm : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Continuous (fun r ↦ ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2) :=
    hgood.mono fun _ hz ↦
      continuous_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
        hφ.continuous hsupp hz
  have hΦ₂_dom := dom_shigaLimPhi2 hu₀_cont hu₀_tem hh_meas hh_summ hh_sum hgood hbox_mom
    hφ.continuous hsupp
  obtain ⟨I₂, hI₂, hI₂_lim⟩ := exists_cylindricalWienerIntegral hw continuous_shigaLimW_path
    hΦ₂_sm hΦ₂_eq hΦ₂_cont hΦ₂_norm hΦ₂_dom
  let M_ad : ℝ≥0 → ShigaPathSpace → ℝ := fun r ↦ shigaBoxMart (shigaSliceT r) R u₀ φ r
  have hMad_ae (r : ℝ≥0) : M_ad r =ᵐ[(P : Measure ShigaPathSpace)] shigaLimMart u₀ φ r :=
    hgood.mono fun _ hz ↦
      shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR (le_shigaSliceT_add_one r) hz
  have hMad_l4 (r : ℝ≥0) : MemLp (M_ad r) 4 (P : Measure ShigaPathSpace) :=
    (memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp)) hsupp r
      (by norm_num)).ae_eq (hMad_ae r).symm
  have hMad_mart : Martingale M_ad shigaFiltration (P : Measure ShigaPathSpace) :=
    ⟨fun r ↦ stronglyMeasurable_shigaBoxMart hu₀_cont hu₀_tem hφ hsupp (le_shigaSliceT_add_one r),
      fun s t hst ↦ (condExp_congr_ae (hMad_ae t)).trans
        ((condExp_shigaLimMart hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
          hφ_mono hweak hgood hbox_mom hφ hsupp hst).trans (hMad_ae s).symm)⟩
  have hMad_cross1 (k : ℕ) ⦃u v : ℝ≥0⦄ (huv : u ≤ v) :
      (P : Measure ShigaPathSpace)[fun z ↦ M_ad v z * shigaLimBeta k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume | shigaFiltration u]
        =ᵐ[(P : Measure ShigaPathSpace)] fun z ↦ M_ad u z * shigaLimBeta k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume := by
    have h1 : (fun z ↦ M_ad v z * shigaLimBeta k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume) =ᵐ[
        (P : Measure ShigaPathSpace)]
        fun z ↦ shigaLimMart u₀ φ v z * shigaLimBeta k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume := by
      filter_upwards [hMad_ae v] with z hz; rw [hz]
    have h2 : (fun z ↦ shigaLimMart u₀ φ u z * shigaLimBeta k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume) =ᵐ[
        (P : Measure ShigaPathSpace)]
        fun z ↦ M_ad u z * shigaLimBeta k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi1 γ u₀ b φ s z k ∂nnvolume := by
      filter_upwards [hMad_ae u] with z hz; rw [hz]
    exact (condExp_congr_ae h1).trans
      ((condExp_shigaLimMart_mul_beta hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
        hφ_mono hweak hgood hbox_mom hφ hsupp k huv).trans h2)
  have hMad_cross2 (k : ℕ) ⦃u v : ℝ≥0⦄ (huv : u ≤ v) :
      (P : Measure ShigaPathSpace)[fun z ↦ M_ad v z * shigaLimW k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi2 u₀ h φ s z k ∂nnvolume | shigaFiltration u]
        =ᵐ[(P : Measure ShigaPathSpace)] fun z ↦ M_ad u z * shigaLimW k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi2 u₀ h φ s z k ∂nnvolume := by
    have h1 : (fun z ↦ M_ad v z * shigaLimW k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi2 u₀ h φ s z k ∂nnvolume) =ᵐ[
        (P : Measure ShigaPathSpace)]
        fun z ↦ shigaLimMart u₀ φ v z * shigaLimW k v z -
          ∫ s in Set.Ioc (0 : ℝ≥0) v, shigaLimPhi2 u₀ h φ s z k ∂nnvolume := by
      filter_upwards [hMad_ae v] with z hz; rw [hz]
    have h2 : (fun z ↦ shigaLimMart u₀ φ u z * shigaLimW k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi2 u₀ h φ s z k ∂nnvolume) =ᵐ[
        (P : Measure ShigaPathSpace)]
        fun z ↦ M_ad u z * shigaLimW k u z -
          ∫ s in Set.Ioc (0 : ℝ≥0) u, shigaLimPhi2 u₀ h φ s z k ∂nnvolume := by
      filter_upwards [hMad_ae u] with z hz; rw [hz]
    exact (condExp_congr_ae h1).trans
      ((condExp_shigaLimMart_mul_w hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
        hφ_mono hweak hgood hbox_mom hφ hsupp k huv).trans h2)
  refine ⟨I₁, I₂, hI₁, hI₂, fun t ↦ ?_⟩
  set B₁ : ℝ := ∫ z, cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z ∂(P : Measure ShigaPathSpace)
  set B₂ : ℝ := ∫ z, cylindricalBracket (shigaLimPhi2 u₀ h φ) t z ∂(P : Measure ShigaPathSpace)
  have hMt_l2 : MemLp (shigaLimMart u₀ φ t) 2 (P : Measure ShigaPathSpace) :=
    memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp)) hsupp t
      (by norm_num)
  have hI₁_l2 : MemLp (I₁ t) 2 (P : Measure ShigaPathSpace) := (hI₁ t).memLp le_rfl
  have hI₂_l2 : MemLp (I₂ t) 2 (P : Measure ShigaPathSpace) := (hI₂ t).memLp le_rfl
  have hB₁_int : Integrable (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t)
      (P : Measure ShigaPathSpace) := (hI₁ t).integrable_bracket le_rfl
  have hB₂_int : Integrable (cylindricalBracket (shigaLimPhi2 u₀ h φ) t)
      (P : Measure ShigaPathSpace) := (hI₂ t).integrable_bracket le_rfl
  have hM_sq : ∫ z, (shigaLimMart u₀ φ t z) ^ 2 ∂(P : Measure ShigaPathSpace) = B₁ + B₂ := by
    have hqv := condExp_shigaLimMart_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ_mono hweak hgood hbox_mom hφ hsupp (zero_le : (0 : ℝ≥0) ≤ t)
    have h0 : ∫ z, ((shigaLimMart u₀ φ t z) ^ 2 -
        (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
          cylindricalBracket (shigaLimPhi2 u₀ h φ) t z)) ∂(P : Measure ShigaPathSpace) = 0 := by
      calc ∫ z, ((shigaLimMart u₀ φ t z) ^ 2 -
              (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
                cylindricalBracket (shigaLimPhi2 u₀ h φ) t z)) ∂(P : Measure ShigaPathSpace)
          = ∫ z, (P : Measure ShigaPathSpace)[fun z ↦ (shigaLimMart u₀ φ t z) ^ 2 -
              (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
                cylindricalBracket (shigaLimPhi2 u₀ h φ) t z) | shigaFiltration 0] z
              ∂(P : Measure ShigaPathSpace) := (integral_condExp (shigaFiltration.le 0)).symm
        _ = ∫ z, ((shigaLimMart u₀ φ 0 z) ^ 2 -
              (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) 0 z +
                cylindricalBracket (shigaLimPhi2 u₀ h φ) 0 z)) ∂(P : Measure ShigaPathSpace) :=
            integral_congr_ae hqv
        _ = 0 := by simp [shigaLimMart_zero hu₀_nn, cylindricalBracket_zero_time]
    have hB12_int : Integrable (fun z ↦ cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
        cylindricalBracket (shigaLimPhi2 u₀ h φ) t z) (P : Measure ShigaPathSpace) :=
      hB₁_int.add hB₂_int
    rw [integral_sub hMt_l2.integrable_sq hB12_int, integral_add hB₁_int hB₂_int] at h0
    linarith
  have hI₁_sq : ∫ z, (I₁ t z) ^ 2 ∂(P : Measure ShigaPathSpace) = B₁ :=
    (hI₁ t).integral_sq_eq le_rfl
  have hI₂_sq : ∫ z, (I₂ t z) ^ 2 ∂(P : Measure ShigaPathSpace) = B₂ :=
    (hI₂ t).integral_sq_eq le_rfl
  have hMI₁ : ∫ z, shigaLimMart u₀ φ t z * I₁ t z ∂(P : Measure ShigaPathSpace) = B₁ := by
    have hcongr : ∫ z, shigaLimMart u₀ φ t z * I₁ t z ∂(P : Measure ShigaPathSpace) =
        ∫ z, M_ad t z * I₁ t z ∂(P : Measure ShigaPathSpace) :=
      integral_congr_ae (by filter_upwards [hMad_ae t] with z hz; rw [hz])
    rw [hcongr]
    exact integral_mart_mul_wiener_eq_bracket hβ hMad_mart hMad_l4 hΦ₁_sm hΦ₁_eq hΦ₁_cont
      hΦ₁_norm hΦ₁_dom hMad_cross1 t hI₁_l2 (hI₁_lim t)
  have hMI₂ : ∫ z, shigaLimMart u₀ φ t z * I₂ t z ∂(P : Measure ShigaPathSpace) = B₂ := by
    have hcongr : ∫ z, shigaLimMart u₀ φ t z * I₂ t z ∂(P : Measure ShigaPathSpace) =
        ∫ z, M_ad t z * I₂ t z ∂(P : Measure ShigaPathSpace) :=
      integral_congr_ae (by filter_upwards [hMad_ae t] with z hz; rw [hz])
    rw [hcongr]
    exact integral_mart_mul_wiener_eq_bracket hw hMad_mart hMad_l4 hΦ₂_sm hΦ₂_eq hΦ₂_cont
      hΦ₂_norm hΦ₂_dom hMad_cross2 t hI₂_l2 (hI₂_lim t)
  have hI₁I₂ : ∫ z, I₁ t z * I₂ t z ∂(P : Measure ShigaPathSpace) = 0 :=
    integral_mul_eq_zero_of_indep_channels hBW hΦ₁_sm
      (fun r k ↦ memLp_Φ_ad_of_dom hΦ₁_sm hΦ₁_eq hΦ₁_dom r k)
      hΦ₂_sm (fun r k ↦ memLp_Φ_ad_of_dom hΦ₂_sm hΦ₂_eq hΦ₂_dom r k)
      t hI₁_l2 hI₂_l2 (hI₁_lim t) (hI₂_lim t)
  have hsq_zero : ∫ z, (shigaLimMart u₀ φ t z - (I₁ t z + I₂ t z)) ^ 2
      ∂(P : Measure ShigaPathSpace) = 0 := by
    have hexp : (fun z ↦ (shigaLimMart u₀ φ t z - (I₁ t z + I₂ t z)) ^ 2) =
        fun z ↦ ((((shigaLimMart u₀ φ t z) ^ 2 + (I₁ t z) ^ 2) + (I₂ t z) ^ 2) -
          2 * (shigaLimMart u₀ φ t z * I₁ t z) -
          2 * (shigaLimMart u₀ φ t z * I₂ t z)) +
          2 * (I₁ t z * I₂ t z) := by
      ext z; ring
    have hi1 : Integrable (fun z ↦ (shigaLimMart u₀ φ t z) ^ 2) (P : Measure ShigaPathSpace) :=
      hMt_l2.integrable_sq
    have hi2 : Integrable (fun z ↦ (I₁ t z) ^ 2) (P : Measure ShigaPathSpace) :=
      hI₁_l2.integrable_sq
    have hi3 : Integrable (fun z ↦ (I₂ t z) ^ 2) (P : Measure ShigaPathSpace) :=
      hI₂_l2.integrable_sq
    have hi4 : Integrable (fun z ↦ 2 * (shigaLimMart u₀ φ t z * I₁ t z))
        (P : Measure ShigaPathSpace) := (hMt_l2.integrable_mul hI₁_l2).const_mul 2
    have hi5 : Integrable (fun z ↦ 2 * (shigaLimMart u₀ φ t z * I₂ t z))
        (P : Measure ShigaPathSpace) := (hMt_l2.integrable_mul hI₂_l2).const_mul 2
    have hi6 : Integrable (fun z ↦ 2 * (I₁ t z * I₂ t z))
        (P : Measure ShigaPathSpace) := (hI₁_l2.integrable_mul hI₂_l2).const_mul 2
    have hi12 : Integrable (fun z ↦ (shigaLimMart u₀ φ t z) ^ 2 + (I₁ t z) ^ 2)
        (P : Measure ShigaPathSpace) := hi1.add hi2
    have hi123 : Integrable (fun z ↦ ((shigaLimMart u₀ φ t z) ^ 2 + (I₁ t z) ^ 2) + (I₂ t z) ^ 2)
        (P : Measure ShigaPathSpace) := hi12.add hi3
    have hi1234 : Integrable (fun z ↦ (((shigaLimMart u₀ φ t z) ^ 2 + (I₁ t z) ^ 2) +
        (I₂ t z) ^ 2) - 2 * (shigaLimMart u₀ φ t z * I₁ t z))
        (P : Measure ShigaPathSpace) := hi123.sub hi4
    have hi12345 : Integrable (fun z ↦ ((((shigaLimMart u₀ φ t z) ^ 2 + (I₁ t z) ^ 2) +
        (I₂ t z) ^ 2) - 2 * (shigaLimMart u₀ φ t z * I₁ t z)) -
        2 * (shigaLimMart u₀ φ t z * I₂ t z))
        (P : Measure ShigaPathSpace) := hi1234.sub hi5
    rw [hexp, integral_add hi12345 hi6, integral_sub hi1234 hi5, integral_sub hi123 hi4,
      integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hM_sq, hI₁_sq, hI₂_sq, hMI₁, hMI₂, hI₁I₂]
    ring
  have hdiff_l2 : MemLp (fun z ↦ shigaLimMart u₀ φ t z - (I₁ t z + I₂ t z)) 2
      (P : Measure ShigaPathSpace) := hMt_l2.sub (hI₁_l2.add hI₂_l2)
  have hzero_ae : (fun z ↦ (shigaLimMart u₀ φ t z - (I₁ t z + I₂ t z)) ^ 2) =ᵐ[
      (P : Measure ShigaPathSpace)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_l2.integrable_sq).1 hsq_zero
  filter_upwards [hzero_ae] with z hz
  have hsub0 : shigaLimMart u₀ φ t z - (I₁ t z + I₂ t z) = 0 := sq_eq_zero_iff.1 hz
  linarith

/-- **Core Weak Existence Theorem for Shiga's Tempered 1D Parabolic SPDE**: for every
`γ ∈ [1/2, 1)`, nonnegative tempered continuous initial profile `u₀`, orthonormal Hilbert basis `b`
of `L²(ℝ)`, and uniformly square-summable measurable environment modes `h`, there exists a
nontrivial filtered probability space carrying independent continuous cylindrical Brownian motions
`(β, w)`, a nonnegative jointly continuous tempered field `u`, and cylindrical Wiener integrals
`(I₁, I₂)` satisfying all weak-solution requirements of Shiga (1994). -/
theorem shiga_tempered_spde_weak_existence_core
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
        @IsProbabilityMeasure Ω mΩ P ∧
        IsCylindricalPreBrownian ℱ (Sum.elim β w) P ∧
        (∀ k ω, Continuous (fun t ↦ β k t ω) ∧ Continuous (fun t ↦ w k t ω)) ∧
        (∀ t ω x, 0 ≤ u t ω x) ∧
        (∀ ω x, u 0 ω x = u₀ x) ∧
        (∀ᵐ ω ∂P, Continuous (fun p : ℝ≥0 × ℝ ↦ u p.1 ω p.2)) ∧
        (∀ t ω, (Continuous (u t ω) ∧
          ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∀ x : ℝ, |u t ω x| * exp (-lam * |x|) ≤ C) ∧
          ∀ x : ℝ, 0 ≤ u t ω x) ∧
        ∀ (T : ℝ≥0) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
          (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
            Integrable (fun ω ↦ ∫ x, u t ω x * φ x) P ∧
            Integrable (fun ω ↦
              ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) P) ∧
          IsCylindricalWienerIntegral ℱ P T β
            (fun s ω k ↦ ∫ x, (u s ω x) ^ γ * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
          IsCylindricalWienerIntegral ℱ P T w
            (fun s ω k ↦ ∫ x, u s ω x * h k x * φ x) (I₂ φ) ∧
          ∀ t ≤ T, ∀ᵐ ω ∂P, (∫ x, u t ω x * φ x) = (∫ x, u₀ x * φ x) +
            (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) +
            I₁ φ t ω + I₂ φ t ω := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨P, φ_sub, hφ_mono, hweak, hbox_mom⟩ :=
    exists_shigaLimitMeasure hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
  have hgood := ae_mem_shigaGlobalGood hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
    hφ_mono hweak hbox_mom
  have hBW := isCylindricalPreBrownian_shigaLim hu₀_cont hu₀_nn b hh_meas hh_bdd hφ_mono hweak
  let pair : (ℝ → ℝ) → (ℝ≥0 → ShigaPathSpace → ℝ) × (ℝ≥0 → ShigaPathSpace → ℝ) := fun φ ↦
    @dite _ (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) (Classical.propDecidable _)
      (fun hφ ↦
        let hex := exists_shigaWienerPair_for_test hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
          hh_meas hh_summ hh_sum hφ_mono hweak hgood hbox_mom hBW hφ.1 hφ.2
        (hex.choose, hex.choose_spec.choose))
      (fun _ ↦ (0, 0))
  refine ⟨ShigaPathSpace, inferInstance, shigaFiltration, (P : Measure ShigaPathSpace),
    shigaLimBeta, shigaLimW, shigaLimU u₀, fun φ ↦ (pair φ).1, fun φ ↦ (pair φ).2,
    instNontrivialShigaPathSpace, inferInstance, hBW,
    fun k z ↦ ⟨continuous_shigaLimBeta_path k z, continuous_shigaLimW_path k z⟩,
    fun t z x ↦ shigaLimU_nonneg hu₀_nn t z x,
    fun z x ↦ shigaLimU_zero hu₀_nn z x,
    ae_continuous_shigaLimU_joint hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd hφ_mono hweak hbox_mom,
    fun t z ↦ ⟨⟨continuous_shigaLimU_space hu₀_cont hu₀_tem t z,
      fun _ hlam ↦ tempered_shigaLimU hu₀_cont hu₀_tem t z hlam⟩,
      fun x ↦ shigaLimU_nonneg hu₀_nn t z x⟩,
    fun T φ hφ ↦ ?_⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hφ.2.deriv.deriv
  have hpair_spec := (exists_shigaWienerPair_for_test hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
    hh_meas hh_summ hh_sum hφ_mono hweak hgood hbox_mom hBW hφ.1 hφ.2).choose_spec.choose_spec
  have hpair_eq : pair φ =
      ((exists_shigaWienerPair_for_test hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
          hh_meas hh_summ hh_sum hφ_mono hweak hgood hbox_mom hBW hφ.1 hφ.2).choose,
        (exists_shigaWienerPair_for_test hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
          hh_meas hh_summ hh_sum hφ_mono hweak hgood hbox_mom hBW
          hφ.1 hφ.2).choose_spec.choose) := by
    dsimp only [pair]
    split_ifs
    rfl
  refine ⟨fun t _ ↦ ⟨stronglyMeasurable_integral_shigaLimU_mul hu₀_cont hu₀_tem
      hφ.1.continuous hφ.2 t,
    (memLp_integral_shigaLimU_mul hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom
      hφ.1.continuous hφ.2 t (p := 1) (by norm_num)).integrable le_rfl,
    (memLp_drift_shigaLimU hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom
      hφ''_cont hφ''_supp t (p := 1) (by norm_num)).integrable le_rfl⟩, ?_, ?_, ?_⟩
  · dsimp only
    rw [hpair_eq]
    exact hpair_spec.1 T
  · dsimp only
    rw [hpair_eq]
    exact hpair_spec.2.1 T
  · intro t _
    dsimp only
    rw [hpair_eq]
    filter_upwards [hpair_spec.2.2 t] with z hz
    rw [shigaLimMart_def] at hz
    linarith

end WeakSolutionAssembly

end ProbabilityTheory.Shiga
