module

public import PaperLib.Probability.Martingale.SubgaussianConcentration
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hilbert-Space Inner-Product Specialization and Witnesses for Sub-Gaussian Martingales

This module specializes the conditional tail sub-Gaussian martingale concentration and dyadic
scale bounds from `PaperLib.Probability.Martingale.SubgaussianConcentration` to real
Hilbert-space inner-product martingales and establishes non-vacuity and sharpness witnesses on
`Bool`:

1. **Norm-tail to inner-product conditional sub-Gaussianity**
   (`ProbabilityTheory.IsCondTailSubgaussian.inner_of_norm`): if $Z$ has zero conditional mean
   given $m$ and conditional norm-tail sub-Gaussianity $(\beta^2, K)$, and $G$ is strongly
   $m$-measurable, then $\langle G, Z \rangle_E$ is conditionally $(\beta^2 \|G\|^2, K)$-tail
   sub-Gaussian given $m$.
2. **Inner-product martingale concentration**
   (`MeasureTheory.measureReal_inner_sum_gt_inter_cutoff_le_exp`,
   `MeasureTheory.measureReal_inner_sum_gt_inter_scaleEvent_le`): fixed-parameter and
   dyadic-grid concentration bounds for
   $M_n = \sum_{i < n} \langle G_i, Y_i - \mathbb{E}[Y_i \mid \mathcal{F}_i] \rangle_E$.
3. **Non-vacuity and sharpness witnesses on `Bool`**
   (`MeasureTheory.exists_nontrivial_subgaussian_martingale_concentration`,
   `MeasureTheory.exists_nonzero_initial_violating_subgaussian_chernoff`,
   `MeasureTheory.exists_heavy_skew_violating_untruncated_subgaussian_chernoff`): fair-coin
   witnesses showing joint satisfiability with strictly positive exceedance probability $1 / 2$,
   necessity of initial centering $M_0 = 0$, and necessity of the predictable scale cutoff event.

## Main declarations

* `ProbabilityTheory.IsCondTailSubgaussian.inner_of_norm`
* `MeasureTheory.measureReal_inner_sum_gt_inter_cutoff_le_exp`,
  `MeasureTheory.measureReal_inner_sum_gt_inter_scaleEvent_le`
* `MeasureTheory.exists_nontrivial_subgaussian_martingale_concentration`,
  `MeasureTheory.exists_nonzero_initial_violating_subgaussian_chernoff`,
  `MeasureTheory.exists_heavy_skew_violating_untruncated_subgaussian_chernoff`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Norm-tail to inner-product conditional sub-Gaussianity -/

section VectorTail

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma exists_zpow_le_lt_real {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    ∃ n : ℤ, r ^ n ≤ x ∧ x < r ^ (n + 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  let n : ℤ := Int.floor (Real.log x / Real.log r)
  refine ⟨n, ?_, ?_⟩
  · have h2 : (n : ℝ) * Real.log r ≤ Real.log x := (le_div_iff₀ hlogr).mp (Int.floor_le _)
    rwa [← Real.exp_le_exp, Real.exp_log hx, show (n : ℝ) * Real.log r =
      Real.log (r ^ (n : ℝ)) from (Real.log_rpow hr_pos _).symm,
      Real.exp_log (Real.rpow_pos_of_pos hr_pos _), Real.rpow_intCast] at h2
  · have h2 : Real.log x < ((n + 1 : ℤ) : ℝ) * Real.log r := by
      push_cast; exact (div_lt_iff₀ hlogr).mp (Int.lt_floor_add_one _)
    rwa [← Real.exp_lt_exp, Real.exp_log hx, show ((n + 1 : ℤ) : ℝ) * Real.log r =
      Real.log (r ^ ((n + 1 : ℤ) : ℝ)) from (Real.log_rpow hr_pos _).symm,
      Real.exp_log (Real.rpow_pos_of_pos hr_pos _), Real.rpow_intCast] at h2

/-- **Norm-tail to inner-product conditional sub-Gaussianity**: if `Z` has zero conditional mean
and conditional norm-tail sub-Gaussianity `(β ^ 2, K)`, and `G` is `m`-measurable, then
`⟨G, Z⟩` is conditionally `(β ^ 2 * ‖G‖ ^ 2, K)`-tail sub-Gaussian. -/
theorem IsCondTailSubgaussian.inner_of_norm [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {G Z : Ω → E} {β K : Ω → ℝ}
    (hG : StronglyMeasurable[m] G) (hZ_int : Integrable Z P) (hZ_mean : P[Z | m] =ᵐ[P] 0)
    (hD_int : Integrable (fun ω ↦ inner ℝ (G ω) (Z ω)) P)
    (hβ_pos : ∀ᵐ ω ∂P, 0 < β ω)
    (hnorm_tail : ∀ A : ℝ, 0 < A →
      P[Set.indicator {ω | A < ‖Z ω‖} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * β ω ^ 2))) :
    IsCondTailSubgaussian m P (fun ω ↦ inner ℝ (G ω) (Z ω))
      (fun ω ↦ β ω * ‖G ω‖) K := by
  refine (isCondTailSubgaussian_def _ _ _ _ _).mpr ⟨?_, fun A hA ↦ ?_⟩
  · filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hG hD_int hZ_int,
      hZ_mean] with ω hp hz
    change P[fun ω' ↦ (innerSL ℝ) (G ω') (Z ω') | m] ω = 0
    simp only [Pi.zero_apply] at hz
    rw [hp, hz, map_zero]
  · have hs_null : NullMeasurableSet {ω | A < |inner ℝ (G ω) (Z ω)|} P :=
      (continuous_abs.measurable.comp_aemeasurable hD_int.aemeasurable).nullMeasurable
        measurableSet_Ioi
    have hind_int : Integrable
        (Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|} (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const 1).indicator₀ hs_null
    have hZ_norm_null : ∀ A₀ : ℝ, NullMeasurableSet {ω | A₀ < ‖Z ω‖} P := fun A₀ ↦
      hZ_int.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Ioi
    have hstep : ∀ n : ℕ,
        P[Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
          fun ω ↦ Real.exp (K ω) *
            Real.exp (-A ^ 2 / (2 * ((1 + 1 / ((n : ℝ) + 1)) * (β ω * ‖G ω‖)) ^ 2)) := by
      intro n
      let r : ℝ := 1 + 1 / ((n : ℝ) + 1)
      have hr_gt : 1 < r := lt_add_of_pos_right 1 (by positivity)
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt
      let S₀ : Set Ω := {ω | ‖G ω‖ = 0}
      have hS₀_m : MeasurableSet[m] S₀ := by
        let _ : MeasurableSpace Ω := m
        exact hG.norm.measurable (measurableSet_singleton 0)
      have h_zero : ∀ᵐ ω ∂P, ω ∈ S₀ →
          P[Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|} (fun _ ↦ (1 : ℝ)) | m] ω ≤
            Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * (r * (β ω * ‖G ω‖)) ^ 2)) := by
        have hind0 : S₀.indicator (Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|}
            (fun _ ↦ (1 : ℝ))) = 0 := by
          ext ω; by_cases hω : ω ∈ S₀
          · have hG0 : G ω = 0 := norm_eq_zero.mp hω
            have hnot : ¬ A < |inner ℝ (G ω) (Z ω)| := by simp [hG0, hA.not_gt]
            simp only [Pi.zero_apply, Set.indicator_of_mem hω, Set.indicator_apply,
              Set.mem_ofPred_eq, hnot, ↓reduceIte]
          · simp [hω]
        have hce0 := (condExp_indicator (m := m) hind_int hS₀_m).symm.trans
          (by rw [hind0, condExp_zero])
        filter_upwards [hce0] with ω hω hmem
        simp only [Set.indicator_of_mem hmem, Pi.zero_apply] at hω; rw [hω]; positivity
      let S : ℤ → Set Ω := fun k ↦ {ω | r ^ k ≤ ‖G ω‖ ∧ ‖G ω‖ < r ^ (k + 1)}
      have hS_m : ∀ k, MeasurableSet[m] (S k) := fun k ↦ by
        let _ : MeasurableSpace Ω := m
        exact (measurableSet_le measurable_const hG.norm.measurable).inter
          (measurableSet_lt hG.norm.measurable measurable_const)
      have h_pos_k : ∀ k : ℤ, ∀ᵐ ω ∂P, ω ∈ S k →
          P[Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|} (fun _ ↦ (1 : ℝ)) | m] ω ≤
            Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * (r * (β ω * ‖G ω‖)) ^ 2)) := fun k ↦ by
        let A_k : ℝ := A / r ^ (k + 1)
        have hA_k_pos : 0 < A_k := div_pos hA (zpow_pos hr_pos _)
        have hind_k : Integrable (Set.indicator {ω | A_k < ‖Z ω‖} (fun _ ↦ (1 : ℝ))) P :=
          (integrable_const 1).indicator₀ (hZ_norm_null A_k)
        have hpt_le : (S k).indicator (Set.indicator {ω | A < |inner ℝ (G ω) (Z ω)|}
            (fun _ ↦ (1 : ℝ))) ≤
            (S k).indicator (Set.indicator {ω | A_k < ‖Z ω‖} (fun _ ↦ (1 : ℝ))) := fun ω ↦ by
          by_cases hω : ω ∈ S k
          · simp only [Set.indicator_of_mem hω, Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs with hlt h2 h2
            · exact le_rfl
            · exfalso
              have hcs : A < ‖G ω‖ * ‖Z ω‖ := hlt.trans_le (abs_real_inner_le_norm _ _)
              have hZ_pos : 0 < ‖Z ω‖ := by
                by_contra! hZ0
                linarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (G ω)) hZ0]
              have hlt_k : A_k < ‖Z ω‖ := (div_lt_iff₀ (zpow_pos hr_pos _)).mpr
                ((hcs.trans_eq (mul_comm _ _)).trans (mul_lt_mul_of_pos_left hω.2 hZ_pos))
              exact h2 hlt_k
            · exact zero_le_one
            · exact le_rfl
          · simp only [Set.indicator_of_notMem hω, le_rfl]
        have hmono := (condExp_indicator hind_int (hS_m k)).symm.le.trans
          ((condExp_mono (hind_int.indicator (hm _ (hS_m k)))
            (hind_k.indicator (hm _ (hS_m k))) (ae_of_all _ hpt_le)).trans
          (condExp_indicator hind_k (hS_m k)).le)
        filter_upwards [hmono, hnorm_tail A_k hA_k_pos, hβ_pos] with ω hmω hnt hβp hmem
        simp only [Set.indicator_of_mem hmem] at hmω
        refine hmω.trans (hnt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le))
        rw [neg_div, neg_div, neg_le_neg_iff]
        have hrk : r ^ (k + 1) ≤ r * ‖G ω‖ := by
          rw [zpow_add₀ hr_pos.ne', zpow_one, mul_comm]
          exact mul_le_mul_of_nonneg_left hmem.1 hr_pos.le
        have hle_prod : r ^ (k + 1) * β ω ≤ r * (β ω * ‖G ω‖) :=
          (mul_le_mul_of_nonneg_right hrk hβp.le).trans_eq (by ring)
        have hsq := pow_le_pow_left₀ (mul_nonneg (zpow_pos hr_pos _).le hβp.le) hle_prod 2
        rw [mul_pow] at hsq
        rw [show A_k ^ 2 = A ^ 2 / (r ^ (k + 1)) ^ 2 by dsimp only [A_k]; rw [div_pow], div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg A) (by positivity) (by linarith)
      filter_upwards [h_zero, ae_all_iff.mpr h_pos_k] with ω h0 hk
      rcases (norm_nonneg (G ω)).eq_or_lt with hG0 | hG_pos
      · exact h0 hG0.symm
      · obtain ⟨k, hSk⟩ := exists_zpow_le_lt_real hr_gt hG_pos
        exact hk k hSk
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    rcases eq_or_ne (β ω * ‖G ω‖) 0 with h0 | hne
    · simpa [h0] using hω 0
    · have htend_r : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hinv
      have hcont : ContinuousAt (fun x : ℝ ↦
          Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * (x * (β ω * ‖G ω‖)) ^ 2))) 1 := by
        refine ContinuousAt.mul continuousAt_const (Real.continuous_exp.continuousAt.comp ?_)
        exact continuousAt_const.div
          (continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).pow 2)) (by positivity)
      simpa using ge_of_tendsto (hcont.tendsto.comp htend_r) (Eventually.of_forall hω)

end VectorTail

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. Inner-product martingale concentration -/

section InnerSpecialization

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma inner_sum_hypotheses [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {G Y : ℕ → Ω → E} {β K ν : ℕ → Ω → ℝ}
    (hG : ∀ i, StronglyMeasurable[ℱ i] (G i))
    (hY_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Y i))
    (hY_int : ∀ i, Integrable (Y i) P)
    (hβ_meas : ∀ i, StronglyMeasurable[ℱ i] (β i)) (hβ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < β i ω)
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i)) (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω)
    (hν_meas : ∀ i, StronglyMeasurable[ℱ i] (ν i)) (hν_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ ν i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2) P)
    (hcond_var : ∀ i,
      P[fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2 | ℱ i] ≤ᵐ[P]
        fun ω ↦ (ν i ω * ‖G i ω‖) ^ 2)
    (hcond_tail : ∀ i (A : ℝ), 0 < A →
      P[Set.indicator {ω | A < |inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)|} (fun _ ↦ (1 : ℝ)) |
        ℱ i] ≤ᵐ[P] fun ω ↦ Real.exp (K i ω) * Real.exp (-A ^ 2 / (2 * (β i ω * ‖G i ω‖) ^ 2))) :
    let M := fun n ω ↦ ∑ i ∈ Finset.range n, inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)
    let v := fun i ω ↦ β i ω * ‖G i ω‖
    let w := fun i ω ↦ ν i ω * ‖G i ω‖
    (M 0 =ᵐ[P] 0) ∧ StronglyAdapted ℱ M ∧
      (∀ i, StronglyMeasurable[ℱ i] (v i)) ∧ (∀ i, StronglyMeasurable[ℱ i] (K i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (w i)) ∧ (∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω) ∧
      (∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0) ∧
      (∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) ∧ (∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω) ∧
      (∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P) ∧
      (∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2) ∧
      (∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
        (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i)) := by
  intro M v w
  have hM0 : M 0 =ᵐ[P] 0 := ae_of_all _ fun ω ↦ by simp [M]
  have hM_adp : StronglyAdapted ℱ M := fun k ↦ by
    rw [show M k = ∑ i ∈ Finset.range k, fun ω ↦
      inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω) by ext ω; simp [M]]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    have hi1 : i + 1 ≤ k := Finset.mem_range.mp hi
    have hGi : StronglyMeasurable[ℱ k] (G i) := (hG i).mono (ℱ.mono (Nat.le_of_succ_le hi1))
    have hYi : StronglyMeasurable[ℱ k] (fun ω ↦ Y i ω - P[Y i | ℱ i] ω) :=
      ((hY_meas i).mono (ℱ.mono hi1)).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_succ_le hi1)))
    exact (innerSL ℝ).continuous₂.comp_stronglyMeasurable (hGi.prodMk hYi)
  have hdiff : ∀ i ω, M (i + 1) ω - M i ω = inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω) :=
    fun i ω ↦ by simp [M, Finset.sum_range_succ]
  have hD_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ M (i + 1) ω - M i ω) P := fun i ↦
    ((hM_adp (i + 1)).mono (ℱ.le (i + 1)) |>.sub ((hM_adp i).mono (ℱ.le i))).aestronglyMeasurable
  have hD_int : ∀ i, Integrable (fun ω ↦ inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) P := fun i ↦
    ((memLp_two_iff_integrable_sq (by simpa only [hdiff] using hD_meas i)).mpr
      (hD2 i)).integrable one_le_two
  have hcond_mean : ∀ i, P[fun ω ↦ M (i + 1) ω - M i ω | ℱ i] =ᵐ[P] 0 := fun i ↦ by
    simp_rw [hdiff]
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hG i) (hD_int i)
      ((hY_int i).sub integrable_condExp)
    have hzero : P[fun ω ↦ Y i ω - P[Y i | ℱ i] ω | ℱ i] =ᵐ[P] 0 := by
      refine (condExp_sub (hY_int i) integrable_condExp (ℱ i)).trans ?_
      filter_upwards [condExp_condExp_of_le (le_rfl : ℱ i ≤ ℱ i) (ℱ.le i) (f := Y i)] with ω h1
      change P[Y i | ℱ i] ω - P[P[Y i | ℱ i] | ℱ i] ω = 0
      rw [h1, sub_self]
    filter_upwards [hpull, hzero] with ω hp hz
    change P[fun ω' ↦ ((innerSL ℝ) (G i ω')) (Y i ω' - P[Y i | ℱ i] ω') | ℱ i] ω = 0
    simp only [Pi.zero_apply] at hz
    rw [hp, hz, map_zero]
  refine ⟨hM0, hM_adp, fun i ↦ (hβ_meas i).mul (hG i).norm, hK_meas,
    fun i ↦ (hν_meas i).mul (hG i).norm,
    fun i ↦ (hβ_pos i).mono fun ω h ↦ mul_nonneg h.le (norm_nonneg _),
    fun i ↦ (hβ_pos i).mono fun ω h h0 ↦ ?_,
    hK_ge, fun i ↦ (hν_nn i).mono fun ω h ↦ mul_nonneg h (norm_nonneg _),
    fun i ↦ by simpa only [hdiff] using hD2 i,
    fun i ↦ by simpa only [← hdiff] using hcond_var i,
    fun i ↦ (ProbabilityTheory.isCondTailSubgaussian_def _ _ _ _ _).mpr
      ⟨hcond_mean i, fun A hA ↦ by simpa only [hdiff] using hcond_tail i A hA⟩⟩
  have hGn : ‖G i ω‖ = 0 := (mul_eq_zero.mp h0).resolve_left h.ne'
  simp [hdiff, norm_eq_zero.mp hGn]

/-- **Inner-product / vector specialization** of the fixed-`lam` conditional tail sub-Gaussian
martingale Chernoff bound for `M n ω = ∑ i ∈ range n, ⟪G i ω, Y i ω - P[Y i | ℱ i] ω⟫_ℝ`. -/
theorem measureReal_inner_sum_gt_inter_cutoff_le_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (G Y : ℕ → Ω → E) (β K ν : ℕ → Ω → ℝ)
    (hG : ∀ i, StronglyMeasurable[ℱ i] (G i))
    (hY_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Y i))
    (hY_int : ∀ i, Integrable (Y i) P)
    (hβ_meas : ∀ i, StronglyMeasurable[ℱ i] (β i)) (hβ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < β i ω)
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i)) (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω)
    (hν_meas : ∀ i, StronglyMeasurable[ℱ i] (ν i)) (hν_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ ν i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2) P)
    (hcond_var : ∀ i,
      P[fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2 | ℱ i] ≤ᵐ[P]
        fun ω ↦ (ν i ω * ‖G i ω‖) ^ 2)
    (hcond_tail : ∀ i (A : ℝ), 0 < A →
      P[Set.indicator {ω | A < |inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)|} (fun _ ↦ (1 : ℝ)) |
        ℱ i] ≤ᵐ[P] fun ω ↦ Real.exp (K i ω) * Real.exp (-A ^ 2 / (2 * (β i ω * ‖G i ω‖) ^ 2)))
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (α : ℝ) :
    let M := fun n ω ↦ ∑ i ∈ Finset.range n, inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)
    let v := fun i ω ↦ β i ω * ‖G i ω‖
    let w := fun i ω ↦ ν i ω * ‖G i ω‖
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
    P.real ({ω | 9 * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α < lam * M n ω} ∩
      ⋂ i ∈ Finset.range n, 𝒜 i lam) ≤ Real.exp (-α) := by
  intro M v w J 𝒜
  obtain ⟨hM0, hM_adp, hv_meas, hK_m, hw_meas, hv_nn, hv_zero, hK_g, hw_n, hD2', hcv, hct⟩ :=
    inner_sum_hypotheses hG hY_meas hY_int hβ_meas hβ_pos hK_meas hK_ge hν_meas hν_nn
      hD2 hcond_var hcond_tail
  exact measureReal_mul_gt_inter_cutoff_le_exp hM0 hM_adp hv_meas hK_m hw_meas hv_nn hv_zero
    hK_g hw_n hD2' hcv hct hlam n α

/-- **Inner-product / vector specialization** of the dyadic-grid union bound over random
sub-Gaussian scales for `M n ω = ∑ i ∈ Finset.range n, ⟪G i ω, Y i ω - P[Y i | ℱ i] ω⟫_ℝ`. -/
theorem measureReal_inner_sum_gt_inter_scaleEvent_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (G Y : ℕ → Ω → E) (β K ν : ℕ → Ω → ℝ)
    (hG : ∀ i, StronglyMeasurable[ℱ i] (G i))
    (hY_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Y i))
    (hY_int : ∀ i, Integrable (Y i) P)
    (hβ_meas : ∀ i, StronglyMeasurable[ℱ i] (β i)) (hβ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < β i ω)
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i)) (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω)
    (hν_meas : ∀ i, StronglyMeasurable[ℱ i] (ν i)) (hν_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ ν i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2) P)
    (hcond_var : ∀ i,
      P[fun ω ↦ (inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)) ^ 2 | ℱ i] ≤ᵐ[P]
        fun ω ↦ (ν i ω * ‖G i ω‖) ^ 2)
    (hcond_tail : ∀ i (A : ℝ), 0 < A →
      P[Set.indicator {ω | A < |inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)|} (fun _ ↦ (1 : ℝ)) |
        ℱ i] ≤ᵐ[P] fun ω ↦ Real.exp (K i ω) * Real.exp (-A ^ 2 / (2 * (β i ω * ‖G i ω‖) ^ 2)))
    (n : ℕ) (B : ℕ) {α : ℝ} (hα : 0 < α) :
    let M := fun n ω ↦ ∑ i ∈ Finset.range n, inner ℝ (G i ω) (Y i ω - P[Y i | ℱ i] ω)
    let v := fun i ω ↦ β i ω * ‖G i ω‖
    let w := fun i ω ↦ ν i ω * ‖G i ω‖
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let lamStar := tailSubgaussianLamStar w n α
    let lamMin := tailSubgaussianLamMin J v K (1 / 8) n
    let ℬ := tailSubgaussianScaleEvent lamStar lamMin B
    P.real ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
        α / lamMin ω) < M n ω} ∩ ℬ) ≤
      (2 * (B : ℝ) + 1) * Real.exp (-α) := by
  intro M v w J lamStar lamMin ℬ
  obtain ⟨hM0, hM_adp, hv_meas, hK_m, hw_meas, hv_nn, hv_zero, hK_g, hw_n, hD2', hcv, hct⟩ :=
    inner_sum_hypotheses hG hY_meas hY_int hβ_meas hβ_pos hK_meas hK_ge hν_meas hν_nn
      hD2 hcond_var hcond_tail
  exact measureReal_gt_inter_scaleEvent_le hM0 hM_adp hv_meas hK_m hw_meas hv_nn hv_zero
    hK_g hw_n hD2' hcv hct n B hα

end InnerSpecialization

/-! ### 3. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma isCondTailSubgaussian_bernoulli_of_abs_le
    {p : unitInterval} {D : Bool → ℝ} {v : ℝ} (hv : 0 < v)
    (hmean : ∫ b, D b ∂ProbabilityTheory.bernoulliMeasure true false p = 0)
    (hbdd : ∀ b : Bool, |D b| ≤ v) :
    ProbabilityTheory.IsCondTailSubgaussian (fairCoinFiltration 0)
      (ProbabilityTheory.bernoulliMeasure true false p) D (fun _ ↦ v) (fun _ ↦ 1) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false p
  refine (ProbabilityTheory.isCondTailSubgaussian_def _ _ _ _ _).mpr ⟨?_, fun A hA ↦ ?_⟩
  · rw [fairCoinFiltration_zero, condExp_bot]
    exact ae_of_all _ fun _ ↦ hmean
  · rcases le_or_gt v A with hvA | hAv
    · have hind0 : Set.indicator {b : Bool | A < |D b|} (fun _ ↦ (1 : ℝ)) = 0 := by
        ext b; simp only [Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
        intro hlt; linarith [hbdd b]
      rw [hind0, condExp_zero]
      exact ae_of_all _ fun _ ↦ by positivity
    · have hle1 : Set.indicator {b : Bool | A < |D b|} (fun _ ↦ (1 : ℝ)) ≤ fun _ ↦ (1 : ℝ) := by
        intro b; rw [Set.indicator_apply]; split_ifs <;> norm_num
      have hce_le : μ[Set.indicator {b : Bool | A < |D b|} (fun _ ↦ (1 : ℝ)) |
          fairCoinFiltration 0] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        (condExp_mono ((ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _))
          (integrable_const (1 : ℝ)) (ae_of_all _ hle1)).trans_eq
          (condExp_const (fairCoinFiltration.le 0) (1 : ℝ)).eventuallyEq
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-A ^ 2 / (2 * v ^ 2)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hsq : A ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hA.le hAv.le 2
        have hdiv : A ^ 2 / (2 * v ^ 2) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith [show -A ^ 2 / (2 * v ^ 2) = -(A ^ 2 / (2 * v ^ 2)) by ring]
      exact hce_le.trans (ae_of_all _ fun _ ↦ hexp1)

private lemma isCondTailSubgaussian_of_eq_zero (μ : Measure Bool)
    (m : MeasurableSpace Bool) {D : Bool → ℝ} (hD : ∀ b, D b = 0) (v K : Bool → ℝ) :
    ProbabilityTheory.IsCondTailSubgaussian m μ D v K := by
  refine (ProbabilityTheory.isCondTailSubgaussian_def _ _ _ _ _).mpr ⟨?_, fun A hA ↦ ?_⟩
  · have h0 : D = 0 := funext hD
    rw [h0, condExp_zero]
  · have hind0 : Set.indicator {b : Bool | A < |D b|} (fun _ ↦ (1 : ℝ)) = 0 := by
      ext b; simp [Set.mem_ofPred_eq, hD b, hA.not_gt]
    rw [hind0, condExp_zero]
    exact ae_of_all _ fun _ ↦ by positivity

/-- **Non-vacuity witness on `Bool`**: under the fair Bernoulli measure `Ber(true, false, 1 / 2)`
and `fairCoinFiltration`, `fairCoinWalk` is a non-constant centered martingale satisfying all
hypotheses of `measureReal_mul_gt_inter_cutoff_le_exp` and `measureReal_gt_inter_scaleEvent_le`
with `v 0 = 1`, `K 0 = 1`, `w 0 = 1`, and strictly positive exceedance probability `1 / 2` in both
the fixed-`λ` bound (`lam = 1 / 16`, `α = 1 / 64`) and the dyadic-`λ` union bound
(`α = 1 / 1600`, `B = 6`). -/
theorem exists_nontrivial_subgaussian_martingale_concentration :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M v K w : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      M 1 true ≠ M 1 false ∧
      (∀ i, StronglyMeasurable[ℱ i] (v i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (K i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (w i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ v i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, v i ω = 0 → M (i + 1) ω - M i ω = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, 1 ≤ K i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) ∧
      (∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) μ) ∧
      (∀ i, μ[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ w i ω ^ 2) ∧
      (∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) μ
        (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i)) ∧
      (let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
       let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
       μ.real ({ω | 9 * (1 / 16 : ℝ) ^ 2 * ∑ i ∈ Finset.range 1, w i ω ^ 2 + (1 / 64 : ℝ) <
         (1 / 16 : ℝ) * M 1 ω} ∩ ⋂ i ∈ Finset.range 1, 𝒜 i (1 / 16)) = 1 / 2) ∧
      (let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
       let lamStar := tailSubgaussianLamStar w 1 (1 / 1600)
       let lamMin := tailSubgaussianLamMin J v K (1 / 8) 1
       let ℬ := tailSubgaussianScaleEvent lamStar lamMin 6
       μ.real ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range 1, w i ω ^ 2 +
         (1 / 1600 : ℝ) / lamMin ω) < M 1 ω} ∩ ℬ) = 1 / 2) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let v : ℕ → Bool → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let K : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let w : ℕ → Bool → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  have hM0 : fairCoinWalk 0 = 0 := funext fairCoinWalk_zero
  have hdiff0 : (fun b : Bool ↦ fairCoinWalk 1 b - fairCoinWalk 0 b) =
      fun b : Bool ↦ if b then 1 else -1 := by
    ext b; simp [fairCoinWalk_succ, fairCoinWalk_zero]
  have hdiff_succ : ∀ k : ℕ, ∀ b : Bool, fairCoinWalk (k + 2) b - fairCoinWalk (k + 1) b = 0 := by
    intro k b; simp [fairCoinWalk_succ]
  have hμ_true : μ.real {true} = 1 / 2 :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (by simp) (by simp)
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, v, K, w, inferInstance, martingale_fairCoinWalk,
    hM0, by simp [fairCoinWalk_succ]; norm_num,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const,
    fun i ↦ ae_of_all _ fun _ ↦ by dsimp [v]; split_ifs <;> norm_num,
    fun i ↦ ae_of_all _ fun b hv0 ↦ ?_,
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
    fun i ↦ ae_of_all _ fun _ ↦ by dsimp [w]; split_ifs <;> norm_num,
    fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _,
    fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · cases i with
    | zero => simp [v] at hv0
    | succ k => exact hdiff_succ k b
  · cases i with
    | zero =>
      have hsq : (fun b : Bool ↦ (fairCoinWalk 1 b - fairCoinWalk 0 b) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b; cases b <;> simp [fairCoinWalk_succ, fairCoinWalk_zero]
      rw [hsq, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]
      exact ae_of_all _ fun _ ↦ by simp [w]
    | succ k =>
      have hsq : (fun b : Bool ↦ (fairCoinWalk (k + 2) b - fairCoinWalk (k + 1) b) ^ 2) = 0 := by
        ext b; simp
      rw [hsq, condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp [w]
  · cases i with
    | zero =>
      have hmean : ∫ b, (fairCoinWalk 1 b - fairCoinWalk 0 b) ∂μ = 0 := by
        rw [hdiff0, ProbabilityTheory.integral_bernoulliMeasure]; dsimp [p]; simp; norm_num
      have hbdd : ∀ b : Bool, |fairCoinWalk 1 b - fairCoinWalk 0 b| ≤ 1 := by
        intro b; cases b <;> simp [fairCoinWalk_succ, fairCoinWalk_zero]
      simpa [v, K] using isCondTailSubgaussian_bernoulli_of_abs_le zero_lt_one hmean hbdd
    | succ k =>
      exact isCondTailSubgaussian_of_eq_zero μ (fairCoinFiltration (k + 1))
        (hdiff_succ k) (v (k + 1)) (K (k + 1))
  · dsimp only
    have hev : ({ω : Bool | 9 * (1 / 16 : ℝ) ^ 2 * ∑ i ∈ Finset.range 1, w i ω ^ 2 +
        (1 / 64 : ℝ) < (1 / 16 : ℝ) * fairCoinWalk 1 ω} ∩
        ⋂ i ∈ Finset.range 1, tailSubgaussianCutoff
          (tailSubgaussianScale (v i) (K i) (w i)) (v i) (K i) (1 / 8) (1 / 16)) = {true} := by
      ext b; cases b <;>
        simp [Set.mem_ofPred_eq, tailSubgaussianScale_apply, mem_tailSubgaussianCutoff,
          fairCoinWalk_succ, v, K, w] <;> norm_num
    rw [hev, hμ_true]
  · dsimp only
    have hexp6 : (40 : ℝ) < Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h64 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
      rw [← Real.exp_nat_mul] at h64
      norm_num at h64; linarith
    have hexp_neg6 : Real.exp (-(6 : ℕ)) ≤ 1 / 40 := by
      rw [Nat.cast_ofNat, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hexp6.le).trans_eq (by norm_num)
    have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsqrt : √(1 / 1600 : ℝ) = 1 / 40 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hev : ({ω : Bool | 10 * Real.exp 1 *
        (tailSubgaussianLamStar w 1 (1 / 1600) ω * ∑ i ∈ Finset.range 1, w i ω ^ 2 +
          (1 / 1600 : ℝ) / tailSubgaussianLamMin
            (fun i ↦ tailSubgaussianScale (v i) (K i) (w i)) v K (1 / 8) 1 ω) <
        fairCoinWalk 1 ω} ∩
        tailSubgaussianScaleEvent (tailSubgaussianLamStar w 1 (1 / 1600))
          (tailSubgaussianLamMin (fun i ↦ tailSubgaussianScale (v i) (K i) (w i)) v K (1 / 8) 1)
          6) = {true} := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_tailSubgaussianScaleEvent,
        tailSubgaussianLamStar_apply, tailSubgaussianLamMin_apply, tailSubgaussianMaxScale_succ,
        tailSubgaussianMaxScale_zero, Finset.range_one, Finset.sum_singleton,
        tailSubgaussianScale_apply, fairCoinWalk_succ, Set.mem_singleton_iff]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_and]
        intro hlt _
        have hnn : 0 ≤ 10 * Real.exp 1 * (√((1 / 1600 : ℝ) / w 0 false ^ 2) * w 0 false ^ 2 +
            (1 / 1600 : ℝ) / ((1 / 8 : ℝ) / max 0 (max 1 ((1 / K 0 false) *
              Real.log (v 0 false ^ 2 * K 0 false / w 0 false ^ 2)) *
              v 0 false * √(K 0 false)))) := by positivity
        linarith
      | true =>
        simp only [↓reduceIte, v, K, w, one_pow, mul_one, div_one, Real.log_one, mul_zero,
          max_eq_left zero_le_one, Real.sqrt_one, max_eq_right zero_le_one, hsqrt, iff_true]
        refine ⟨?_, ?_, ?_⟩
        · nlinarith
        · have hmin : min (1 / 40 : ℝ) (1 / 8) = 1 / 40 := min_eq_left (by norm_num)
          rw [hmin]; exact hexp_neg6
        · have hmax : max (1 / 40 : ℝ) (1 / 8) = 1 / 8 := max_eq_right (by norm_num)
          rw [hmax]
          exact (by norm_num : (1 / 8 : ℝ) ≤ 1).trans (Real.one_le_exp (Nat.cast_nonneg 6))
    rw [hev, hμ_true]

/-- **Sharpness counterexample for `M 0 =ᵐ[P] 0`**: a constant martingale `M n ≡ 2` satisfies all
other hypotheses of `measureReal_mul_gt_inter_cutoff_le_exp` with `v = 0`, `K = 1`, `w = 0`,
yet at `lam = 1`, `n = 1`, `α = 1` the tail probability equals `1 > Real.exp (-1)`. -/
theorem exists_nonzero_initial_violating_subgaussian_chernoff :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M v K w : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      (∀ i, StronglyMeasurable[ℱ i] (v i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (K i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (w i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ v i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, v i ω = 0 → M (i + 1) ω - M i ω = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, 1 ≤ K i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) ∧
      (∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) μ) ∧
      (∀ i, μ[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ w i ω ^ 2) ∧
      (∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) μ
        (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i)) ∧
      (let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
       let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
       Real.exp (-1) < μ.real ({ω | 9 * (1 : ℝ) ^ 2 * ∑ i ∈ Finset.range 1, w i ω ^ 2 + 1 <
         (1 : ℝ) * M 1 ω} ∩ ⋂ i ∈ Finset.range 1, 𝒜 i 1)) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let M : ℕ → Bool → ℝ := fun _ _ ↦ 2
  let v : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let K : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let w : ℕ → Bool → ℝ := fun _ _ ↦ 0
  refine ⟨μ, fairCoinFiltration, M, v, K, w, inferInstance, martingale_const _ _ 2,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
    fun _ ↦ ae_of_all _ fun _ _ ↦ by simp [M],
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
    fun _ ↦ by simp [M],
    fun i ↦ by
      have h0 : (fun ω : Bool ↦ (M (i + 1) ω - M i ω) ^ 2) = 0 := by ext ω; simp [M]
      rw [h0, condExp_zero]; exact ae_of_all _ fun _ ↦ by simp [w],
    fun i ↦ isCondTailSubgaussian_of_eq_zero μ (fairCoinFiltration i)
      (fun b ↦ by dsimp [M]; ring) (v i) (K i), ?_⟩
  dsimp only
  have huniv : ({ω : Bool | 9 * (1 : ℝ) ^ 2 * ∑ i ∈ Finset.range 1, w i ω ^ 2 + 1 <
      (1 : ℝ) * M 1 ω} ∩ ⋂ i ∈ Finset.range 1, tailSubgaussianCutoff
        (tailSubgaussianScale (v i) (K i) (w i)) (v i) (K i) (1 / 8) 1) = Set.univ := by
    ext b
    simp [mem_tailSubgaussianCutoff, M, v, w]
  rw [huniv, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Sharpness counterexample for the predictable cutoff event**: on `Bool` under the skewed
Bernoulli measure `Ber(true, false, 1 / 10000)`, the centered martingale taking values `9999` on
`true` and `-1` on `false` at time `1` satisfies all hypotheses of
`measureReal_mul_gt_inter_cutoff_le_exp` with `v = 9999`, `K = 1`, `w = √9999`, yet at
`lam = 1 / 20`, `n = 1`, `α = 100` the untruncated tail probability equals
`1 / 10000 > Real.exp (-100)`, showing that the cutoff intersection `⋂ i < n, 𝒜 i lam` cannot be
omitted. -/
theorem exists_heavy_skew_violating_untruncated_subgaussian_chernoff :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M v K w : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      (∀ i, StronglyMeasurable[ℱ i] (v i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (K i)) ∧
      (∀ i, StronglyMeasurable[ℱ i] (w i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ v i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, v i ω = 0 → M (i + 1) ω - M i ω = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, 1 ≤ K i ω) ∧
      (∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) ∧
      (∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) μ) ∧
      (∀ i, μ[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ w i ω ^ 2) ∧
      (∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) μ
        (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i)) ∧
      Real.exp (-100) < μ.real {ω | 9 * (1 / 20 : ℝ) ^ 2 *
        ∑ i ∈ Finset.range 1, w i ω ^ 2 + 100 < (1 / 20 : ℝ) * M 1 ω} := by
  let p : unitInterval := ⟨1 / 10000, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let M : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 9999 else -1
  let v : ℕ → Bool → ℝ := fun _ _ ↦ 9999
  let K : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let w : ℕ → Bool → ℝ := fun _ _ ↦ √9999
  have hM_adp : StronglyAdapted fairCoinFiltration M := fun n ↦ by
    cases n with
    | zero =>
      rw [fairCoinFiltration_zero]
      have h0 : M 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [M]
      rw [h0]; exact stronglyMeasurable_const
    | succ n =>
      rw [fairCoinFiltration_succ]
      let _ : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hM_mg : Martingale M fairCoinFiltration μ := by
    refine martingale_nat hM_adp
      (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) fun i ↦ ?_
    cases i with
    | zero =>
      have h0 : M 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [M]
      rw [h0, fairCoinFiltration_zero, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      dsimp [p]; simp [M]; norm_num
    | succ k =>
      have heq : M (k + 2) = M (k + 1) := by ext b; simp [M]
      rw [heq]
      exact (condExp_of_stronglyMeasurable (fairCoinFiltration.le (k + 1)) (hM_adp (k + 1))
        (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)).eventuallyEq.symm
  have hdiff0 : (fun b : Bool ↦ M 1 b - M 0 b) = fun b : Bool ↦ if b then 9999 else -1 := by
    ext b; cases b <;> simp [M]
  have hdiff_succ : ∀ k : ℕ, ∀ b : Bool, M (k + 2) b - M (k + 1) b = 0 := by
    intro k b; simp [M]
  refine ⟨μ, fairCoinFiltration, M, v, K, w, inferInstance, hM_mg,
    by ext b; simp [M],
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ae_of_all _ fun _ ↦ by norm_num [v],
    fun _ ↦ ae_of_all _ fun _ hv0 ↦ by norm_num [v] at hv0,
    fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
    fun _ ↦ ae_of_all _ fun _ ↦ Real.sqrt_nonneg _,
    fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _,
    fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · cases i with
    | zero =>
      rw [fairCoinFiltration_zero, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      dsimp [p]
      simp only [M, ↓reduceIte, sub_zero, Bool.false_eq_true, w,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9999)]
      norm_num
    | succ k =>
      have h0 : (fun b : Bool ↦ (M (k + 2) b - M (k + 1) b) ^ 2) = 0 := by
        ext b; dsimp [M]; simp
      rw [h0, condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp [w]
  · cases i with
    | zero =>
      have hmean : ∫ b, (M 1 b - M 0 b) ∂μ = 0 := by
        rw [hdiff0, ProbabilityTheory.integral_bernoulliMeasure]; dsimp [p]; simp; norm_num
      have hbdd : ∀ b : Bool, |M 1 b - M 0 b| ≤ 9999 := by
        intro b; cases b <;> simp [M]
      simpa [v, K] using isCondTailSubgaussian_bernoulli_of_abs_le (by norm_num) hmean hbdd
    | succ k =>
      exact isCondTailSubgaussian_of_eq_zero μ (fairCoinFiltration (k + 1))
        (hdiff_succ k) (v (k + 1)) (K (k + 1))
  · have hev : {ω : Bool | 9 * (1 / 20 : ℝ) ^ 2 *
        ∑ i ∈ Finset.range 1, w i ω ^ 2 + 100 < (1 / 20 : ℝ) * M 1 ω} = {true} := by
      ext b
      simp only [Set.mem_ofPred_eq, Finset.range_one, Finset.sum_singleton, w,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9999), M, one_ne_zero, ↓reduceIte,
        Set.mem_singleton_iff]
      cases b <;> simp <;> norm_num
    have hμ_true : μ.real {true} = 1 / 10000 :=
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
        (measurableSet_singleton true) (by simp) (by simp)
    rw [hev, hμ_true]
    have hexp100 : (10000 : ℝ) < Real.exp 100 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h14 : (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) h2 14
      rw [← Real.exp_nat_mul] at h14
      have h14' : (16384 : ℝ) ≤ Real.exp 14 := by norm_num at h14; exact h14
      have hle : Real.exp 14 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp100

end Witnesses

end MeasureTheory

end
