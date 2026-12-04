module

public import PaperLib.Statistics.Causal.RegressionAdjustment

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Asymptotic Normality and Consistency for Causal Regression Adjustment

Mean-free SRSWOR weak laws of large numbers, asymptotic Gram invertibility, sample slope
consistency, and central limit theorems for the Neyman, Fisher (additive), and Lin (interacted)
treatment-effect estimators under completely randomized experiments (CRE) and standard Lean axioms.
All declarations are universe-polymorphic over `ι`, `U k`, and `J` (including empty `J`).

## Main declarations

- `ProbabilityTheory.tendstoInProb.congr_inProb`,
  `ProbabilityTheory.tendstoInProb_zero_of_tendstoInDistribution_zero`,
  `ProbabilityTheory.tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd`,
  `ProbabilityTheory.tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd`,
  `ProbabilityTheory.tendstoInProb_pooledSubVecCov`: congruence in probability, portmanteau transfer
  at `0`, and mean-free SRSWOR weak laws for empirical covariances and pooled Gram matrices.
- `ProbabilityTheory.tendsto_measureReal_not_isUnit_det_pooledSubVecCov`,
  `ProbabilityTheory.tendsto_measureReal_not_isUnit_det_subVecCov`,
  `ProbabilityTheory.tendsto_measureReal_not_isUnit_det_subVecCov_compl`,
  `ProbabilityTheory.tendstoInProb_subOlsSlope_treated`,
  `ProbabilityTheory.tendstoInProb_subOlsSlope_control`,
  `ProbabilityTheory.tendstoInProb_fisherSampleSlope`,
  `ProbabilityTheory.tendstoInProb_linSampleSlope`: asymptotic Gram invertibility and slope
  consistency for within-arm OLS, Fisher, and Lin estimators.
- `ProbabilityTheory.tendstoInProb_subMean_sub_finPopMean`,
  `ProbabilityTheory.tendstoInProb_subMean_compl_sub_finPopMean`,
  `ProbabilityTheory.tendstoInProb_subVecMean_sub_compl`: mean-free SRSWOR mean-deviation WLLNs.
- `ProbabilityTheory.creAsyVar_limAdjustedVar_nonneg_of_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_diffInMeans_sub_dotProduct`,
  `ProbabilityTheory.tendstoInDistribution_neymanEstimate`,
  `ProbabilityTheory.tendstoInDistribution_fisherEstimate`,
  `ProbabilityTheory.tendstoInDistribution_linEstimate`: master CRE CLT with consistent slopes and
  asymptotic normality of the Neyman, Fisher, and Lin estimators.
- `ProbabilityTheory.exists_regressionAdjustmentCLT_witness`: unconditional non-vacuity witness
  with `S_xx.PosDef`, `0 < v_L < v_N`, `v_L < v_F`, and all three Gaussian limits.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.Elementwise
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. SRSWOR Weak Laws, Gram Invertibility, and Sample Slope Consistency -/

section WeakLawsAndSlopes

/-- Convergence in probability is preserved when the discrepancy converges to zero in
probability. -/
theorem tendstoInProb.congr_inProb {ι E : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [PseudoMetricSpace E]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : (k : ι) → Ω k → E} {l : Filter ι} {c : E}
    (hX : tendstoInProb μ X l c)
    (hXY : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (X k ω) (Y k ω)}) l (𝓝 0)) :
    tendstoInProb μ Y l c := tendstoInProb_iff.mpr fun ε hε ↦ by
  have hε2 : 0 < ε / 2 := half_pos hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ (measureReal_mono
      (s₂ := {ω | ε / 2 ≤ dist (X k ω) c} ∪ {ω | ε / 2 ≤ dist (X k ω) (Y k ω)}) fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri := dist_triangle (Y k ω) (X k ω) c; rw [dist_comm (Y k ω) (X k ω)] at htri
    linarith [show ε ≤ dist (Y k ω) c from hω]).trans (measureReal_union_le _ _))
    (by simpa using (tendstoInProb_iff.mp hX (ε / 2) hε2).add (hXY (ε / 2) hε2))

/-- Convergence in distribution to the degenerate zero random variable implies convergence in
probability to `0`. -/
theorem tendstoInProb_zero_of_tendstoInDistribution_zero
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (k : ι) → Ω k → ℝ} {l : Filter ι}
    (hX : TendstoInDistribution X l (fun _ ↦ (0 : ℝ)) P P') :
    tendstoInProb P X l 0 := tendstoInProb_iff.mpr fun ε hε ↦ by
  let g : ℝ → ℝ := fun x ↦ min 1 (|x| / ε)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ le_min zero_le_one (div_nonneg (abs_nonneg x) hε.le)
  have hg_le : ∀ x : ℝ, g x ≤ 1 := fun x ↦ min_le_left _ _
  let f : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨g, continuous_const.min (continuous_abs.div_const ε)⟩, 1, fun x y ↦ by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hg_nn x, hg_le x, hg_nn y, hg_le y]⟩
  have hf_int : Tendsto (fun k ↦ ∫ ω, f (X k ω) ∂(P k)) l (𝓝 0) := by
    simpa [f, g] using (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hX.forall_aemeasurable aemeasurable_const).mp hX f
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hf_int
  let s : Set (Ω k) := {ω | ε ≤ dist (X k ω) 0}
  have hs_meas : NullMeasurableSet s (P k) := by
    simpa [s, Real.dist_eq] using (hX.forall_aemeasurable k).nullMeasurable
      (isClosed_le (continuous_const : Continuous (fun _ : ℝ ↦ ε)) continuous_abs).measurableSet
  have hint : Integrable (fun ω ↦ f (X k ω)) (P k) :=
    Integrable.of_bound
      ((f.continuous.measurable.comp_aemeasurable (hX.forall_aemeasurable k)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ by
        change |g (X k ω)| ≤ 1; rw [abs_of_nonneg (hg_nn (X k ω))]; exact hg_le (X k ω))
  calc (P k).real s = ∫ _ in s, (1 : ℝ) ∂(P k) := by simp [smul_eq_mul]
    _ = ∫ ω in s, f (X k ω) ∂(P k) := setIntegral_congr_fun₀ hs_meas fun ω hω ↦
        (min_eq_left ((one_le_div hε).mpr (by simpa [s, Real.dist_eq] using hω))).symm
    _ ≤ ∫ ω, f (X k ω) ∂(P k) :=
        setIntegral_le_integral hint (ae_of_all _ fun ω ↦ hg_nn (X k ω))

private lemma centered_fourth_moment_le {U : Type*} [Fintype U] [Nonempty U]
    (u : U → ℝ) {C : ℝ} (hu4 : finPopMean (fun i ↦ u i ^ 4) ≤ C) :
    finPopMean (fun i ↦ (u i - finPopMean u) ^ 4) ≤ 16 * max C 0 := by
  set C' : ℝ := max C 0
  have h4C' : finPopMean (fun i ↦ u i ^ 4) ≤ C' := hu4.trans (le_max_left C 0)
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs1 : (∑ i : U, u i) ^ 2 ≤ (Fintype.card U : ℝ) * ∑ i : U, u i ^ 2 := by
    simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := u)
  have hcs2 : (∑ i : U, u i ^ 2) ^ 2 ≤ (Fintype.card U : ℝ) * ∑ i : U, (u i ^ 2) ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ u i ^ 2)
  have hmean4 : (finPopMean u) ^ 4 ≤ C' := by
    have hpow : ∑ i : U, (u i ^ 2) ^ 2 = ∑ i : U, u i ^ 4 := Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : (∑ i : U, u i) ^ 4 ≤ (Fintype.card U : ℝ) ^ 3 * ∑ i : U, u i ^ 4 := by
      calc (∑ i : U, u i) ^ 4 = ((∑ i : U, u i) ^ 2) ^ 2 := by ring
        _ ≤ ((Fintype.card U : ℝ) * ∑ i : U, u i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (Fintype.card U : ℝ) ^ 2 * (∑ i : U, u i ^ 2) ^ 2 := by ring
        _ ≤ (Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) * ∑ i : U, (u i ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (Fintype.card U : ℝ) ^ 3 * ∑ i : U, u i ^ 4 := by rw [hpow]; ring
    simp only [finPopMean_apply] at h4C' ⊢
    calc ((Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i) ^ 4
        = ((Fintype.card U : ℝ) ^ 4)⁻¹ * (∑ i : U, u i) ^ 4 := by ring
      _ ≤ ((Fintype.card U : ℝ) ^ 4)⁻¹ * ((Fintype.card U : ℝ) ^ 3 * ∑ i : U, u i ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i ^ 4 := by field_simp [hN_pos.ne']
      _ ≤ C' := h4C'
  simp only [finPopMean_apply] at h4C' ⊢
  have hsum_le : ∑ i : U, (u i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) ^ 4 ≤
      ∑ i : U, 8 * (u i ^ 4 + (finPopMean u) ^ 4) := Finset.sum_le_sum fun i _ ↦ by
    simp only [finPopMean_apply]
    nlinarith [sq_nonneg (u i + (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j),
      sq_nonneg (u i ^ 2 - ((Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) ^ 2),
      sq_nonneg ((u i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) ^ 2 -
        2 * (u i ^ 2 + ((Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) ^ 2))]
  have havg : (Fintype.card U : ℝ)⁻¹ * ∑ i : U, 8 * (u i ^ 4 + (finPopMean u) ^ 4) =
      8 * ((Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i ^ 4) + 8 * (finPopMean u) ^ 4 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le); linarith

private lemma subCov_sub_const {U : Type*} {S : Finset U} (hS : S.Nonempty)
    (u v : U → ℝ) (a b : ℝ) : subCov S (fun i ↦ u i - a) (fun i ↦ v i - b) = subCov S u v := by
  simp only [subCov_apply, show subMean S (fun i ↦ u i - a) = subMean S u - a from
    by rw [show (fun i ↦ u i - a) = u - fun _ ↦ a from rfl, subMean_sub, subMean_const hS a],
    show subMean S (fun i ↦ v i - b) = subMean S v - b from
    by rw [show (fun i ↦ v i - b) = v - fun _ ↦ b from rfl, subMean_sub, subMean_const hS b]]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finPopCov_sub_const {U : Type*} [Fintype U] [Nonempty U]
    (u v : U → ℝ) (a b : ℝ) : finPopCov (fun i ↦ u i - a) (fun i ↦ v i - b) = finPopCov u v := by
  simp only [finPopCov_apply, show finPopMean (fun i ↦ u i - a) = finPopMean u - a from
    by rw [show (fun i ↦ u i - a) = u - fun _ ↦ a from rfl, finPopMean_sub, finPopMean_const a],
    show finPopMean (fun i ↦ v i - b) = finPopMean v - b from
    by rw [show (fun i ↦ v i - b) = v - fun _ ↦ b from rfl, finPopMean_sub, finPopMean_const b]]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Mean-free SRSWOR Weak Law for empirical subset covariance**: `subCov S (u k) (v k) →ₚ σ`
without requiring `finPopMean (u k)` or `finPopMean (v k)` to converge. -/
theorem tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd
    {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {u v : (k : ι) → U k → ℝ} {l : Filter ι} {σ C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hcov : Tendsto (fun k ↦ finPopCov (u k) (v k)) l (𝓝 σ))
    (hu4 : ∀ᶠ k in l, finPopMean (fun i ↦ u k i ^ 4) ≤ C)
    (hv4 : ∀ᶠ k in l, finPopMean (fun i ↦ v k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov S (u k) (v k)) l σ := by
  classical
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  let _ : ∀ k, Nonempty (U k) :=
    fun k ↦ Fintype.card_pos_iff.mp (by have := hn1 k; have := hnN k; omega)
  let C' : ℝ := max C 0
  let trunc : ((k : ι) → U k → ℝ) → (k : ι) → U k → ℝ :=
    fun w k i ↦ if finPopMean (fun i' ↦ w k i' ^ 4) ≤ C' then w k i else 0
  let u₀ := trunc u; let v₀ := trunc v
  have hteq : ∀ (w : (k : ι) → U k → ℝ), (∀ᶠ k in l, finPopMean (fun i ↦ w k i ^ 4) ≤ C) →
      ∀ᶠ k in l, trunc w k = w k := fun w hw ↦
    hw.mono fun _ hk ↦ funext fun _ ↦ ite_eq_left (hk.trans (le_max_left C 0))
  have ht4 : ∀ (w : (k : ι) → U k → ℝ) k, finPopMean (fun i ↦ trunc w k i ^ 4) ≤ C' := fun w k ↦ by
    dsimp only [trunc]; split_ifs with h; · exact h
    · simp [finPopMean_apply, C']
  let u' : (k : ι) → U k → ℝ := fun k i ↦ u₀ k i - finPopMean (u₀ k)
  let v' : (k : ι) → U k → ℝ := fun k i ↦ v₀ k i - finPopMean (v₀ k)
  have huv'_cov : Tendsto (fun k ↦ finPopCov (u' k) (v' k)) l (𝓝 σ) := hcov.congr' <| by
    filter_upwards [hteq u hu4, hteq v hv4] with k hku hkv
    dsimp only [u', v', u₀, v₀]; rw [hku, hkv, finPopCov_sub_const (u k) (v k) _ _]
  refine (tendstoInProb_subCov_uniformSubsetMeasure hn1 hnN hN hn_atTop
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ Eq.symm <| by simp [u'])
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ Eq.symm <| by simp [v']) huv'_cov
    (fun k ↦ centered_fourth_moment_le (u₀ k) (ht4 u k))
    (fun k ↦ centered_fourth_moment_le (v₀ k) (ht4 v k))).congr_ae ?_
  filter_upwards [hteq u hu4, hteq v hv4] with k hku hkv
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS
  rw [← hku, ← hkv]
  exact subCov_sub_const (Finset.card_pos.mp (by rw [hS]; exact hn1 k)) (u₀ k) (v₀ k) _ _

/-- **Mean-free SRSWOR Weak Law for empirical complement subset covariance**. -/
theorem tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd
    {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
    {n : ι → ℕ} {u v : (k : ι) → U k → ℝ} {l : Filter ι} {σ C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hcov : Tendsto (fun k ↦ finPopCov (u k) (v k)) l (𝓝 σ))
    (hu4 : ∀ᶠ k in l, finPopMean (fun i ↦ u k i ^ 4) ≤ C)
    (hv4 : ∀ᶠ k in l, finPopMean (fun i ↦ v k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov Sᶜ (u k) (v k)) l σ := by
  have hm := tendstoInProb_iff.mp <| tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd
    (U := U) (n := fun k ↦ Fintype.card (U k) - n k) (u := u) (v := v)
    (fun k ↦ by have := hnN k; omega) (fun k ↦ Nat.sub_le _ _) hN hNn_atTop hcov hu4 hv4
  refine tendstoInProb_iff.mpr fun ε hε ↦ (hm ε hε).congr fun k ↦ ?_
  rw [← map_compl_uniformSubsetMeasure (hnN k).le, Measure.real,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl

private lemma tendsto_natCast_atTop_of_ratio {ι : Type*} {l : Filter ι}
    {a b : ι → ℕ} {e : ℝ} (he : 0 < e)
    (hb : Tendsto (fun k ↦ (b k : ℝ)) l atTop)
    (hratio : Tendsto (fun k ↦ (a k : ℝ) / (b k : ℝ)) l (𝓝 e)) :
    Tendsto (fun k ↦ (a k : ℝ)) l atTop :=
  (hratio.pos_mul_atTop he hb).congr' <|
    (hb.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne'

private lemma tendsto_compl_ratio_of_ratio {ι : Type*} {l : Filter ι}
    {a b : ι → ℕ} {e : ℝ} (hab : ∀ k, a k < b k)
    (hratio : Tendsto (fun k ↦ (a k : ℝ) / (b k : ℝ)) l (𝓝 e)) :
    Tendsto (fun k ↦ ((b k - a k : ℕ) : ℝ) / (b k : ℝ)) l (𝓝 (1 - e)) :=
  ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).congr fun k ↦ by
    have hb_ne : (b k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hab k; omega)
    rw [Nat.cast_sub (hab k).le]; field_simp [hb_ne]

private lemma tendsto_arm_sizes_of_ratio {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {n : ι → ℕ} {l : Filter ι} {e₁ : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁)) :
    Tendsto (fun k ↦ (n k : ℝ)) l atTop ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ))
        l (𝓝 (1 - e₁)) ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop :=
  ⟨tendsto_natCast_atTop_of_ratio he₁0 hN he₁, tendsto_compl_ratio_of_ratio hnN he₁,
    tendsto_natCast_atTop_of_ratio (sub_pos.mpr he₁1) hN (tendsto_compl_ratio_of_ratio hnN he₁)⟩

/-- **SRSWOR Weak Law for pooled within-arm covariate covariance matrix `pooledSubVecCov`**. -/
theorem tendstoInProb_pooledSubVecCov {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ pooledSubVecCov S (x k)) l S_xx := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio hnN hN he₁0 he₁1 he₁
  refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
  have hcov : Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (fun i ↦ x k i m)) l (𝓝 (S_xx j m)) := by
    simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m
  have hS := tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 (fun k ↦ (hnN k).le)
    hN hn_atTop hcov (hx4 j) (hx4 m)
  have hSc := tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
    hcov (hx4 j) (hx4 m)
  have hw1 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) he₁
  have hw0 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) hcompl_ratio
  refine (show tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ) *
        subCov Sᶜ (fun i ↦ x k i j) (fun i ↦ x k i m) +
        (n k : ℝ) / (Fintype.card (U k) : ℝ) *
        subCov S (fun i ↦ x k i j) (fun i ↦ x k i m)) l (S_xx j m) by
    simpa [show (1 - e₁) * S_xx j m + e₁ * S_xx j m = S_xx j m by ring] using
      (hw0.mul hSc).add (hw1.mul hS)).congr_ae (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  simp only [pooledSubVecCov_apply, Finset.card_compl, hcard]

private lemma tendsto_measureReal_not_isUnit_det_of_tendstoInProb
    {ι J : Type*} [Fintype J] [DecidableEq J] {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {M : (k : ι) → Ω k → Matrix J J ℝ} {l : Filter ι} {A : Matrix J J ℝ}
    (hA : A.PosDef) (hM : tendstoInProb μ M l A) :
    Tendsto (fun k ↦ (μ k).real {ω | ¬ IsUnit (M k ω).det}) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendstoInProb_iff.mp (hM.continuous_comp (Continuous.matrix_det continuous_id).continuousAt)
      A.det hA.det_pos)
  have h0 : (M k ω).det = 0 := by by_contra hne; exact hω (isUnit_iff_ne_zero.mpr hne)
  change A.det ≤ dist ((M k ω).det) A.det
  rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hA.det_pos]

/-- Vanishing probability that `pooledSubVecCov S (x k)` fails to be invertible when `S_xx.PosDef`.
-/
theorem tendsto_measureReal_not_isUnit_det_pooledSubVecCov {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det}) l (𝓝 0) := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  exact tendsto_measureReal_not_isUnit_det_of_tendstoInProb hS_xx_pos
    (tendstoInProb_pooledSubVecCov hn1 hnN hN he₁0 he₁1 he₁ hS_xx hx4)

private lemma tendstoInProb_subVecCov_of_fourth_moment_bdd {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov S (x k) (x k)) l S_xx := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
  simpa only [subVecCov_apply] using
    tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 hnN hN hn_atTop
      (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m) (hx4 j) (hx4 m)

private lemma tendstoInProb_subVecCov_compl_of_fourth_moment_bdd {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov Sᶜ (x k) (x k)) l S_xx := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
  simpa only [subVecCov_apply] using
    tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
      (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m) (hx4 j) (hx4 m)

/-- Vanishing probability that treated-arm sample covariance `subVecCov S (x k) (x k)` fails to be
invertible when `S_xx.PosDef`. -/
theorem tendsto_measureReal_not_isUnit_det_subVecCov {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det}) l (𝓝 0) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  exact tendsto_measureReal_not_isUnit_det_of_tendstoInProb hS_xx_pos
    (tendstoInProb_subVecCov_of_fourth_moment_bdd hn1 hnN hN hn_atTop hS_xx hx4)

/-- Vanishing probability that control-arm sample covariance `subVecCov Sᶜ (x k) (x k)` fails to be
invertible when `S_xx.PosDef`. -/
theorem tendsto_measureReal_not_isUnit_det_subVecCov_compl
    {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}) l (𝓝 0) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  exact tendsto_measureReal_not_isUnit_det_of_tendstoInProb hS_xx_pos
    (tendstoInProb_subVecCov_compl_of_fourth_moment_bdd hnN hN hNn_atTop hS_xx hx4)

private lemma continuous_mulVec_prod {J : Type*} [Fintype J] :
    Continuous (fun p : Matrix J J ℝ × (J → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun m _ ↦
    ((continuous_apply m).comp ((continuous_apply j).comp continuous_fst)).mul
      ((continuous_apply m).comp continuous_snd)

/-- Consistency in probability of the treated-arm empirical OLS slope `subOlsSlope S (x k) (Y k)`
to `limOlsSlope S_xx S_xY`. -/
theorem tendstoInProb_subOlsSlope_treated {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y : (k : ι) → U k → ℝ} {l : Filter ι}
    {S_xx : Matrix J J ℝ} {S_xY : J → ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y k)) l (𝓝 (S_xY j)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C)
    (hY4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subOlsSlope S (x k) (Y k)) l (limOlsSlope S_xx S_xY) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  simpa only [subOlsSlope_def, limOlsSlope_def] using
    ((tendstoInProb_inv_of_posDef hS_xx_pos
      (tendstoInProb_subVecCov_of_fourth_moment_bdd hn1 hnN hN hn_atTop hS_xx hx4)).prodMk
      (tendstoInProb_pi_iff.mpr fun j ↦
        tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 hnN hN hn_atTop
          (hS_xY j) (hx4 j) hY4)).continuous_comp continuous_mulVec_prod.continuousAt

/-- Consistency in probability of the control-arm empirical OLS slope `subOlsSlope Sᶜ (x k) (Y k)`
to `limOlsSlope S_xx S_xY`. -/
theorem tendstoInProb_subOlsSlope_control {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y : (k : ι) → U k → ℝ} {l : Filter ι}
    {S_xx : Matrix J J ℝ} {S_xY : J → ℝ} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y k)) l (𝓝 (S_xY j)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C)
    (hY4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subOlsSlope Sᶜ (x k) (Y k)) l (limOlsSlope S_xx S_xY) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  simpa only [subOlsSlope_def, limOlsSlope_def] using
    ((tendstoInProb_inv_of_posDef hS_xx_pos
      (tendstoInProb_subVecCov_compl_of_fourth_moment_bdd hnN hN hNn_atTop hS_xx hx4)).prodMk
      (tendstoInProb_pi_iff.mpr fun j ↦
        tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
          (hS_xY j) (hx4 j) hY4)).continuous_comp continuous_mulVec_prod.continuousAt

private lemma subCov_observedOutcome_treated {U : Type*} [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov S u (observedOutcome S Y₀ Y₁) = subCov S u Y₁ := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by rw [observedOutcome_of_mem Y₀ Y₁ hi]

private lemma subCov_observedOutcome_control {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov Sᶜ u (observedOutcome S Y₀ Y₁) = subCov Sᶜ u Y₀ := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

/-- Consistency in probability of Fisher's pooled sample slope `fisherSampleSlope` to
`limFisherSlope (1 - e₁) e₁ S_xx S_xY0 S_xY1`. -/
theorem tendstoInProb_fisherSampleSlope {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ} {l : Filter ι}
    {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ fisherSampleSlope S (x k) (observedOutcome S (Y₀ k) (Y₁ k))) l
      (limFisherSlope (1 - e₁) e₁ S_xx S_xY0 S_xY1) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio hnN hN he₁0 he₁1 he₁
  have hinv := tendstoInProb_inv_of_posDef hS_xx_pos
    (tendstoInProb_pooledSubVecCov hn1 hnN hN he₁0 he₁1 he₁ hS_xx hx4)
  have hw1 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) he₁
  have hw0 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) hcompl_ratio
  have hvec : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S j ↦ ((Sᶜ.card : ℝ) / (Fintype.card (U k) : ℝ)) *
        subCov Sᶜ (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k)) +
        ((S.card : ℝ) / (Fintype.card (U k) : ℝ)) *
        subCov S (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k))) l
      ((1 - e₁) • S_xY0 + e₁ • S_xY1) := by
    refine tendstoInProb_pi_iff.mpr fun j ↦
      ((hw0.mul (tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN
          hNn_atTop (hS_xY0 j) (hx4 j) hY0_4)).add
        (hw1.mul (tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1
          (fun k ↦ (hnN k).le) hN hn_atTop (hS_xY1 j) (hx4 j) hY1_4))).congr_ae
        (Eventually.of_forall fun k ↦ ?_)
    filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
    simp only [subCov_observedOutcome_control, subCov_observedOutcome_treated, Finset.card_compl,
      hcard]
  rw [show limFisherSlope (1 - e₁) e₁ S_xx S_xY0 S_xY1 = S_xx⁻¹ *ᵥ ((1 - e₁) • S_xY0 + e₁ • S_xY1)
    by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, limFisherSlope_def,
      limOlsSlope_def, limOlsSlope_def]]
  simpa only [fisherSampleSlope_def] using
    (hinv.prodMk hvec).continuous_comp continuous_mulVec_prod.continuousAt

/-- Consistency in probability of Lin's cross-weighted sample slope `linSampleSlope` to
`(1 - e₁) • limOlsSlope S_xx S_xY1 + e₁ • limOlsSlope S_xx S_xY0`. -/
theorem tendstoInProb_linSampleSlope {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ} {l : Filter ι}
    {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ linSampleSlope S (x k) (observedOutcome S (Y₀ k) (Y₁ k))) l
      ((1 - e₁) • limOlsSlope S_xx S_xY1 + e₁ • limOlsSlope S_xx S_xY0) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio hnN hN he₁0 he₁1 he₁
  have hβ1 := tendstoInProb_pi_iff.mp (tendstoInProb_subOlsSlope_treated hn1 (fun k ↦ (hnN k).le)
    hN hn_atTop hS_xx_pos hS_xx hS_xY1 hx4 hY1_4)
  have hβ0 := tendstoInProb_pi_iff.mp (tendstoInProb_subOlsSlope_control hnN hN hNn_atTop hS_xx_pos
    hS_xx hS_xY0 hx4 hY0_4)
  have hw1 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) he₁
  have hw0 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) hcompl_ratio
  refine tendstoInProb_pi_iff.mpr fun j ↦
    ((hw0.mul (hβ1 j)).add (hw1.mul (hβ0 j))).congr_ae (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  simp only [linSampleSlope_apply, subOlsSlope_def, subCov_observedOutcome_treated,
    subCov_observedOutcome_control, Finset.card_compl, hcard]

end WeakLawsAndSlopes

/-! ### 2. Weak Convergence and Central Limit Theorems under CRE -/

section WeakConvergenceAndCLT

/-- Mean-free SRSWOR weak law for the sample mean deviation `subMean S (u k) - finPopMean (u k)`
under bounded population variance. -/
theorem tendstoInProb_subMean_sub_finPopMean
    {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {u : (k : ι) → U k → ℝ} {l : Filter ι} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hvar : ∀ᶠ k in l, finPopVar (u k) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (u k) - finPopMean (u k)) l 0 := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  refine tendstoInProb_of_variance_tendsto_zero (fun _ ↦ MemLp.of_discrete)
    (tendsto_const_nhds.congr fun k ↦ Eq.symm <| by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul, integral_subMean_uniformSubsetMeasure (hn1 k) (hnN k) (u k), sub_self])
    (squeeze_zero' (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
      ((tendsto_const_nhds (x := max C 0)).div_atTop hn_atTop))
  filter_upwards [hvar, hN.eventually (eventually_ge_atTop (2 : ℝ))] with k hk hkN
  rw [variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
    variance_subMean_uniformSubsetMeasure (by exact_mod_cast hkN) (hn1 k) (hnN k) (u k)]
  exact (mul_le_of_le_one_left (div_nonneg (finPopVar_nonneg _) (Nat.cast_nonneg _))
    (sub_le_self 1 (by positivity))).trans
    (div_le_div_of_nonneg_right (hk.trans (le_max_left C 0)) (Nat.cast_nonneg _))

/-- Mean-free SRSWOR weak law for the complement sample mean deviation
`subMean Sᶜ (u k) - finPopMean (u k)` under bounded population variance. -/
theorem tendstoInProb_subMean_compl_sub_finPopMean
    {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
    {n : ι → ℕ} {u : (k : ι) → U k → ℝ} {l : Filter ι} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hvar : ∀ᶠ k in l, finPopVar (u k) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean Sᶜ (u k) - finPopMean (u k)) l 0 := by
  have hm := tendstoInProb_iff.mp <| tendstoInProb_subMean_sub_finPopMean (U := U)
    (n := fun k ↦ Fintype.card (U k) - n k) (u := u)
    (fun k ↦ by have := hnN k; omega) (fun k ↦ Nat.sub_le _ _) hN hNn_atTop hvar
  refine tendstoInProb_iff.mpr fun ε hε ↦ (hm ε hε).congr fun k ↦ ?_
  rw [← map_compl_uniformSubsetMeasure (hnN k).le, Measure.real,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl

/-- Mean-free SRSWOR weak law for the treatment-control covariate mean difference
`subVecMean S (x k) - subVecMean Sᶜ (x k)` under bounded fourth (or second) moments. -/
theorem tendstoInProb_subVecMean_sub_compl
    {ι J : Type*} [Fintype J] {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
    {n : ι → ℕ} {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hvar : ∀ j, ∀ᶠ k in l, finPopVar (fun i ↦ x k i j) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecMean S (x k) - subVecMean Sᶜ (x k)) l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  refine tendstoInProb_pi_iff.mpr fun j ↦ ?_
  have h1 := tendstoInProb_subMean_sub_finPopMean hn1 (fun k ↦ (hnN k).le) hN hn_atTop (hvar j)
  have h0 := tendstoInProb_subMean_compl_sub_finPopMean hnN hN hNn_atTop (hvar j)
  refine (show tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (subMean S (fun i ↦ x k i j) - finPopMean (fun i ↦ x k i j)) -
        (subMean Sᶜ (fun i ↦ x k i j) - finPopMean (fun i ↦ x k i j))) l ((0 : J → ℝ) j) by
    simpa [Pi.zero_apply] using h1.sub h0).congr_ae
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦ by
      simp only [Pi.sub_apply, subVecMean_apply]; ring)

private lemma tendsto_sum_finset'' {ι κ E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {l : Filter ι} {f : κ → ι → E} {b : κ → E} (s : Finset κ)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_dotProduct_const_left {ι J : Type*} [Fintype J] {l : Filter ι}
    (γ : J → ℝ) {b : ι → J → ℝ} {b₀ : J → ℝ}
    (hb : ∀ j, Tendsto (fun k ↦ b k j) l (𝓝 (b₀ j))) :
    Tendsto (fun k ↦ γ ⬝ᵥ b k) l (𝓝 (γ ⬝ᵥ b₀)) :=
  tendsto_sum_finset'' Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hb j)

private lemma tendsto_mulVec_const_right {ι J K : Type*} [Fintype K] {l : Filter ι}
    {M : ι → Matrix J K ℝ} {M₀ : Matrix J K ℝ} (v : K → ℝ)
    (hM : ∀ j m, Tendsto (fun k ↦ M k j m) l (𝓝 (M₀ j m))) (j : J) :
    Tendsto (fun k ↦ (M k *ᵥ v) j) l (𝓝 ((M₀ *ᵥ v) j)) :=
  tendsto_sum_finset'' Finset.univ fun m _ ↦ (hM j m).mul tendsto_const_nhds

private lemma tendsto_limAdjustedVar_const {ι J : Type*} [Fintype J] {l : Filter ι}
    {S_seq : ι → Matrix J J ℝ} {S_lim : Matrix J J ℝ}
    {c_seq : ι → J → ℝ} {c_lim : J → ℝ} {v_seq : ι → ℝ} {v_lim : ℝ}
    (hS : ∀ j m, Tendsto (fun k ↦ S_seq k j m) l (𝓝 (S_lim j m)))
    (hc : ∀ j, Tendsto (fun k ↦ c_seq k j) l (𝓝 (c_lim j)))
    (hv : Tendsto v_seq l (𝓝 v_lim)) (γ : J → ℝ) :
    Tendsto (fun k ↦ limAdjustedVar (S_seq k) (c_seq k) (v_seq k) γ) l
      (𝓝 (limAdjustedVar S_lim c_lim v_lim γ)) := by
  simp only [limAdjustedVar_apply]
  exact (hv.sub ((tendsto_dotProduct_const_left γ hc).const_mul 2)).add
    (tendsto_dotProduct_const_left γ (tendsto_mulVec_const_right γ hS))

/-- Nonnegativity of `creAsyVar` evaluated at limiting adjusted variances and limiting adjusted
treatment-effect variance as a limit of finite-population CRE variances. -/
theorem creAsyVar_limAdjustedVar_nonneg_of_tendsto {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} [l.NeBot]
    {e₁ : ℝ} (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ} (γ₀ γ₁ : J → ℝ)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ creAsyVar (1 - e₁) e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γ₀)
      (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
      (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁) := by
  have hlim : Tendsto (fun k ↦ finPopCreVar (1 - e₁) e₁
      (adjustedOutcome (x k) (Y₀ k) γ₀) (adjustedOutcome (x k) (Y₁ k) γ₁)) l
      (𝓝 (creAsyVar (1 - e₁) e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γ₀)
        (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁))) := by
    simp_rw [finPopCreVar_apply, finPopVar_adjustedOutcome,
      finPopVar_indivTreatmentEffect_adjustedOutcome, creAsyVar_apply, limAdjustedTauVar_apply,
      limTauVar_apply]
    exact (((tendsto_limAdjustedVar_const hS_xx hS_xY0 hS_Y00 γ₀).const_mul (1 - e₁)⁻¹).add
      ((tendsto_limAdjustedVar_const hS_xx hS_xY1 hS_Y11 γ₁).const_mul e₁⁻¹)).sub
      (tendsto_limAdjustedVar_const hS_xx (fun j ↦ (hS_xY1 j).sub (hS_xY0 j))
        ((hS_Y11.sub (hS_Y10.const_mul 2)).add hS_Y00) (γ₁ - γ₀))
  refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  rw [finPopCreVar_eq_finPopVar_weighted (sub_pos.mpr he₁1) he₁0 (by ring)]
  exact finPopVar_nonneg _

private lemma eventually_finPopMean_coord_pow_four_le {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {x : (k : ι) → U k → (J → ℝ)}
    {l : Filter ι} {u₀ : ℝ}
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀) (j : J) :
    ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ u₀ :=
  hx4.mono fun k hk ↦ (by
    simp only [finPopMean_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
      (f := fun m : J ↦ x k i m ^ 4) (fun _ _ ↦ by positivity) (Finset.mem_univ j))
      (inv_nonneg.mpr (Nat.cast_nonneg _)) : _ ≤ _).trans hk

private lemma tendsto_max_centered_of_eventually_fourth_moment_bdd {ι : Type*}
    {U : ι → Type*} [∀ k, Fintype (U k)] {u : (k : ι) → U k → ℝ} {l : Filter ι} {C : ℝ}
    (hU : ∀ k, 1 ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hu4 : ∀ᶠ k in l, finPopMean (fun i ↦ u k i ^ 4) ≤ C) :
    ∃ M : ι → ℝ, (∀ k (i : U k), |u k i - finPopMean (u k)| ≤ M k) ∧
      Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := by
  classical
  let C' : ℝ := max C 0
  let u₀ : (k : ι) → U k → ℝ :=
    fun k i ↦ if finPopMean (fun i' ↦ u k i' ^ 4) ≤ C' then u k i else 0
  obtain ⟨M₀, hM₀_bd, hM₀_lim⟩ := tendsto_max_centered_sq_div_card_of_fourth_moment_bdd hU hN
    (u := u₀) (C := C') fun k ↦ by
      dsimp only [u₀]; split_ifs with h
      · exact h
      · simp [finPopMean_apply, C']
  let M : ι → ℝ := fun k ↦ if finPopMean (fun i' ↦ u k i' ^ 4) ≤ C' then M₀ k
    else ∑ i : U k, |u k i - finPopMean (u k)|
  refine ⟨M, fun k i ↦ ?_, hM₀_lim.congr' (hu4.mono fun k hk ↦ by
    dsimp only [M]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hk.trans (le_max_left C 0)) hn])⟩
  dsimp only [M]; split_ifs with h
  · simpa only [show u₀ k = u k from funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      using hM₀_bd k i
  · exact Finset.single_le_sum (f := fun i' : U k ↦ |u k i' - finPopMean (u k)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma subMean_adjustedOutcome {U J : Type*} [Fintype J] (S : Finset U)
    (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) :
    subMean S (adjustedOutcome x Y γ) = subMean S Y - subVecMean S x ⬝ᵥ γ := by
  simp only [subMean_apply, adjustedOutcome_apply, subVecMean_apply, dotProduct,
    Finset.sum_sub_distrib, mul_sub]
  congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, mul_assoc]

private lemma finPopMean_adjustedOutcome {U J : Type*} [Fintype U] [Fintype J]
    (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) :
    finPopMean (adjustedOutcome x Y γ) = finPopMean Y - finPopVecMean x ⬝ᵥ γ := by
  simp only [finPopMean_apply, adjustedOutcome_apply, finPopVecMean_apply, dotProduct,
    Finset.sum_sub_distrib, mul_sub]
  congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, mul_assoc]

private lemma finPopCov_dotProduct {U J : Type*} [Fintype U] [Fintype J]
    (u v : J → ℝ) (X Z : U → (J → ℝ)) :
    finPopCov (fun i ↦ u ⬝ᵥ X i) (fun i ↦ v ⬝ᵥ Z i) = u ⬝ᵥ (finPopVecCov X Z *ᵥ v) := by
  have hdiff : ∀ (a : J → ℝ) (W : U → (J → ℝ)) (i : U),
      a ⬝ᵥ W i - finPopMean (fun i' ↦ a ⬝ᵥ W i') =
        ∑ j : J, a j * (W i j - finPopMean (fun i' ↦ W i' j)) := fun a W i ↦ by
    have hm : finPopMean (fun i' ↦ a ⬝ᵥ W i') = ∑ j : J, a j * finPopMean (fun i' ↦ W i' j) := by
      simp only [finPopMean_apply, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; ring
    rw [hm, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [finPopCov_apply]; simp_rw [hdiff, Finset.sum_mul, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, finPopVecCov_apply, finPopCov_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mul_mul_transpose_mulVec {J K : Type*} [Fintype J] [Fintype K]
    (A B : Matrix K J ℝ) (M : Matrix J J ℝ) (t : K → ℝ) :
    t ⬝ᵥ ((A * M * Bᵀ) *ᵥ t) = (Aᵀ *ᵥ t) ⬝ᵥ (M *ᵥ (Bᵀ *ᵥ t)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma posSemidef_twoArm_cre_cov {ι J K : Type*} [Fintype J] [Finite K]
    {U : ι → Type*} [∀ k, Fintype (U k)] {Y₀ Y₁ : (k : ι) → U k → (J → ℝ)}
    {Γ₀ Γ₁ : Matrix K J ℝ} {l : Filter ι} [l.NeBot] {e₁ : ℝ} {S₀₀ S₁₁ S₁₀ : Matrix J J ℝ}
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (hS₀₀ : ∀ j m, Tendsto (fun k ↦ finPopVecVar (Y₀ k) j m) l (𝓝 (S₀₀ j m)))
    (hS₁₁ : ∀ j m, Tendsto (fun k ↦ finPopVecVar (Y₁ k) j m) l (𝓝 (S₁₁ j m)))
    (hS₁₀ : ∀ j m, Tendsto (fun k ↦ finPopVecCov (Y₁ k) (Y₀ k) j m) l (𝓝 (S₁₀ j m))) :
    (e₁⁻¹ • (Γ₁ * S₁₁ * Γ₁ᵀ) + (1 - e₁)⁻¹ • (Γ₀ * S₀₀ * Γ₀ᵀ) -
      (Γ₁ * S₁₁ * Γ₁ᵀ + Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ + Γ₀ * S₀₀ * Γ₀ᵀ)).PosSemidef := by
  let _ : Fintype K := Fintype.ofFinite K
  have hsymm : ∀ (W : (k : ι) → U k → (J → ℝ)) (S : Matrix J J ℝ),
      (∀ j m, Tendsto (fun k ↦ finPopVecVar (W k) j m) l (𝓝 (S j m))) → Sᵀ = S := fun W S hS ↦ by
    ext j m; exact tendsto_nhds_unique (hS m j) ((hS j m).congr fun _ ↦ by
      simp only [finPopVecVar_apply, finPopVecCov_apply, finPopCov_symm])
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      hsymm Y₀ S₀₀ hS₀₀, hsymm Y₁ S₁₁ hS₁₁]; abel
  · set u : J → ℝ := Γ₁ᵀ *ᵥ t; set v : J → ℝ := Γ₀ᵀ *ᵥ t
    have hZ0 : Tendsto (fun k ↦ finPopVar (fun i ↦ -(v ⬝ᵥ Y₀ k i))) l (𝓝 (v ⬝ᵥ (S₀₀ *ᵥ v))) := by
      simp_rw [show ∀ k, finPopVar (fun i ↦ -(v ⬝ᵥ Y₀ k i)) = v ⬝ᵥ (finPopVecVar (Y₀ k) *ᵥ v) from
        fun k ↦ by
          rw [finPopVar_apply, show (fun i ↦ -(v ⬝ᵥ Y₀ k i)) = fun i ↦ (-v) ⬝ᵥ Y₀ k i by
            ext i; simp, finPopCov_dotProduct, ← finPopVecVar_def]; simp [Matrix.mulVec_neg]]
      exact tendsto_dotProduct_const_left v (tendsto_mulVec_const_right v hS₀₀)
    have hZ1 : Tendsto (fun k ↦ finPopVar (fun i ↦ u ⬝ᵥ Y₁ k i)) l (𝓝 (u ⬝ᵥ (S₁₁ *ᵥ u))) := by
      simp_rw [show ∀ k, finPopVar (fun i ↦ u ⬝ᵥ Y₁ k i) = u ⬝ᵥ (finPopVecVar (Y₁ k) *ᵥ u) from
        fun k ↦ by rw [finPopVar_apply, finPopCov_dotProduct, ← finPopVecVar_def]]
      exact tendsto_dotProduct_const_left u (tendsto_mulVec_const_right u hS₁₁)
    have hZ10 : Tendsto (fun k ↦ finPopCov (fun i ↦ u ⬝ᵥ Y₁ k i) (fun i ↦ -(v ⬝ᵥ Y₀ k i))) l
        (𝓝 (-(u ⬝ᵥ (S₁₀ *ᵥ v)))) := by
      simp_rw [show ∀ k, finPopCov (fun i ↦ u ⬝ᵥ Y₁ k i) (fun i ↦ -(v ⬝ᵥ Y₀ k i)) =
          -(u ⬝ᵥ (finPopVecCov (Y₁ k) (Y₀ k) *ᵥ v)) from fun k ↦ by
        rw [show (fun i ↦ -(v ⬝ᵥ Y₀ k i)) = fun i ↦ (-v) ⬝ᵥ Y₀ k i by ext i; simp,
          finPopCov_dotProduct]; simp [Matrix.mulVec_neg]]
      exact (tendsto_dotProduct_const_left u (tendsto_mulVec_const_right v hS₁₀)).neg
    have hnn := limCreVarNeyman_nonneg_of_tendsto he₁0 he₁1 hZ0 hZ1 hZ10
    have htr : v ⬝ᵥ (S₁₀ᵀ *ᵥ u) = u ⬝ᵥ (S₁₀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hquad : star t ⬝ᵥ ((e₁⁻¹ • (Γ₁ * S₁₁ * Γ₁ᵀ) + (1 - e₁)⁻¹ • (Γ₀ * S₀₀ * Γ₀ᵀ) -
        (Γ₁ * S₁₁ * Γ₁ᵀ + Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ + Γ₀ * S₀₀ * Γ₀ᵀ)) *ᵥ t) =
        limCreVarNeyman (1 - e₁) e₁ (v ⬝ᵥ (S₀₀ *ᵥ v)) (u ⬝ᵥ (S₁₁ *ᵥ u))
          (-(u ⬝ᵥ (S₁₀ *ᵥ v))) := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_mul_mul_transpose_mulVec, limCreVarNeyman_apply, creAsyVar_apply,
        limTauVar_apply]
      rw [show Γ₁ᵀ *ᵥ t = u from rfl, show Γ₀ᵀ *ᵥ t = v from rfl, htr]; ring
    linarith

private lemma tendstoInDistribution_gaussianReal_congr_var {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ι) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {X : (k : ι) → Ω k → ℝ} {l : Filter ι} {v₁ v₂ : ℝ} {hv₁ : 0 ≤ v₁} {hv₂ : 0 ≤ v₂}
    (hX : @TendstoInDistribution ι ℝ ℝ Ω _ _ _ _ _ X l (id : ℝ → ℝ) P _
      (gaussianReal 0 ⟨v₁, hv₁⟩) (instIsProbabilityMeasureGaussianReal _ _)) (hv : v₁ = v₂) :
    @TendstoInDistribution ι ℝ ℝ Ω _ _ _ _ _ X l (id : ℝ → ℝ) P _
      (gaussianReal 0 ⟨v₂, hv₂⟩) (instIsProbabilityMeasureGaussianReal _ _) := by
  let _ := instIsProbabilityMeasureGaussianReal 0 ⟨v₁, hv₁⟩
  let _ := instIsProbabilityMeasureGaussianReal 0 ⟨v₂, hv₂⟩
  have hmeas : (gaussianReal 0 ⟨v₁, hv₁⟩).map id = (gaussianReal 0 ⟨v₂, hv₂⟩).map id := by
    rw [Measure.map_id, Measure.map_id]; exact congrArg (gaussianReal 0) (Subtype.ext hv)
  have hpm : (⟨(gaussianReal 0 ⟨v₁, hv₁⟩).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 ⟨v₂, hv₂⟩).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmeas
  exact ⟨hX.forall_aemeasurable, aemeasurable_id, hpm ▸ hX.tendsto⟩

private lemma tendstoInDistribution_of_eq_on_good_event {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] {n : ι → ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    {X Y : (k : ι) → Finset (U k) → ℝ} {v : ℝ≥0} {P : (k : ι) → Finset (U k) → Prop}
    (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hY : @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _ Y l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k))
      (gaussianReal 0 v) (instIsProbabilityMeasureGaussianReal _ _))
    (hbad : Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ P k S}) l (𝓝 0))
    (heq : ∀ k (S : Finset (U k)), S.card = n k → P k S → X k S = Y k S) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _ X l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k))
      (gaussianReal 0 v) (instIsProbabilityMeasureGaussianReal _ _) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  let _ := instIsProbabilityMeasureGaussianReal 0 v
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hY
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hbad
  have hcard0 : (uniformSubsetMeasure (U k) (n k)).real {S : Finset (U k) | S.card ≠ n k} = 0 := by
    rw [Measure.real, ae_iff.mp (ae_card_eq_uniformSubsetMeasure (U := U k) (n := n k))]; simp
  have hsub : {S : Finset (U k) | ε ≤ dist (X k S) (Y k S)} ⊆
      {S : Finset (U k) | S.card ≠ n k} ∪ {S : Finset (U k) | ¬ P k S} := by
    intro S hS; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    simp only [Set.mem_ofPred_eq, heq k S hnot.1 hnot.2, dist_self] at hS; linarith
  simpa only [hcard0, zero_add] using
    (measureReal_mono (μ := uniformSubsetMeasure (U k) (n k)) hsub).trans
      (measureReal_union_le _ _)

/-- **Master CRE Central Limit Theorem with consistent regression-adjustment slopes**: under
complete randomization, `1 ≤ n k < N k`, `N k → ∞`, `n k / N k → e₁ ∈ (0, 1)`, converging
finite-population second moments, eventually bounded fourth moments, and slope estimators
`γHat₁ →ₚ γ₁`, `γHat₀ →ₚ γ₀`, the scaled linearly adjusted difference-in-means estimator converges
in distribution to a centered real Gaussian law with limiting CRE adjusted variance. -/
theorem tendstoInDistribution_diffInMeans_sub_dotProduct {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₁ γHat₀ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₁ γ₀ : J → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 u₀ : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ u₀)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ u₀)
    (hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₁ l γ₁)
    (hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₀ l γ₀) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (observedDiffInMeans S (observedOutcome S (Y₀ k) (Y₁ k)) -
          (subVecMean S (x k) - finPopVecMean (x k)) ⬝ᵥ γHat₁ k S +
          (subVecMean Sᶜ (x k) - finPopVecMean (x k)) ⬝ᵥ γHat₀ k S -
          finPopATE (Y₀ k) (Y₁ k)))
      l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 ⟨creAsyVar (1 - e₁) e₁
        (limAdjustedVar S_xx S_xY0 S_Y00 γ₀) (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁),
        creAsyVar_limAdjustedVar_nonneg_of_tendsto he₁0 he₁1 γ₀ γ₁
          hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10⟩)
      (instIsProbabilityMeasureGaussianReal _ _) := by
  classical
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have hU1 : ∀ k, 1 ≤ Fintype.card (U k) := fun k ↦ by have := hn1 k; have := hnN k; omega
  have hSxx_symm : S_xxᵀ = S_xx := by
    ext j m; exact tendsto_nhds_unique (hS_xx m j) ((hS_xx j m).congr fun _ ↦ by
      simp only [finPopVecVar_apply, finPopVecCov_apply, finPopCov_symm])
  let Z : ((k : ι) → U k → ℝ) → (J → ℝ) → (k : ι) → U k → (Fin 1 ⊕ J → ℝ) :=
    fun Y γ k i ↦ Sum.elim (fun _ : Fin 1 ↦ adjustedOutcome (x k) (Y k) γ i) (x k i)
  let Z₀ := Z Y₀ γ₀; let Z₁ := Z Y₁ γ₁
  let Γ₁ : Matrix (Fin 1 ⊕ (J ⊕ J)) (Fin 1 ⊕ J) ℝ := Matrix.of fun c a ↦ match c, a with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inr (Sum.inl j), Sum.inr m => if j = m then 1 else 0
    | _, _ => 0
  let Γ₀ : Matrix (Fin 1 ⊕ (J ⊕ J)) (Fin 1 ⊕ J) ℝ := Matrix.of fun c a ↦ match c, a with
    | Sum.inl _, Sum.inl _ => -1
    | Sum.inr (Sum.inr j), Sum.inr m => if j = m then 1 else 0
    | _, _ => 0
  let Sblk : (J → ℝ) → ℝ → (J → ℝ) → Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) ℝ :=
    fun S_xY S_YY γ ↦ Matrix.of fun a b ↦ match a, b with
      | Sum.inl _, Sum.inl _ => limAdjustedVar S_xx S_xY S_YY γ
      | Sum.inl _, Sum.inr j => (S_xY - S_xx *ᵥ γ) j
      | Sum.inr j, Sum.inl _ => (S_xY - S_xx *ᵥ γ) j
      | Sum.inr j, Sum.inr m => S_xx j m
  let S₀₀ := Sblk S_xY0 S_Y00 γ₀; let S₁₁ := Sblk S_xY1 S_Y11 γ₁
  let S₁₀ : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) ℝ := Matrix.of fun a b ↦ match a, b with
    | Sum.inl _, Sum.inl _ => S_Y10 - γ₁ ⬝ᵥ S_xY0 - γ₀ ⬝ᵥ S_xY1 + γ₁ ⬝ᵥ (S_xx *ᵥ γ₀)
    | Sum.inl _, Sum.inr j => (S_xY1 - S_xx *ᵥ γ₁) j
    | Sum.inr j, Sum.inl _ => (S_xY0 - S_xx *ᵥ γ₀) j
    | Sum.inr j, Sum.inr m => S_xx j m
  have hcov_adj_x : ∀ (Y : (k : ι) → U k → ℝ) (S_xY : J → ℝ) (γ : J → ℝ),
      (∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y k)) l (𝓝 (S_xY j))) →
      ∀ j, Tendsto (fun k ↦ finPopCov (adjustedOutcome (x k) (Y k) γ) (fun i ↦ x k i j)) l
        (𝓝 ((S_xY - S_xx *ᵥ γ) j)) := fun Y S_xY γ hS_xY j ↦ by
    have hEq : ∀ k, finPopCov (adjustedOutcome (x k) (Y k) γ) (fun i ↦ x k i j) =
        finPopCov (fun i ↦ x k i j) (Y k) - γ ⬝ᵥ (fun m ↦ finPopVecVar (x k) m j) := fun k ↦ by
      have h := finPopCov_adjustedOutcome (x k) (fun i ↦ x k i j) (Y k) 0 γ
      rw [show adjustedOutcome (x k) (fun i ↦ x k i j) 0 = fun i ↦ x k i j from
        funext fun _ ↦ by simp [adjustedOutcome_apply], finPopCov_symm (Y k)] at h
      simpa only [zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, sub_zero, add_zero,
        finPopVecVar_apply, finPopVecCov_apply] using h
    simp_rw [hEq]
    have hlim : γ ⬝ᵥ (fun m ↦ S_xx m j) = (S_xx *ᵥ γ) j := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsym := congr_fun (congr_fun hSxx_symm j) m
      simp only [Matrix.transpose_apply] at hsym; rw [hsym, mul_comm]
    exact (hS_xY j).sub (hlim ▸ tendsto_dotProduct_const_left γ fun m ↦ hS_xx m j)
  have hS_diag : ∀ (Y : (k : ι) → U k → ℝ) (S_xY : J → ℝ) (S_YY : ℝ) (γ : J → ℝ),
      (∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y k)) l (𝓝 (S_xY j))) →
      Tendsto (fun k ↦ finPopVar (Y k)) l (𝓝 S_YY) →
      ∀ a b, Tendsto (fun k ↦ finPopVecVar (Z Y γ k) a b) l (𝓝 (Sblk S_xY S_YY γ a b)) := by
    intro Y S_xY S_YY γ hS_xY hS_YY a b; rcases a with _ | j <;> rcases b with _ | m
    · simpa only [Z, Sblk, finPopVecVar_apply, finPopVecCov_apply, Sum.elim_inl, Matrix.of_apply,
        ← finPopVar_apply, finPopVar_adjustedOutcome] using
        tendsto_limAdjustedVar_const hS_xx hS_xY hS_YY γ
    · simpa only [Z, Sblk, finPopVecVar_apply, finPopVecCov_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply] using hcov_adj_x Y S_xY γ hS_xY m
    · simpa only [Z, Sblk, finPopVecVar_apply, finPopVecCov_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply, finPopCov_symm] using hcov_adj_x Y S_xY γ hS_xY j
    · simpa only [Z, Sblk, finPopVecVar_apply, finPopVecCov_apply, Sum.elim_inr,
        Matrix.of_apply] using hS_xx j m
  have hS₀₀_lim := hS_diag Y₀ S_xY0 S_Y00 γ₀ hS_xY0 hS_Y00
  have hS₁₁_lim := hS_diag Y₁ S_xY1 S_Y11 γ₁ hS_xY1 hS_Y11
  have hS₁₀_lim : ∀ a b, Tendsto (fun k ↦ finPopVecCov (Z₁ k) (Z₀ k) a b) l (𝓝 (S₁₀ a b)) := by
    rintro (_ | j) (_ | m)
    · simp only [Z₁, Z₀, Z, S₁₀, finPopVecCov_apply, Sum.elim_inl, Matrix.of_apply,
        finPopCov_adjustedOutcome]
      exact ((hS_Y10.sub (tendsto_dotProduct_const_left γ₁ hS_xY0)).sub
        (tendsto_dotProduct_const_left γ₀ hS_xY1)).add
        (tendsto_dotProduct_const_left γ₁ (tendsto_mulVec_const_right γ₀ hS_xx))
    · simpa only [Z₁, Z₀, Z, S₁₀, finPopVecCov_apply, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply]
        using hcov_adj_x Y₁ S_xY1 γ₁ hS_xY1 m
    · simpa only [Z₁, Z₀, Z, S₁₀, finPopVecCov_apply, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply,
        finPopCov_symm] using hcov_adj_x Y₀ S_xY0 γ₀ hS_xY0 j
    · simpa only [Z₁, Z₀, Z, S₁₀, finPopVecVar_apply, finPopVecCov_apply, Sum.elim_inr,
        Matrix.of_apply] using hS_xx j m
  have hMx : ∀ j : J, ∃ M : ι → ℝ,
      (∀ k (i : U k), |x k i j - finPopVecMean (x k) j| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := fun j ↦ by
    simpa only [finPopVecMean_apply] using tendsto_max_centered_of_eventually_fourth_moment_bdd
      hU1 hN (eventually_finPopMean_coord_pow_four_le hx4 j)
  choose Mx hMx_bd hMx_lim using hMx
  have hM_vec : ∀ (Y : (k : ι) → U k → ℝ) (γ : J → ℝ),
      (∀ᶠ k in l, finPopMean (fun i ↦ Y k i ^ 4) ≤ u₀) →
      ∀ a : Fin 1 ⊕ J, ∃ M : ι → ℝ,
        (∀ k (i : U k), |Z Y γ k i a - finPopVecMean (Z Y γ k) a| ≤ M k) ∧
          Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := by
    intro Y γ hY4 a; rcases a with _ | j
    · obtain ⟨MY, hMY_bd, hMY_lim⟩ :=
        tendsto_max_centered_of_eventually_fourth_moment_bdd hU1 hN hY4
      refine ⟨fun k ↦ MY k + ∑ j : J, |γ j| * Mx j k, fun k i ↦ ?_, ?_⟩
      · simp only [Z, finPopVecMean_apply, Sum.elim_inl]
        have hdiff : adjustedOutcome (x k) (Y k) γ i -
            finPopMean (adjustedOutcome (x k) (Y k) γ) =
            (Y k i - finPopMean (Y k)) - ∑ j : J, γ j * (x k i j - finPopVecMean (x k) j) := by
          rw [adjustedOutcome_apply, finPopMean_adjustedOutcome]
          have hs : x k i ⬝ᵥ γ - finPopVecMean (x k) ⬝ᵥ γ =
              ∑ j : J, γ j * (x k i j - finPopVecMean (x k) j) := by
            simp only [dotProduct]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
        rw [hdiff]
        exact (abs_sub _ _).trans (add_le_add (hMY_bd k i) <|
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMx_bd j k i) (abs_nonneg _))
      · have hsum_lim : Tendsto (fun k ↦
            ∑ j : J, |γ j| * (Mx j k / Real.sqrt (Fintype.card (U k) : ℝ))) l (𝓝 0) := by
          simpa using tendsto_sum_finset'' Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hMx_lim j)
        refine (show Tendsto (fun k ↦ MY k / Real.sqrt (Fintype.card (U k) : ℝ) +
            ∑ j : J, |γ j| * (Mx j k / Real.sqrt (Fintype.card (U k) : ℝ))) l (𝓝 0) by
          simpa using hMY_lim.add hsum_lim).congr fun k ↦ ?_
        rw [add_div, Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact ⟨Mx j, fun k i ↦ by
        simpa only [Z, finPopVecMean_apply, Sum.elim_inr] using hMx_bd j k i, hMx_lim j⟩
  have hclt := tendstoInDistribution_twoArm_cre_multivariateGaussian (Γ₀ := Γ₀) (Γ₁ := Γ₁)
    hn1 hnN he₁0 he₁1 he₁ hS₀₀_lim hS₁₁_lim hS₁₀_lim (hM_vec Y₀ γ₀ hY0_4) (hM_vec Y₁ γ₁ hY1_4)
  let V : Matrix (Fin 1 ⊕ (J ⊕ J)) (Fin 1 ⊕ (J ⊕ J)) ℝ :=
    e₁⁻¹ • (Γ₁ * S₁₁ * Γ₁ᵀ) + (1 - e₁)⁻¹ • (Γ₀ * S₀₀ * Γ₀ᵀ) -
      (Γ₁ * S₁₁ * Γ₁ᵀ + Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ + Γ₀ * S₀₀ * Γ₀ᵀ)
  have hV_psd : V.PosSemidef :=
    posSemidef_twoArm_cre_cov he₁0 he₁1 hS₀₀_lim hS₁₁_lim hS₁₀_lim
  let g : EuclideanSpace ℝ (Fin 1 ⊕ (J ⊕ J)) × ((J → ℝ) × (J → ℝ)) → ℝ := fun p ↦
    p.1.ofLp (Sum.inl 0) -
      (∑ j : J, p.1.ofLp (Sum.inr (Sum.inl j)) * (p.2.1 j - γ₁ j)) +
      (∑ j : J, p.1.ofLp (Sum.inr (Sum.inr j)) * (p.2.2 j - γ₀ j))
  have hg_cont : Continuous g := by
    have hc : ∀ c, Continuous (fun p :
        EuclideanSpace ℝ (Fin 1 ⊕ (J ⊕ J)) × ((J → ℝ) × (J → ℝ)) ↦ p.1.ofLp c) :=
      fun c ↦ (PiLp.continuous_apply 2 _ c).comp continuous_fst
    exact ((hc (Sum.inl 0)).sub (continuous_finsetSum _ fun j _ ↦ (hc _).mul
      (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).sub continuous_const))).add
      (continuous_finsetSum _ fun j _ ↦ (hc _).mul
        (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).sub continuous_const))
  have hproj := hclt.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (γ₁, γ₀))
    (W := fun k S ↦ (γHat₁ k S, γHat₀ k S)) hg_cont
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (tendstoInProb_iff.mp (hγ1.prodMk hγ0))
  have hX_eq : (fun k S ↦ g (Real.sqrt (Fintype.card (U k) : ℝ) •
        WithLp.toLp 2 (Γ₁ *ᵥ (subVecMean S (Z₁ k) - finPopVecMean (Z₁ k)) +
          Γ₀ *ᵥ (subVecMean Sᶜ (Z₀ k) - finPopVecMean (Z₀ k))),
        (γHat₁ k S, γHat₀ k S))) =
      fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (observedDiffInMeans S (observedOutcome S (Y₀ k) (Y₁ k)) -
          (subVecMean S (x k) - finPopVecMean (x k)) ⬝ᵥ γHat₁ k S +
          (subVecMean Sᶜ (x k) - finPopVecMean (x k)) ⬝ᵥ γHat₀ k S -
          finPopATE (Y₀ k) (Y₁ k)) := funext fun k ↦ funext fun S ↦ by
    have h0 : (Γ₁ *ᵥ (subVecMean S (Z₁ k) - finPopVecMean (Z₁ k)) +
          Γ₀ *ᵥ (subVecMean Sᶜ (Z₀ k) - finPopVecMean (Z₀ k))) (Sum.inl 0) =
        (subMean S (Y₁ k) - subVecMean S (x k) ⬝ᵥ γ₁ -
          (finPopMean (Y₁ k) - finPopVecMean (x k) ⬝ᵥ γ₁)) -
        (subMean Sᶜ (Y₀ k) - subVecMean Sᶜ (x k) ⬝ᵥ γ₀ -
          (finPopMean (Y₀ k) - finPopVecMean (x k) ⬝ᵥ γ₀)) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Γ₁, Γ₀, Matrix.of_apply, one_mul, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
        Pi.sub_apply, subVecMean_apply, finPopVecMean_apply, Z₁, Z₀, Z, Sum.elim_inl,
        subMean_adjustedOutcome, finPopMean_adjustedOutcome]; ring
    have h1 : ∀ j : J, (Γ₁ *ᵥ (subVecMean S (Z₁ k) - finPopVecMean (Z₁ k)) +
          Γ₀ *ᵥ (subVecMean Sᶜ (Z₀ k) - finPopVecMean (Z₀ k))) (Sum.inr (Sum.inl j)) =
        subVecMean S (x k) j - finPopVecMean (x k) j := fun j ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Γ₁, Γ₀, Z₁, Z₀, Z]
    have h2 : ∀ j : J, (Γ₁ *ᵥ (subVecMean S (Z₁ k) - finPopVecMean (Z₁ k)) +
          Γ₀ *ᵥ (subVecMean Sᶜ (Z₀ k) - finPopVecMean (Z₀ k))) (Sum.inr (Sum.inr j)) =
        subVecMean Sᶜ (x k) j - finPopVecMean (x k) j := fun j ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Γ₁, Γ₀, Z₁, Z₀, Z]
    have hdot_alg : ∀ (a b c d : J → ℝ) (s : ℝ),
        ∑ j : J, s * (a j - b j) * (c j - d j) =
          s * ((∑ j : J, (a j - b j) * c j) - ((∑ j : J, a j * d j) - ∑ j : J, b j * d j)) :=
      fun a b c d s ↦ by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [g, PiLp.smul_apply, smul_eq_mul, h0, h1, h2,
      observedDiffInMeans_observedOutcome, creDiffInMeans_apply, finPopATE_apply, dotProduct,
      Pi.sub_apply, hdot_alg]; ring
  rw [hX_eq] at hproj
  have hV_00 : V (Sum.inl 0) (Sum.inl 0) =
      creAsyVar (1 - e₁) e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γ₀)
        (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁) := by
    have hsym_dot : γ₀ ⬝ᵥ (S_xx *ᵥ γ₁) = γ₁ ⬝ᵥ (S_xx *ᵥ γ₀) := by
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, hSxx_symm, Matrix.dotProduct_mulVec]
    simp only [V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Γ₁, Γ₀, S₁₁, S₀₀, Sblk, S₁₀, Matrix.of_apply, one_mul, neg_mul, mul_one, mul_neg, zero_mul,
      mul_zero, neg_zero, Finset.sum_const_zero, add_zero, creAsyVar_apply,
      limAdjustedTauVar_apply, limAdjustedVar_apply, limTauVar_apply, sub_dotProduct,
      dotProduct_sub, Matrix.mulVec_sub]
    rw [hsym_dot]; ring
  have hv_nn := creAsyVar_limAdjustedVar_nonneg_of_tendsto he₁0 he₁1 γ₀ γ₁
    hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10
  let _ := instIsProbabilityMeasureGaussianReal 0 ⟨creAsyVar (1 - e₁) e₁
    (limAdjustedVar S_xx S_xY0 S_Y00 γ₀) (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
    (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁), hv_nn⟩
  have hmap : (multivariateGaussian 0 V).map (fun z :
        EuclideanSpace ℝ (Fin 1 ⊕ (J ⊕ J)) ↦ g (id z, (γ₁, γ₀))) =
      (gaussianReal 0 ⟨creAsyVar (1 - e₁) e₁
        (limAdjustedVar S_xx S_xY0 S_Y00 γ₀) (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁), hv_nn⟩).map id := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (J ⊕ J)) ↦ g (id z, (γ₁, γ₀))) =
        fun z ↦ z.ofLp (Sum.inl 0) by ext z; simp [g], Measure.map_id,
      (measurePreserving_eval_multivariateGaussian hV_psd (i := Sum.inl 0)).map_eq]
    refine congrArg₂ gaussianReal (by simp) (NNReal.coe_injective ?_)
    rw [Real.coe_toNNReal _ (hV_00.symm ▸ hv_nn)]; exact hV_00
  have hpm : (⟨(multivariateGaussian 0 V).map (fun z ↦ g (id z, (γ₁, γ₀))), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 ⟨creAsyVar (1 - e₁) e₁
        (limAdjustedVar S_xx S_xY0 S_Y00 γ₀) (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁), hv_nn⟩).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hproj.forall_aemeasurable, aemeasurable_id, hpm ▸ hproj.tendsto⟩

/-- **Asymptotic normality of the Neyman OLS treatment-effect estimator under CRE**: under
`1 ≤ n k < N k`, `N k → ∞`, `n k / N k → e₁ ∈ (0, 1)`, converging second moments `S_Y00, S_Y11,
S_Y10`, and eventually bounded fourth moments, `√(N k) * (τ̂_N - τ)` converges in distribution to
`gaussianReal 0 ⟨limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10, _⟩`. -/
theorem tendstoInDistribution_neymanEstimate {ι : Type*}
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {Y₀ Y₁ : (k : ι) → U k → ℝ} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {e₁ S_Y00 S_Y11 S_Y10 u₀ : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10))
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ u₀)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ u₀) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (neymanEstimate S (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
      l (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 ⟨limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10,
        limCreVarNeyman_nonneg_of_tendsto he₁0 he₁1 hS_Y00 hS_Y11 hS_Y10⟩)
      (instIsProbabilityMeasureGaussianReal _ _) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have hbase := tendstoInDistribution_gaussianReal_congr_var
    (hv₂ := limCreVarNeyman_nonneg_of_tendsto he₁0 he₁1 hS_Y00 hS_Y11 hS_Y10)
    (tendstoInDistribution_diffInMeans_sub_dotProduct (J := Fin 0)
      (x := fun _ _ ↦ Fin.elim0) (S_xx := 0) (S_xY0 := 0) (S_xY1 := 0)
      (γHat₁ := fun _ _ ↦ 0) (γHat₀ := fun _ _ ↦ 0) (γ₁ := 0) (γ₀ := 0) (u₀ := max u₀ 0)
      hn1 hnN hN he₁0 he₁1 he₁ (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
      hS_Y00 hS_Y11 hS_Y10
      (Eventually.of_forall fun _ ↦ by simp [finPopMean_apply, le_max_right u₀ 0])
      (hY0_4.mono fun _ hk ↦ hk.trans (le_max_left u₀ 0))
      (hY1_4.mono fun _ hk ↦ hk.trans (le_max_left u₀ 0))
      (tendstoInProb_const _ _ 0) (tendstoInProb_const _ _ 0))
    (by simp [limCreVarNeyman_apply])
  refine tendstoInDistribution_of_eq_on_good_event (P := fun _ _ ↦ True)
    (fun k ↦ (hnN k).le) hbase (by simp) fun k S hcard _ ↦ ?_
  rw [neymanEstimate_eq_observedDiffInMeans (Finset.card_pos.mp (by rw [hcard]; exact hn1 k))
    (Finset.card_pos.mp (by rw [Finset.card_compl, hcard]; have := hnN k; omega))]; simp

/-- **Asymptotic normality of the Fisher additive covariate-adjusted OLS estimator under CRE**:
under `S_xx.PosDef`, converging second moments, and eventually bounded fourth moments,
`√(N k) * (τ̂_F - τ)` converges in distribution to
`gaussianReal 0 ⟨limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10, _⟩`. -/
theorem tendstoInDistribution_fisherEstimate {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 u₀ : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ u₀)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ u₀) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (fisherEstimate S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
      l (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 ⟨limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10,
        limCreVarFisher_nonneg_of_tendsto he₁0 he₁1 hS_xx_pos hS_xx hS_xY0 hS_xY1
          hS_Y00 hS_Y11 hS_Y10⟩)
      (instIsProbabilityMeasureGaussianReal _ _) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have hx4_j := eventually_finPopMean_coord_pow_four_le hx4
  have hγF := tendstoInProb_fisherSampleSlope hn1 hnN hN he₁0 he₁1 he₁ hS_xx_pos
    hS_xx hS_xY0 hS_xY1 hx4_j hY0_4 hY1_4
  have hbase := tendstoInDistribution_gaussianReal_congr_var
    (hv₂ := limCreVarFisher_nonneg_of_tendsto he₁0 he₁1 hS_xx_pos hS_xx hS_xY0 hS_xY1
      hS_Y00 hS_Y11 hS_Y10)
    (tendstoInDistribution_diffInMeans_sub_dotProduct hn1 hnN hN he₁0 he₁1 he₁
      hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10 hx4 hY0_4 hY1_4 hγF hγF)
    (by simp [limCreVarFisher_apply])
  refine tendstoInDistribution_of_eq_on_good_event
    (P := fun k S ↦ IsUnit (pooledSubVecCov S (x k)).det) (fun k ↦ (hnN k).le) hbase
    (tendsto_measureReal_not_isUnit_det_pooledSubVecCov hn1 hnN hN he₁0 he₁1 he₁
      hS_xx_pos hS_xx hx4_j) fun k S hcard hdet ↦ ?_
  congr 1
  rw [fisherEstimate_eq_diffInMeans_sub (Finset.card_pos.mp (by rw [hcard]; exact hn1 k))
    (Finset.card_pos.mp (by rw [Finset.card_compl, hcard]; have := hnN k; omega)) hdet]
  simp only [sub_dotProduct]; ring

/-- **Asymptotic normality of the Lin fully interacted covariate-adjusted OLS estimator under
CRE**: under `S_xx.PosDef`, converging second moments, and eventually bounded fourth moments,
`√(N k) * (τ̂_L - τ)` converges in distribution to
`gaussianReal 0 ⟨limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10, _⟩`. -/
theorem tendstoInDistribution_linEstimate {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 u₀ : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ u₀)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ u₀) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (linEstimate S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
      l (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 ⟨limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10,
        limCreVarLin_nonneg_of_tendsto he₁0 he₁1 hS_xx_pos hS_xx hS_xY0 hS_xY1
          hS_Y00 hS_Y11 hS_Y10⟩)
      (instIsProbabilityMeasureGaussianReal _ _) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, _, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio hnN hN he₁0 he₁1 he₁
  have hx4_j := eventually_finPopMean_coord_pow_four_le hx4
  have hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subOlsSlope S (x k) (observedOutcome S (Y₀ k) (Y₁ k))) l
      (limOlsSlope S_xx S_xY1) :=
    (tendstoInProb_subOlsSlope_treated hn1 (fun k ↦ (hnN k).le) hN hn_atTop hS_xx_pos
      hS_xx hS_xY1 hx4_j hY1_4).congr_ae (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦
        by simp only [subOlsSlope_def, subCov_observedOutcome_treated])
  have hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subOlsSlope Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k))) l
      (limOlsSlope S_xx S_xY0) :=
    (tendstoInProb_subOlsSlope_control hnN hN hNn_atTop hS_xx_pos
      hS_xx hS_xY0 hx4_j hY0_4).congr_ae (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦
        by simp only [subOlsSlope_def, subCov_observedOutcome_control])
  have hbase := tendstoInDistribution_gaussianReal_congr_var
    (hv₂ := limCreVarLin_nonneg_of_tendsto he₁0 he₁1 hS_xx_pos hS_xx hS_xY0 hS_xY1
      hS_Y00 hS_Y11 hS_Y10)
    (tendstoInDistribution_diffInMeans_sub_dotProduct hn1 hnN hN he₁0 he₁1 he₁
      hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10 hx4 hY0_4 hY1_4 hγ1 hγ0)
    (by rw [limCreVarLin_apply])
  have hbad : Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ (IsUnit (subVecCov S (x k) (x k)).det ∧
        IsUnit (subVecCov Sᶜ (x k) (x k)).det)}) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦
      (measureReal_mono (μ := uniformSubsetMeasure (U k) (n k))
        (s₂ := {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det} ∪
          {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}) fun S hS ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_and_or] at hS ⊢; exact hS).trans
        (measureReal_union_le _ _)) (by
      simpa using (tendsto_measureReal_not_isUnit_det_subVecCov hn1 (fun k ↦ (hnN k).le)
        hN hn_atTop hS_xx_pos hS_xx hx4_j).add
        (tendsto_measureReal_not_isUnit_det_subVecCov_compl hnN hN hNn_atTop
          hS_xx_pos hS_xx hx4_j))
  refine tendstoInDistribution_of_eq_on_good_event
    (P := fun k S ↦ IsUnit (subVecCov S (x k) (x k)).det ∧
      IsUnit (subVecCov Sᶜ (x k) (x k)).det)
    (fun k ↦ (hnN k).le) hbase hbad fun k S hcard ⟨hdetS, hdetSc⟩ ↦ ?_
  congr 1
  rw [linEstimate_eq_arm_diff (Finset.card_pos.mp (by rw [hcard]; exact hn1 k))
    (Finset.card_pos.mp (by rw [Finset.card_compl, hcard]; have := hnN k; omega)) hdetS hdetSc,
    observedDiffInMeans_apply]; ring

end WeakConvergenceAndCLT

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma sum_fin_four_mul {m : ℕ} (f : Fin 4 → ℝ) :
    ∑ i : Fin (4 * m), f (finProdFinEquiv.symm i).1 = (m : ℝ) * ∑ a : Fin 4, f a := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin 4 × Fin m ↦ f p.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]

/-- Concrete unconditional non-vacuity witness on `U k = Fin (4 * (k + 2))`, `n k = k + 2`
(`e₁ = 1 / 4`), and `J = Fin 2` realizing all CRE CLT hypotheses simultaneously with
`S_xx.PosDef`, `0 < v_L < v_N`, `v_L < v_F`, and asymptotic normality of the Neyman, Fisher,
and Lin estimators. -/
theorem exists_regressionAdjustmentCLT_witness :
    ∃ (x : (k : ℕ) → Fin (4 * (k + 2)) → (Fin 2 → ℝ))
      (Y₀ Y₁ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ)
      (S_xx : Matrix (Fin 2) (Fin 2) ℝ) (S_xY0 S_xY1 : Fin 2 → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ)
      (hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (4 * (k + 2))))
      (hvN : 0 ≤ limCreVarNeyman (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_Y00 S_Y11 S_Y10)
      (hvF : 0 ≤ limCreVarFisher (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1
        S_Y00 S_Y11 S_Y10)
      (hvL : 0 ≤ limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10),
      S_xx.PosDef ∧
      0 < limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 ∧
      limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 <
        limCreVarNeyman (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_Y00 S_Y11 S_Y10 ∧
      limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 <
        limCreVarFisher (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun k ↦ Finset (Fin (4 * (k + 2)))) _ _ _ _ _
        (fun k S ↦ Real.sqrt (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          (neymanEstimate S (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
        atTop (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
        (gaussianReal 0 ⟨limCreVarNeyman (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_Y00 S_Y11 S_Y10, hvN⟩)
        (instIsProbabilityMeasureGaussianReal _ _) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun k ↦ Finset (Fin (4 * (k + 2)))) _ _ _ _ _
        (fun k S ↦ Real.sqrt (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          (fisherEstimate S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
        atTop (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
        (gaussianReal 0 ⟨limCreVarFisher (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1
          S_Y00 S_Y11 S_Y10, hvF⟩) (instIsProbabilityMeasureGaussianReal _ _) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun k ↦ Finset (Fin (4 * (k + 2)))) _ _ _ _ _
        (fun k S ↦ Real.sqrt (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          (linEstimate S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) - finPopATE (Y₀ k) (Y₁ k)))
        atTop (id : ℝ → ℝ) (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
        (gaussianReal 0 ⟨limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1
          S_Y00 S_Y11 S_Y10, hvL⟩) (instIsProbabilityMeasureGaussianReal _ _) := by
  let w₀ : Fin 4 → ℝ := ![-1, -1, 1, 1]
  let w₁ : Fin 4 → ℝ := ![-1, 1, -1, 1]
  let w₂ : Fin 4 → ℝ := ![1, -1, -1, 1]
  let y₀ : Fin 4 → ℝ := fun a ↦ 2 * w₀ a + w₂ a
  let y₁ : Fin 4 → ℝ := fun a ↦ w₁ a + w₂ a
  let x : (k : ℕ) → Fin (4 * (k + 2)) → (Fin 2 → ℝ) :=
    fun _ i j ↦ if j = 0 then w₀ (finProdFinEquiv.symm i).1 else w₁ (finProdFinEquiv.symm i).1
  let Y₀ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ := fun _ i ↦ y₀ (finProdFinEquiv.symm i).1
  let Y₁ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ := fun _ i ↦ y₁ (finProdFinEquiv.symm i).1
  let S_xx : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S_xY0 : Fin 2 → ℝ := ![2, 0]; let S_xY1 : Fin 2 → ℝ := ![0, 1]
  have hn1 : ∀ k : ℕ, 1 ≤ k + 2 := fun _ ↦ by omega
  have hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (4 * (k + 2))) := fun k ↦ by
    rw [Fintype.card_fin]; omega
  have hN : Tendsto (fun k : ℕ ↦ (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  have he₁ : Tendsto (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) / (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ Eq.symm <| by
      rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [Nat.cast_ne_zero.mpr (by omega : k + 2 ≠ 0)]
  have hratio : Tendsto (fun k : ℕ ↦ ((Fintype.card (Fin (4 * (k + 2))) : ℝ) - 1)⁻¹ *
      (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop (𝓝 1) := by
    refine (show Tendsto (fun k : ℕ ↦ (1 - 1 / (Fintype.card (Fin (4 * (k + 2))) : ℝ))⁻¹)
        atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)).inv₀ (by norm_num)).congr fun k ↦ ?_
    have h8 : (8 : ℝ) ≤ (Fintype.card (Fin (4 * (k + 2))) : ℝ) := by
      rw [Fintype.card_fin]; norm_cast; omega
    field_simp [show (Fintype.card (Fin (4 * (k + 2))) : ℝ) ≠ 0 by linarith,
      show (Fintype.card (Fin (4 * (k + 2))) : ℝ) - 1 ≠ 0 by linarith]
  have hcov_tile : ∀ (f g : Fin 4 → ℝ) (c : ℝ),
      (∑ a : Fin 4, f a = 0) → (∑ a : Fin 4, g a = 0) →
      ((1 / 4 : ℝ) * ∑ a : Fin 4, f a * g a = c) →
      Tendsto (fun k : ℕ ↦ finPopCov (fun i : Fin (4 * (k + 2)) ↦ f (finProdFinEquiv.symm i).1)
          (fun i : Fin (4 * (k + 2)) ↦ g (finProdFinEquiv.symm i).1)) atTop (𝓝 c) :=
    fun f g c hf hg hc ↦ by
      have hlim := hratio.mul_const c; rw [one_mul] at hlim
      refine hlim.congr fun k ↦ ?_
      rw [finPopCov_apply, show finPopMean (fun i : Fin (4 * (k + 2)) ↦
          f (finProdFinEquiv.symm i).1) = 0 by
        rw [finPopMean_apply, sum_fin_four_mul f, hf, mul_zero, mul_zero],
        show finPopMean (fun i : Fin (4 * (k + 2)) ↦ g (finProdFinEquiv.symm i).1) = 0 by
        rw [finPopMean_apply, sum_fin_four_mul g, hg, mul_zero, mul_zero], ← hc]
      simp only [sub_zero, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      rw [sum_fin_four_mul (fun a ↦ f a * g a)]; ring
  have hmean_tile : ∀ (f : Fin 4 → ℝ), (∑ a : Fin 4, f a ≤ 400) →
      ∀ᶠ k in atTop, finPopMean (fun i : Fin (4 * (k + 2)) ↦ f (finProdFinEquiv.symm i).1) ≤ 100 :=
    fun f hf ↦ Eventually.of_forall fun k ↦ by
      rw [finPopMean_apply, sum_fin_four_mul f, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (4 * ((k + 2 : ℕ) : ℝ))⁻¹ * (((k + 2 : ℕ) : ℝ) * ∑ a : Fin 4, f a) =
        (∑ a : Fin 4, f a) / 4 by field_simp [hk]]; linarith
  have hw0 : ∑ a : Fin 4, w₀ a = 0 := by simp [w₀, Fin.sum_univ_four]
  have hw1 : ∑ a : Fin 4, w₁ a = 0 := by simp [w₁, Fin.sum_univ_four]
  have hy0s : ∑ a : Fin 4, y₀ a = 0 := by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num
  have hy1s : ∑ a : Fin 4, y₁ a = 0 := by simp [y₁, w₁, w₂, Fin.sum_univ_four]
  have hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) atTop (𝓝 (S_xx j m)) := by
    intro j m; fin_cases j <;> fin_cases m <;>
      simp only [x, S_xx, finPopVecVar_apply, finPopVecCov_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff]
    · exact hcov_tile w₀ w₀ 1 hw0 hw0 (by simp [w₀, Fin.sum_univ_four]; norm_num)
    · exact hcov_tile w₀ w₁ 0 hw0 hw1 (by simp [w₀, w₁, Fin.sum_univ_four])
    · exact hcov_tile w₁ w₀ 0 hw1 hw0 (by simp [w₀, w₁, Fin.sum_univ_four])
    · exact hcov_tile w₁ w₁ 1 hw1 hw1 (by simp [w₁, Fin.sum_univ_four]; norm_num)
  have hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) atTop (𝓝 (S_xY0 j)) := by
    intro j; fin_cases j <;> simp only [x, Y₀, S_xY0, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcov_tile w₀ y₀ 2 hw0 hy0s (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
    · exact hcov_tile w₁ y₀ 0 hw1 hy0s (by simp [y₀, w₀, w₁, w₂, Fin.sum_univ_four])
  have hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) atTop (𝓝 (S_xY1 j)) := by
    intro j; fin_cases j <;> simp only [x, Y₁, S_xY1, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcov_tile w₀ y₁ 0 hw0 hy1s (by simp [y₁, w₀, w₁, w₂, Fin.sum_univ_four])
    · exact hcov_tile w₁ y₁ 1 hw1 hy1s (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) atTop (𝓝 (5 : ℝ)) := by
    simpa only [finPopVar_apply] using
      hcov_tile y₀ y₀ 5 hy0s hy0s (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) atTop (𝓝 (2 : ℝ)) := by
    simpa only [finPopVar_apply] using
      hcov_tile y₁ y₁ 2 hy1s hy1s (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) atTop (𝓝 (1 : ℝ)) :=
    hcov_tile y₁ y₀ 1 hy1s hy0s (by simp [y₀, y₁, w₀, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hx4 : ∀ᶠ k in atTop, finPopMean (fun i ↦ ∑ j : Fin 2, x k i j ^ 4) ≤ (100 : ℝ) := by
    simpa only [show ∀ k, (fun i : Fin (4 * (k + 2)) ↦ ∑ j : Fin 2, x k i j ^ 4) =
      fun i ↦ w₀ (finProdFinEquiv.symm i).1 ^ 4 + w₁ (finProdFinEquiv.symm i).1 ^ 4 from
      fun _ ↦ funext fun _ ↦ by simp [x, Fin.sum_univ_two]] using
      hmean_tile (fun a ↦ w₀ a ^ 4 + w₁ a ^ 4) (by simp [w₀, w₁, Fin.sum_univ_four]; norm_num)
  have hY0_4 : ∀ᶠ k in atTop, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ (100 : ℝ) :=
    hmean_tile (fun a ↦ y₀ a ^ 4) (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
  have hY1_4 : ∀ᶠ k in atTop, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ (100 : ℝ) :=
    hmean_tile (fun a ↦ y₁ a ^ 4) (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hvN_val : limCreVarNeyman (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) 5 2 1 = 29 / 3 := by
    simp [limCreVarNeyman_apply, creAsyVar_apply, limTauVar_apply]; norm_num
  have hvF_val : limCreVarFisher (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 5 2 1 = 12 := by
    simp [limCreVarFisher_apply, creAsyVar_apply, limAdjustedVar_apply, limTauVar_apply,
      limFisherSlope_def, limOlsSlope_def, S_xx, S_xY0, S_xY1, dotProduct, Fin.sum_univ_two]
    norm_num
  have hvL_val : limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 5 2 1 = 16 / 3 := by
    simp [limCreVarLin_apply, creAsyVar_apply, limAdjustedTauVar_apply, limAdjustedVar_apply,
      limTauVar_apply, limOlsSlope_def, S_xx, S_xY0, S_xY1, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨x, Y₀, Y₁, S_xx, S_xY0, S_xY1, 5, 2, 1, hnN,
    limCreVarNeyman_nonneg_of_tendsto (by norm_num) (by norm_num) hS_Y00 hS_Y11 hS_Y10,
    limCreVarFisher_nonneg_of_tendsto (by norm_num) (by norm_num) Matrix.PosDef.one hS_xx
      hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10,
    limCreVarLin_nonneg_of_tendsto (by norm_num) (by norm_num) Matrix.PosDef.one hS_xx
      hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10,
    Matrix.PosDef.one, by linarith, by linarith, by linarith,
    tendstoInDistribution_neymanEstimate hn1 hnN hN (by norm_num) (by norm_num) he₁
      hS_Y00 hS_Y11 hS_Y10 hY0_4 hY1_4,
    tendstoInDistribution_fisherEstimate hn1 hnN hN (by norm_num) (by norm_num) he₁
      Matrix.PosDef.one hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10 hx4 hY0_4 hY1_4,
    tendstoInDistribution_linEstimate hn1 hnN hN (by norm_num) (by norm_num) he₁
      Matrix.PosDef.one hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10 hx4 hY0_4 hY1_4⟩

end NonVacuityWitness

end ProbabilityTheory
