module

public import PaperLib.Dynamics.IteratedFunctionSystem.DiagonalSelfAffine
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.IteratedFunctionSystem.DiagonalSliceDim
import PaperLib.Dynamics.IteratedFunctionSystem.ProjectionEntropy
import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDim
import PaperLib.MeasureTheory.Geometric.MeasureDimension
import PaperLib.MeasureTheory.Geometric.MeasureSlicing
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Feng--Hu Conditional Measure and Fiber Dimension Formulas for Diagonal Self-Affine Systems

This module proves the Feng--Hu exact Hausdorff dimension formulas for Bernoulli self-affine
measures and their conditional fiber measures on diagonal planar affine iterated function systems,
together with an almost-everywhere horizontal slice Hausdorff dimension lower bound, single-branch
base cases, and overlap-sharpness results.

## Main declarations

- `Dynamics.diagSliceKernel`: conditional distribution kernel of the horizontal coordinate given
  the vertical coordinate under `Dynamics.bernoulliDiagSelfAffineMeasure`.
- Exact dimension theorems: `Dynamics.fengHu_diagonalSelfAffine_measure_dim`,
  `Dynamics.fengHu_diagonalSelfAffine_slice_dim`, `Dynamics.fengHu_ae_le_dimH_horizontalSlice`.
- Single-branch base cases and overlap sharpness:
  `Dynamics.hasMeasureHausdorffDim_bernoulliDiagSelfAffineMeasure_of_card_eq_one`,
  `Dynamics.condDistrib_bernoulliDiagSelfAffineMeasure_of_card_eq_one`,
  `Dynamics.bernoulliDiagSelfAffineMeasure_identicalBranches_eq_dirac`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

section SliceKernel

/-- Conditional distribution kernel of the horizontal coordinate $z_0$ given the vertical
coordinate $z_1$ under `Dynamics.bernoulliDiagSelfAffineMeasure α β tx ty p`. -/
@[expose] noncomputable def diagSliceKernel {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (α β tx ty p : ι → ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p)

lemma diagSliceKernel_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (α β tx ty p : ι → ℝ) :
    diagSliceKernel α β tx ty p =
      ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) := rfl

end SliceKernel

section MeasureDimHelpers

private lemma norm_euclid2_le_add_abs_fh (x y : ℝ) : ‖euclid2 x y‖ ≤ |x| + |y| := by
  have hsq : ‖euclid2 x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [euclid2_zero, euclid2_one, Real.norm_eq_abs, sq_abs]
    have hexp : (|x| + |y|) ^ 2 = x ^ 2 + y ^ 2 + 2 * (|x| * |y|) := by
      rw [add_sq, sq_abs, sq_abs]; ring
    have hxy : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma dist_euclid2_le_add_fh (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclid2 x₁ y₁) (euclid2 x₂ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  rw [dist_eq_norm, show euclid2 x₁ y₁ - euclid2 x₂ y₂ = euclid2 (x₁ - x₂) (y₁ - y₂) by
    ext i; fin_cases i <;> simp, Real.dist_eq, Real.dist_eq]
  exact norm_euclid2_le_add_abs_fh (x₁ - x₂) (y₁ - y₂)

private lemma wordProd_seqRestrict_eq_prod_fh {ι : Type*} (r : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordProd r (seqRestrict ω n) = ∏ k ∈ Finset.range n, r (ω k) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']
    simp [mul_comm]

private lemma abs_wordProd_eq_fh {ι : Type*} (r : ι → ℝ) (w : Word ι) :
    |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with
  | nil => simp
  | cons _ _ ih => rw [wordProd_cons, wordProd_cons, abs_mul, ih]

private lemma abs_wordProd_pos_fh {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 < |r i|) (w : Word ι) :
    0 < |wordProd r w| := by
  rw [abs_wordProd_eq_fh]
  exact wordProd_pos hr w

private lemma lyapunov_pos_fh {ι : Type*} [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) :
    0 < -∑ i, p i * Real.log |r i| := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_pos (fun i _ ↦ by nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)])
    Finset.univ_nonempty

private lemma seqRestrict_eq_of_mem_wordCylinder_fh {ι : Type*} {ω ω' : ℕ → ι} {n : ℕ}
    (h : ω' ∈ PiNat.wordCylinder (seqRestrict ω n)) :
    seqRestrict ω' n = seqRestrict ω n := by
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  have hk : k < n := by simpa [length_seqRestrict] using hk₁
  rw [seqRestrict_getElem hk,
    PiNat.mem_wordCylinder_iff.mp h k (by simpa [length_seqRestrict] using hk),
    seqRestrict_getElem hk]

private lemma measurable_seqShift_fh {ι : Type*} [MeasurableSpace ι] :
    Measurable (seqShift : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)

private lemma bernoulliSymMeasure_wordCylinder_inter_shift {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (w : Word ι)
    {E : Set (ℕ → ι)} (hE : MeasurableSet E) :
    bernoulliSymMeasure p (PiNat.wordCylinder w ∩ (seqShift^[w.length]) ⁻¹' E) =
      ENNReal.ofReal (wordProd p w) * bernoulliSymMeasure p E := by
  let S : Set (ℕ → ι) := PiNat.wordCylinder w ∩ (seqShift^[w.length]) ⁻¹' E
  have hS : MeasurableSet S :=
    (PiNat.measurableSet_wordCylinder w).inter ((measurable_seqShift_fh.iterate w.length) hE)
  have hw_mem : w ∈ wordsOfLengthFinset ι w.length := mem_wordsOfLengthFinset_iff.mpr rfl
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 w.length]
  rw [finset_sum_measure_apply, Finset.sum_eq_single w]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_seqAppendWord w) hS]
    congr 2
    ext ω
    simp only [S, mem_preimage, mem_inter_iff, PiNat.mem_wordCylinder_iff,
      seqShift_iterate_seqAppendWord, and_iff_right_iff_imp]
    intro _ k hk
    have hget := seqRestrict_getElem (ω := seqAppendWord w ω) hk
    simpa [seqRestrict_seqAppendWord] using hget.symm
  · intro u hu hne
    have hulen : u.length = w.length := mem_wordsOfLengthFinset_iff.mp hu
    have hemp : (seqAppendWord u) ⁻¹' S = ∅ := by
      ext ω
      simp only [S, mem_preimage, mem_inter_iff, PiNat.mem_wordCylinder_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hcyl _
      apply hne
      refine List.ext_getElem hulen fun k hk₁ hk₂ ↦ ?_
      have hget := seqRestrict_getElem (ω := seqAppendWord u ω) hk₁
      have hu_k : seqAppendWord u ω k = u[k] := by
        simpa [seqRestrict_seqAppendWord] using hget.symm
      exact hu_k.symm.trans (hcyl k hk₂)
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_seqAppendWord u) hS, hemp,
      measure_empty, mul_zero]
  · intro hnot
    exact absurd hw_mem hnot

private lemma ball_subset_preimage_diagAffine_ball {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ω : ℕ → ι) (n : ℕ) :
    let D_x := Metric.diam (Set.range (affineSimCodingMap α tx)) + 1
    let ρ := 2 * D_x * |wordProd α (seqRestrict ω n)|
    let r_y := ρ / (2 * |wordProd β (seqRestrict ω n)|)
    ENNReal.ofReal (wordProd p (seqRestrict ω n)) *
        bernoulliSelfSimilarMeasure β ty p
          (Metric.ball (affineSimCodingMap β ty (seqShift^[n] ω)) r_y) ≤
      bernoulliDiagSelfAffineMeasure α β tx ty p
        (Metric.ball (diagAffineCodingMap α β tx ty ω) ρ) := by
  intro D_x ρ r_y
  let w := seqRestrict ω n
  let π_x := affineSimCodingMap α tx
  let π_y := affineSimCodingMap β ty
  let π_xy := diagAffineCodingMap α β tx ty
  let ν_y := bernoulliSelfSimilarMeasure β ty p
  let m := bernoulliSymMeasure p
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hπxy : Measurable π_xy := measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1
  let E : Set (ℕ → ι) := π_y ⁻¹' Metric.ball (π_y (seqShift^[n] ω)) r_y
  have hE : MeasurableSet E := hπy Metric.isOpen_ball.measurableSet
  have hνE : ν_y (Metric.ball (π_y (seqShift^[n] ω)) r_y) = m E := by
    dsimp only [ν_y, π_y]
    rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply hπy Metric.isOpen_ball.measurableSet]
  have hlen : w.length = n := length_seqRestrict ω n
  have hcyl : m (PiNat.wordCylinder w ∩ (seqShift^[n]) ⁻¹' E) =
      ENNReal.ofReal (wordProd p w) * m E := by
    rw [← hlen]
    exact bernoulliSymMeasure_wordCylinder_inter_shift hp0 hp1 w hE
  have hsub : PiNat.wordCylinder w ∩ (seqShift^[n]) ⁻¹' E ⊆
      π_xy ⁻¹' Metric.ball (π_xy ω) ρ := by
    intro ω' ⟨hω'w, hω'E⟩
    have hω_eq : seqAppendWord w (seqShift^[n] ω) = ω := seqAppendWord_seqRestrict_seqShift ω n
    have hω'_eq : seqAppendWord w (seqShift^[n] ω') = ω' := by
      dsimp only [w]
      rw [← seqRestrict_eq_of_mem_wordCylinder_fh hω'w]
      exact seqAppendWord_seqRestrict_seqShift ω' n
    have hx_diam : dist (π_x (seqShift^[n] ω')) (π_x (seqShift^[n] ω)) < D_x := by
      have hK := (isCompact_range_affineSimCodingMap_abs (r := α) (t := tx) hα0 hα1).isBounded
      exact (Metric.dist_le_diam_of_mem hK (Set.mem_range_self _)
        (Set.mem_range_self _)).trans_lt (by dsimp [D_x]; linarith)
    have hdx : dist (π_x ω') (π_x ω) < ρ / 2 := by
      have h1 : π_x ω' = wordMap (affineSimIFS α tx) w (π_x (seqShift^[n] ω')) := by
        simpa [hω'_eq] using affineSimCodingMap_seqAppendWord_abs hα0 hα1 w (seqShift^[n] ω')
      have h2 : π_x ω = wordMap (affineSimIFS α tx) w (π_x (seqShift^[n] ω)) := by
        simpa [hω_eq] using affineSimCodingMap_seqAppendWord_abs hα0 hα1 w (seqShift^[n] ω)
      rw [h1, h2, dist_wordMap_affineSimIFS]
      have hαpos := abs_wordProd_pos_fh hα0 w
      calc |wordProd α w| * dist (π_x (seqShift^[n] ω')) (π_x (seqShift^[n] ω))
          < |wordProd α w| * D_x := mul_lt_mul_of_pos_left hx_diam hαpos
        _ = ρ / 2 := by dsimp [ρ, w]; ring
    have hdy : dist (π_y ω') (π_y ω) < ρ / 2 := by
      have h1 : π_y ω' = wordMap (affineSimIFS β ty) w (π_y (seqShift^[n] ω')) := by
        simpa [hω'_eq] using affineSimCodingMap_seqAppendWord_abs hβ0 hβ1 w (seqShift^[n] ω')
      have h2 : π_y ω = wordMap (affineSimIFS β ty) w (π_y (seqShift^[n] ω)) := by
        simpa [hω_eq] using affineSimCodingMap_seqAppendWord_abs hβ0 hβ1 w (seqShift^[n] ω)
      rw [h1, h2, dist_wordMap_affineSimIFS]
      have hβpos := abs_wordProd_pos_fh hβ0 w
      have hy_ball : dist (π_y (seqShift^[n] ω')) (π_y (seqShift^[n] ω)) < r_y := hω'E
      calc |wordProd β w| * dist (π_y (seqShift^[n] ω')) (π_y (seqShift^[n] ω))
          < |wordProd β w| * r_y := mul_lt_mul_of_pos_left hy_ball hβpos
        _ = ρ / 2 := by dsimp [r_y, w] at hβpos ⊢; field_simp [hβpos.ne']
    dsimp only [π_xy]
    rw [mem_preimage, Metric.mem_ball, diagAffineCodingMap_def, diagAffineCodingMap_def]
    calc dist (euclid2 (π_x ω') (π_y ω')) (euclid2 (π_x ω) (π_y ω))
        ≤ dist (π_x ω') (π_x ω) + dist (π_y ω') (π_y ω) := dist_euclid2_le_add_fh _ _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add hdx hdy
      _ = ρ := add_halves ρ
  rw [hνE, ← hcyl, bernoulliDiagSelfAffineMeasure_def,
    Measure.map_apply hπxy Metric.isOpen_ball.measurableSet]
  exact measure_mono hsub

private lemma exists_pow_half_between_fh {m₀ : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hr_le : r ≤ (1 / 2 : ℝ) ^ m₀) :
    ∃ n : ℕ, m₀ ≤ n ∧ (1 / 2 : ℝ) * r ≤ (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ r := by
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ r := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, hk.le⟩
  classical
  let k := Nat.find hex
  have hk_spec : (1 / 2 : ℝ) ^ k ≤ r := Nat.find_spec hex
  by_cases hkm : k ≤ m₀
  · have hm_le_k : (1 / 2 : ℝ) ^ m₀ ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
    have hr_eq : r = (1 / 2 : ℝ) ^ m₀ := le_antisymm hr_le (hm_le_k.trans hk_spec)
    refine ⟨m₀ + 1, Nat.le_succ m₀, ?_, ?_⟩
    · rw [hr_eq, pow_succ', mul_comm]
    · rw [hr_eq]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m₀)
  · push Not at hkm
    have hk_pos : 0 < k := Nat.zero_lt_of_lt hkm
    have hprev : r < (1 / 2 : ℝ) ^ (k - 1) :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one))
    refine ⟨k, hkm.le, ?_, hk_spec⟩
    calc (1 / 2 : ℝ) * r ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) := by linarith
      _ = (1 / 2 : ℝ) ^ ((k - 1) + 1) := by rw [pow_succ']
      _ = (1 / 2 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk_pos]

private lemma exists_good_set_bernoulliSelfSimilar {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {β ty p : ι → ℝ}
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {d_y : ℝ} (hd_y0 : 0 ≤ d_y)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m₀ : ℕ) (G : Set ℝ) (c_G : ℝ),
      MeasurableSet G ∧ 0 < bernoulliSelfSimilarMeasure β ty p G ∧ 0 < c_G ∧
        ∀ y ∈ G, ∀ r : ℝ, 0 < r → r ≤ (1 / 2 : ℝ) ^ m₀ →
          ENNReal.ofReal (c_G * r ^ (d_y + δ)) ≤
            bernoulliSelfSimilarMeasure β ty p (Metric.ball y r) := by
  let ν_y := bernoulliSelfSimilarMeasure β ty p
  let s := d_y + δ
  have hs0 : 0 ≤ s := by linarith
  have _ : IsProbabilityMeasure ν_y :=
    (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
      (t := ty) hβ0 hβ1 hp0 hp1).isProbabilityMeasure
  have hexact := (isExactDimensional_bernoulliSelfSimilarMeasure (t := ty) hβ0 hβ1 hp0 hp1).1
  rw [MeasureTheory.isExactDimensional_iff, hd_y.2] at hexact
  have htend_half : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos (by norm_num) k))
  let Gm (m₀ : ℕ) : Set ℝ :=
    ⋂ (k : ℕ) (_ : m₀ ≤ k),
      {y : ℝ | ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ s) ≤ ν_y (Metric.ball y ((1 / 2 : ℝ) ^ k))}
  have hGm_meas : ∀ m₀ : ℕ, MeasurableSet (Gm m₀) := fun m₀ ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (MeasureTheory.measurable_measure_ball ν_y ((1 / 2 : ℝ) ^ k)) measurableSet_Ici
  have hae_union : ∀ᵐ y ∂ν_y, y ∈ ⋃ m₀ : ℕ, Gm m₀ := by
    filter_upwards [hexact] with y hy
    have hup : MeasureTheory.upperPointwiseDim ν_y y ≤ ENNReal.ofReal d_y := by
      rw [MeasureTheory.upperPointwiseDim_def, hy.limsup_eq]
    have hev_r := (MeasureTheory.upperPointwiseDim_le_ofReal_iff hd_y0).mp hup s (by linarith)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (htend_half.eventually hev_r)
    exact mem_iUnion.mpr ⟨m₀, mem_iInter.mpr fun k ↦ mem_iInter.mpr fun hk ↦ hm₀ k hk⟩
  have hpos_exists : ∃ m₀ : ℕ, 0 < ν_y (Gm m₀) := by
    by_contra! hzero
    have h0 : ∀ m₀ : ℕ, ν_y (Gm m₀) = 0 := fun m₀ ↦ nonpos_iff_eq_zero.mp (hzero m₀)
    have hunion0 : ν_y (⋃ m₀ : ℕ, Gm m₀) = 0 := measure_iUnion_null h0
    have hcompl0 : ν_y (⋃ m₀ : ℕ, Gm m₀)ᶜ = 0 := ae_iff.mp hae_union
    have huniv0 : ν_y Set.univ = 0 := by
      rw [← Set.union_compl_self (⋃ m₀ : ℕ, Gm m₀)]
      exact measure_union_null hunion0 hcompl0
    exact IsProbabilityMeasure.ne_zero ν_y (Measure.measure_univ_eq_zero.mp huniv0)
  obtain ⟨m₀, hm₀⟩ := hpos_exists
  let c_G : ℝ := (1 / 2 : ℝ) ^ s
  refine ⟨m₀, Gm m₀, c_G, hGm_meas m₀, hm₀, Real.rpow_pos_of_pos (by norm_num) s,
    fun y hy r hr0 hr_le ↦ ?_⟩
  obtain ⟨n, hmn, hlow, hhigh⟩ := exists_pow_half_between_fh hr0 hr_le
  have hy_n := mem_iInter.mp (mem_iInter.mp hy n) hmn
  have hrpow : c_G * r ^ s ≤ ((1 / 2 : ℝ) ^ n) ^ s := by
    calc c_G * r ^ s = ((1 / 2 : ℝ) * r) ^ s := by
          dsimp [c_G]
          rw [← Real.mul_rpow (by norm_num) hr0.le]
      _ ≤ ((1 / 2 : ℝ) ^ n) ^ s := Real.rpow_le_rpow (by positivity) hlow hs0
  exact (ENNReal.ofReal_le_ofReal hrpow).trans
    (hy_n.trans (measure_mono (Metric.ball_subset_ball hhigh)))

private lemma isProbabilityMeasure_discreteWeights_fh {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]

private lemma ergodic_seqShift_fh {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    Ergodic (seqShift : (ℕ → ι) → ℕ → ι) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_discreteWeights_fh hp0 hp1
  rw [bernoulliSymMeasure_def]
  exact Measure.ergodic_shift_infinitePi_const _

private lemma integrable_coord_zero_fh {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (g : ι → ℝ) :
    Integrable (fun ω : ℕ → ι ↦ g (ω 0)) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hm : Measurable fun ω : ℕ → ι ↦ g (ω 0) :=
    Measurable.of_discrete.comp (measurable_pi_apply 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : ι, |g i|)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ (ω 0))

private lemma integral_coord_zero_fh {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (g : ι → ℝ) :
    ∫ ω : ℕ → ι, g (ω 0) ∂(bernoulliSymMeasure p) = ∑ i : ι, p i * g i := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hg : Measurable (fun ω : ℕ → ι ↦ g (ω 0)) :=
    Measurable.of_discrete.comp (measurable_pi_apply 0)
  have hint : ∀ w ∈ wordsOfLengthFinset ι 1,
      Integrable (fun ω : ℕ → ι ↦ g (ω 0))
        (ENNReal.ofReal (wordProd p w) • (bernoulliSymMeasure p).map (seqAppendWord w)) :=
    fun w hw ↦ (integrable_coord_zero_fh hp0 hp1 g).mono_measure
      (Measure.le_iff'.mpr fun s ↦ by
        conv_rhs => rw [bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1,
          finset_sum_measure_apply]
        exact Finset.single_le_sum
          (f := fun v ↦ (ENNReal.ofReal (wordProd p v) •
            (bernoulliSymMeasure p).map (seqAppendWord v)) s)
          (fun _ _ ↦ bot_le) hw)
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1]
  rw [integral_finsetSum_measure hint]
  have hbij : ∑ w ∈ wordsOfLengthFinset ι 1, ∫ ω : ℕ → ι, g (ω 0) ∂
      (ENNReal.ofReal (wordProd p w) • (bernoulliSymMeasure p).map (seqAppendWord w)) =
      ∑ i : ι, ∫ ω : ℕ → ι, g (ω 0) ∂
        (ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqAppendWord [i])) := by
    refine (Finset.sum_bij (fun i _ ↦ [i]) (fun i _ ↦ mem_wordsOfLengthFinset_iff.mpr rfl)
      (fun i j _ _ hij ↦ (List.cons.inj hij).1)
      (fun w hw ↦ by
        obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (mem_wordsOfLengthFinset_iff.mp hw)
        exact ⟨i, Finset.mem_univ i, rfl⟩)
      (fun i _ ↦ by rw [wordProd_singleton])).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 i), smul_eq_mul,
    integral_map (measurable_seqAppendWord [i]).aemeasurable hg.aestronglyMeasurable]
  simp [seqAppendWord_cons, seqAppendWord_nil]

private lemma frequently_mem_of_tendsto_birkhoffAverage {ι : Type*} (T : (ℕ → ι) → (ℕ → ι))
    {A : Set (ℕ → ι)} {ω : ℕ → ι} {a : ℝ} (ha : 0 < a)
    (htend : Tendsto (fun n ↦ birkhoffAverage ℝ T (A.indicator 1) n ω) atTop (𝓝 a)) :
    ∃ᶠ n : ℕ in atTop, T^[n] ω ∈ A := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  let f : (ℕ → ι) → ℝ := A.indicator 1
  have hsum_eq : ∀ n ≥ N, birkhoffSum T f n ω = birkhoffSum T f N ω := fun n hn ↦ by
    dsimp only [birkhoffSum]
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ f (T^[k] ω)) hn, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    exact Set.indicator_of_notMem (hN k (Finset.mem_Ico.mp hk).1) _
  have hzero : Tendsto (fun n ↦ birkhoffAverage ℝ T f n ω) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * birkhoffSum T f N ω) atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (birkhoffSum T f N ω)
    refine hinv.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [birkhoffAverage]
    rw [smul_eq_mul, hsum_eq n hn]
  exact ha.ne' (tendsto_nhds_unique htend hzero)

private lemma tendsto_birkhoffAverage_wordProd_fh {ι : Type*} (r : ι → ℝ)
    (hr0 : ∀ i, 0 < r i) (ω : ℕ → ι) {L : ℝ}
    (ht : Tendsto (fun n ↦ birkhoffAverage ℝ seqShift (fun τ ↦ -Real.log (r (τ 0))) n ω)
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (-Real.log (wordProd r (seqRestrict ω n))))
      atTop (𝓝 L) := by
  refine ht.congr fun n ↦ ?_
  have hlog : -Real.log (wordProd r (seqRestrict ω n)) =
      ∑ k ∈ Finset.range n, (-Real.log (r (ω k))) := by
    rw [wordProd_seqRestrict_eq_prod_fh, Real.log_prod fun k _ ↦ (hr0 (ω k)).ne',
      Finset.sum_neg_distrib]
  rw [hlog, birkhoffAverage, smul_eq_mul, one_div]
  dsimp only [birkhoffSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma tendsto_diagRadius_zero_fh {ι : Type*} [Finite ι] [Nonempty ι]
    (α : ι → ℝ) (D_x : ℝ) (hDx : 0 ≤ D_x) (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ 2 * D_x * |wordProd α (seqRestrict ω n)|) atTop (𝓝 0) := by
  cases nonempty_fintype ι
  let q := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |α i|)
  have hq0 : 0 ≤ q := (abs_nonneg (α (Classical.arbitrary ι))).trans
    (Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ _))
  have hq1 : q < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hα1 i
  have ht : Tendsto (fun n : ℕ ↦ 2 * D_x * q ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * D_x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ mul_nonneg (mul_nonneg zero_le_two hDx) (abs_nonneg _)) fun n ↦ ?_
  rw [abs_wordProd_eq_fh]
  exact mul_le_mul_of_nonneg_left ((wordProd_le_pow_sup (fun i ↦ (hα0 i).le)
    (seqRestrict ω n)).trans_eq (by rw [length_seqRestrict])) (mul_nonneg zero_le_two hDx)

private lemma ae_lowerPointwiseDim_diagSelfAffine_le_add {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hχ : -∑ i, p i * Real.log |β i| < -∑ i, p i * Real.log |α i|)
    {d_y : ℝ} (hd_y0 : 0 ≤ d_y)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y)) {ε : ℝ} (hε : 0 < ε) :
    let h_p := -∑ i, p i * Real.log (p i)
    let χ_x := -∑ i, p i * Real.log |α i|
    let χ_y := -∑ i, p i * Real.log |β i|
    let d_target := h_p / χ_x + (1 - χ_y / χ_x) * d_y
    ∀ᵐ ω ∂(bernoulliSymMeasure p),
      MeasureTheory.lowerPointwiseDim (bernoulliDiagSelfAffineMeasure α β tx ty p)
        (diagAffineCodingMap α β tx ty ω) ≤ ENNReal.ofReal (d_target + ε) := by
  intro h_p χ_x χ_y d_target
  let m := bernoulliSymMeasure p
  let μ := bernoulliDiagSelfAffineMeasure α β tx ty p
  let ν_y := bernoulliSelfSimilarMeasure β ty p
  let π_x := affineSimCodingMap α tx
  let π_y := affineSimCodingMap β ty
  let π_xy := diagAffineCodingMap α β tx ty
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have _ : IsProbabilityMeasure ν_y :=
    (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
      (t := ty) hβ0 hβ1 hp0 hp1).isProbabilityMeasure
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hχx_pos : 0 < χ_x := lyapunov_pos_fh hα0 hα1 hp0
  have hχy_pos : 0 < χ_y := lyapunov_pos_fh hβ0 hβ1 hp0
  have hχ_diff : 0 < χ_x - χ_y := sub_pos.mpr hχ
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨m₀, G, c_G, hG_meas, hmG_pos, hcG_pos, hG_ball⟩ :=
    exists_good_set_bernoulliSelfSimilar hβ0 hβ1 hp0 hp1 hd_y0 hd_y hδ
  let A : Set (ℕ → ι) := π_y ⁻¹' G
  have hA_meas : MeasurableSet A := hπy hG_meas
  have hmA_pos : 0 < m A := by
    rwa [bernoulliSelfSimilarMeasure_def, Measure.map_apply hπy hG_meas] at hmG_pos
  have hmA_real_pos : 0 < m.real A := ENNReal.toReal_pos hmA_pos.ne' (measure_ne_top m A)
  have hErg := ergodic_seqShift_fh hp0_nn hp1
  have hbirk_A := hErg.ae_tendsto_birkhoffAverage_indicator_prob hA_meas
  have hbirk_p := hErg.ae_tendsto_birkhoffAverage_integral
    (integrable_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log (p i)))
  have hbirk_α := hErg.ae_tendsto_birkhoffAverage_integral
    (integrable_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log |α i|))
  have hbirk_β := hErg.ae_tendsto_birkhoffAverage_integral
    (integrable_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log |β i|))
  rw [integral_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log (p i))] at hbirk_p
  rw [integral_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log |α i|)] at hbirk_α
  rw [integral_coord_zero_fh hp0_nn hp1 (fun i ↦ -Real.log |β i|)] at hbirk_β
  have hint_p : ∑ i : ι, p i * (-Real.log (p i)) = h_p := by simp [h_p, Finset.sum_neg_distrib]
  have hint_α : ∑ i : ι, p i * (-Real.log |α i|) = χ_x := by simp [χ_x, Finset.sum_neg_distrib]
  have hint_β : ∑ i : ι, p i * (-Real.log |β i|) = χ_y := by simp [χ_y, Finset.sum_neg_distrib]
  rw [hint_p] at hbirk_p
  rw [hint_α] at hbirk_α
  rw [hint_β] at hbirk_β
  let D_x : ℝ := Metric.diam (Set.range π_x) + 1
  have hDx_ge1 : 1 ≤ D_x := by dsimp [D_x]; linarith [Metric.diam_nonneg (s := Set.range π_x)]
  have hDx_pos : 0 < D_x := by linarith
  filter_upwards [hbirk_A, hbirk_p, hbirk_α, hbirk_β] with ω hAω hpω hαω hβω
  let ρ : ℕ → ℝ := fun n ↦ 2 * D_x * |wordProd α (seqRestrict ω n)|
  let r_y : ℕ → ℝ := fun n ↦ ρ n / (2 * |wordProd β (seqRestrict ω n)|)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ mul_pos (by positivity) (abs_wordProd_pos_fh hα0 _)
  have hry_pos : ∀ n, 0 < r_y n :=
    fun n ↦ div_pos (hρ_pos n) (mul_pos two_pos (abs_wordProd_pos_fh hβ0 _))
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := tendsto_diagRadius_zero_fh α D_x hDx_pos.le hα0 hα1 ω
  have hρ_within : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
      (Eventually.of_forall hρ_pos)
  have hlim_p := tendsto_birkhoffAverage_wordProd_fh p hp0 ω hpω
  have hlim_α : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      (-Real.log |wordProd α (seqRestrict ω n)|)) atTop (𝓝 χ_x) := by
    simpa [abs_wordProd_eq_fh] using
      tendsto_birkhoffAverage_wordProd_fh (fun i ↦ |α i|) hα0 ω (by simpa using hαω)
  have hlim_β : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      (-Real.log |wordProd β (seqRestrict ω n)|)) atTop (𝓝 χ_y) := by
    simpa [abs_wordProd_eq_fh] using
      tendsto_birkhoffAverage_wordProd_fh (fun i ↦ |β i|) hβ0 ω (by simpa using hβω)
  have hlim_0 : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * c) atTop (𝓝 0) := fun c ↦ by
    simpa [zero_mul] using
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop).mul_const c
  have hlim_ρ : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (-Real.log (ρ n))) atTop (𝓝 χ_x) := by
    have hadd := (hlim_0 (-Real.log (2 * D_x))).add hlim_α
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    have hlog : -Real.log (ρ n) =
      -Real.log (2 * D_x) + -Real.log |wordProd α (seqRestrict ω n)| := by
      dsimp [ρ]
      rw [Real.log_mul (by positivity) (abs_wordProd_pos_fh hα0 _).ne']
      ring
    rw [hlog, ← mul_add]
  have hlim_ry : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (-Real.log (r_y n)))
      atTop (𝓝 (χ_x - χ_y)) := by
    have hadd := ((hlim_0 (-Real.log D_x)).add hlim_α).sub hlim_β
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    have hry_eq : r_y n =
      D_x * |wordProd α (seqRestrict ω n)| / |wordProd β (seqRestrict ω n)| := by
      dsimp [r_y, ρ]; ring
    have hα_pos := abs_wordProd_pos_fh hα0 (seqRestrict ω n)
    have hβ_pos := abs_wordProd_pos_fh hβ0 (seqRestrict ω n)
    have hlog : -Real.log (r_y n) = -Real.log D_x + -Real.log |wordProd α (seqRestrict ω n)| -
        -Real.log |wordProd β (seqRestrict ω n)| := by
      rw [hry_eq, Real.log_div (mul_pos hDx_pos hα_pos).ne' hβ_pos.ne',
        Real.log_mul hDx_pos.ne' hα_pos.ne']
      ring
    rw [hlog]; ring
  let s : ℝ := d_y + δ
  let L_num : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * (-Real.log (wordProd p (seqRestrict ω n)) +
      s * (-Real.log (r_y n)) - Real.log c_G)
  let L_den : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * (-Real.log (ρ n))
  have hlim_num : Tendsto L_num atTop (𝓝 (h_p + s * (χ_x - χ_y))) := by
    have ht := (hlim_p.add (hlim_ry.const_mul s)).sub (hlim_0 (Real.log c_G))
    rw [sub_zero] at ht
    refine ht.congr fun n ↦ ?_
    dsimp [L_num]; ring
  have hlim_quot : Tendsto (fun n ↦ L_num n / L_den n) atTop
      (𝓝 ((h_p + s * (χ_x - χ_y)) / χ_x)) := hlim_num.div hlim_ρ hχx_pos.ne'
  have hlim_lt : (h_p + s * (χ_x - χ_y)) / χ_x < d_target + ε := by
    have h_eq : (h_p + s * (χ_x - χ_y)) / χ_x = d_target + δ * (1 - χ_y / χ_x) := by
      dsimp [s, d_target]
      field_simp [hχx_pos.ne']
      ring
    have hfac_lt : 1 - χ_y / χ_x < 1 := by
      have : 0 < χ_y / χ_x := div_pos hχy_pos hχx_pos
      linarith
    have hmul_lt : δ * (1 - χ_y / χ_x) < ε := by
      calc δ * (1 - χ_y / χ_x) < δ * 1 := mul_lt_mul_of_pos_left hfac_lt hδ
        _ = ε / 2 := by dsimp [δ]; ring
        _ < ε := half_lt_self hε
    linarith
  have hev_ry : ∀ᶠ n : ℕ in atTop, r_y n ≤ (1 / 2 : ℝ) ^ m₀ := by
    have hev1 := hlim_ry.eventually (lt_mem_nhds (half_lt_self hχ_diff))
    have ht_nat : Tendsto (fun n : ℕ ↦ ((χ_x - χ_y) / 2) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hχ_diff) tendsto_natCast_atTop_atTop
    have hev2 := ht_nat.eventually (Filter.eventually_ge_atTop (-Real.log ((1 / 2 : ℝ) ^ m₀)))
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn1 h1 h2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_ge : -Real.log ((1 / 2 : ℝ) ^ m₀) ≤ -Real.log (r_y n) := by
      have hmul : ((χ_x - χ_y) / 2) * (n : ℝ) <
          ((1 / (n : ℝ)) * (-Real.log (r_y n))) * (n : ℝ) :=
        mul_lt_mul_of_pos_right h1 hn_pos
      have hsimp : ((1 / (n : ℝ)) * (-Real.log (r_y n))) * (n : ℝ) = -Real.log (r_y n) := by
        field_simp [hn_pos.ne']
      linarith
    exact (Real.log_le_log_iff (hry_pos n) (by positivity)).mp (by linarith)
  have hev_ρ1 : ∀ᶠ n : ℕ in atTop, ρ n < 1 := hρ_tend.eventually (gt_mem_nhds zero_lt_one)
  have hev_quot : ∀ᶠ n : ℕ in atTop, L_num n / L_den n < d_target + ε :=
    hlim_quot.eventually (gt_mem_nhds hlim_lt)
  have hfreq_A : ∃ᶠ n : ℕ in atTop, seqShift^[n] ω ∈ A :=
    frequently_mem_of_tendsto_birkhoffAverage seqShift hmA_real_pos hAω
  have hfreq_ratio : ∃ᶠ n : ℕ in atTop,
      MeasureTheory.pointwiseDimRatio μ (π_xy ω) (ρ n) ≤ ENNReal.ofReal (d_target + ε) := by
    refine (hfreq_A.and_eventually
      ((eventually_ge_atTop 1).and (hev_ρ1.and (hev_ry.and hev_quot)))).mono
      fun n ⟨hnA, hn1, hρ1, hry_le, hq_lt⟩ ↦ ?_
    let w := seqRestrict ω n
    have hw_pos : 0 < wordProd p w := wordProd_pos hp0 w
    let v : ℝ := wordProd p w * c_G * (r_y n) ^ s
    have hv_pos : 0 < v := mul_pos (mul_pos hw_pos hcG_pos) (Real.rpow_pos_of_pos (hry_pos n) s)
    have hball_y : ENNReal.ofReal (c_G * (r_y n) ^ s) ≤
        ν_y (Metric.ball (π_y (seqShift^[n] ω)) (r_y n)) :=
      hG_ball (π_y (seqShift^[n] ω)) hnA (r_y n) (hry_pos n) hry_le
    have hball_μ : ENNReal.ofReal v ≤ μ (Metric.ball (π_xy ω) (ρ n)) := by
      calc ENNReal.ofReal v
          = ENNReal.ofReal (wordProd p w) * ENNReal.ofReal (c_G * (r_y n) ^ s) := by
            dsimp [v]; rw [mul_assoc, ENNReal.ofReal_mul hw_pos.le]
        _ ≤ ENNReal.ofReal (wordProd p w) * ν_y (Metric.ball (π_y (seqShift^[n] ω)) (r_y n)) :=
            mul_le_mul_of_nonneg_left hball_y zero_le
        _ ≤ μ (Metric.ball (π_xy ω) (ρ n)) :=
            ball_subset_preimage_diagAffine_ball hα0 hα1 hβ0 hβ1 hp0_nn hp1 ω n
    have hμ_ne0 : μ (Metric.ball (π_xy ω) (ρ n)) ≠ 0 :=
      ne_of_gt ((ENNReal.ofReal_pos.mpr hv_pos).trans_le hball_μ)
    have hμ_netop : μ (Metric.ball (π_xy ω) (ρ n)) ≠ ⊤ := measure_ne_top μ _
    rw [MeasureTheory.pointwiseDimRatio_of_ne_zero_of_ne_top hμ_ne0 hμ_netop]
    have hv_le_real : v ≤ μ.real (Metric.ball (π_xy ω) (ρ n)) := by
      simpa [Measure.real_def, ENNReal.toReal_ofReal hv_pos.le] using
        ENNReal.toReal_mono hμ_netop hball_μ
    have hlog_v : Real.log v ≤ Real.log (μ.real (Metric.ball (π_xy ω) (ρ n))) :=
      Real.log_le_log hv_pos hv_le_real
    have hlog_ρ_neg : Real.log (ρ n) < 0 := Real.log_neg (hρ_pos n) hρ1
    have hdiv_le : Real.log (μ.real (Metric.ball (π_xy ω) (ρ n))) / Real.log (ρ n) ≤
        Real.log v / Real.log (ρ n) := by
      simpa only [div_eq_mul_inv] using
        mul_le_mul_of_nonpos_right hlog_v (inv_nonpos.mpr hlog_ρ_neg.le)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_v_eq : -Real.log v = -Real.log (wordProd p w) + s * (-Real.log (r_y n)) -
        Real.log c_G := by
      dsimp [v]
      rw [Real.log_mul (mul_pos hw_pos hcG_pos).ne' (Real.rpow_pos_of_pos (hry_pos n) s).ne',
        Real.log_mul hw_pos.ne' hcG_pos.ne', Real.log_rpow (hry_pos n) s]
      ring
    have hratio_eq : Real.log v / Real.log (ρ n) = L_num n / L_den n := by
      dsimp [L_num, L_den]
      rw [← neg_div_neg_eq, hlog_v_eq]
      dsimp [w]
      have hn_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn_pos.ne'
      field_simp [hn_ne, hlog_ρ_neg.ne]
    exact ENNReal.ofReal_le_ofReal (hdiv_le.trans (hratio_eq ▸ hq_lt.le))
  exact Filter.liminf_le_of_frequently_le (hρ_within.frequently hfreq_ratio)

private lemma upperMeasureHausdorffDim_diagSelfAffine_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hχ : -∑ i, p i * Real.log |β i| < -∑ i, p i * Real.log |α i|)
    {d_y : ℝ} (hd_y0 : 0 ≤ d_y)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y)) :
    let h_p := -∑ i, p i * Real.log (p i)
    let χ_x := -∑ i, p i * Real.log |α i|
    let χ_y := -∑ i, p i * Real.log |β i|
    let d_target := h_p / χ_x + (1 - χ_y / χ_x) * d_y
    0 ≤ d_target →
    MeasureTheory.upperMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p) ≤
      ENNReal.ofReal d_target := by
  intro h_p χ_x χ_y d_target hd_target0
  let μ := bernoulliDiagSelfAffineMeasure α β tx ty p
  let m := bernoulliSymMeasure p
  let π_xy := diagAffineCodingMap α β tx ty
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have _ := isProbabilityMeasure_bernoulliDiagSelfAffineMeasure (tx := tx) (ty := ty)
    hα0 hα1 hβ0 hβ1 hp0_nn hp1
  have hπxy : Measurable π_xy := measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1
  refine MeasureTheory.upperMeasureHausdorffDim_le_of_ae_lowerPointwiseDim_le hd_target0 ?_
  have hall_k : ∀ k : ℕ, ∀ᵐ z ∂μ,
      MeasureTheory.lowerPointwiseDim μ z ≤ ENNReal.ofReal (d_target + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hae_m := ae_lowerPointwiseDim_diagSelfAffine_le_add (tx := tx)
      hα0 hα1 hβ0 hβ1 hp0 hp1 hχ hd_y0 hd_y hε
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | MeasureTheory.lowerPointwiseDim μ z ≤ ENNReal.ofReal (d_target + 1 / ((k : ℝ) + 1))}
    have hB_meas : MeasurableSet B :=
      (MeasureTheory.measurable_lowerPointwiseDim μ) measurableSet_Iic
    exact (ae_map_iff hπxy.aemeasurable hB_meas).mpr hae_m
  filter_upwards [ae_all_iff.mpr hall_k] with z hz
  have hadd : Tendsto (fun k : ℕ ↦ d_target + 1 / ((k : ℝ) + 1)) atTop (𝓝 d_target) := by
    simpa [one_div] using (tendsto_const_nhds (x := d_target)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto d_target).comp hadd)
    (Eventually.of_forall hz)

private lemma lowerMeasureHausdorffDim_diagSelfAffine_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S)
    {d_y : ℝ} (hd_y0 : 0 ≤ d_y)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y)) :
    let h_p := -∑ i, p i * Real.log (p i)
    let χ_x := -∑ i, p i * Real.log |α i|
    let χ_y := -∑ i, p i * Real.log |β i|
    let d_target := h_p / χ_x + (1 - χ_y / χ_x) * d_y
    0 ≤ d_target ∧
      ENNReal.ofReal d_target ≤
        MeasureTheory.lowerMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p) := by
  intro h_p χ_x χ_y d_target
  let μ := bernoulliDiagSelfAffineMeasure α β tx ty p
  let π_y := affineSimCodingMap β ty
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have hχx_pos : 0 < χ_x := lyapunov_pos_fh hα0 hα1 hp0
  have hproj_eq : bernoulliProjectionEntropy p π_y = χ_y * d_y :=
    bernoulliProjectionEntropy_eq_lyapunov_mul_dim_of_hasMeasureHausdorffDim
      hβ0 hβ1 hp0 hp1 hd_y0 hd_y
  have hproj_le : bernoulliProjectionEntropy p π_y ≤ h_p :=
    bernoulliProjectionEntropy_le_entropy p π_y
  let d_slice : ℝ := (h_p - χ_y * d_y) / χ_x
  have hd_slice0 : 0 ≤ d_slice := div_nonneg (sub_nonneg.mpr (hproj_eq ▸ hproj_le)) hχx_pos.le
  have hd_add : d_y + d_slice = d_target := by
    dsimp [d_slice, d_target]
    field_simp [hχx_pos.ne']
    ring
  have hd_target0 : 0 ≤ d_target := hd_add ▸ add_nonneg hd_y0 hd_slice0
  refine ⟨hd_target0, ?_⟩
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bernoulliDiagSelfAffineMeasure hα0 hα1 hβ0 hβ1 hp0_nn hp1
  have hmap_y : μ.map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
      bernoulliSelfSimilarMeasure β ty p :=
    map_proj_one_bernoulliDiagSelfAffineMeasure (tx := tx) hα0 hα1 hβ0 hβ1
  have hdim_y : ENNReal.ofReal d_y ≤
      MeasureTheory.lowerMeasureHausdorffDim (μ.map fun z ↦ z 1) := by
    rw [hmap_y, hd_y.1]
  have hslice_ae :=
    hasMeasureHausdorffDim_condDistrib_bernoulliDiagSelfAffineMeasure_ae
      hα0 hα1 hβ0 hβ1 hp0 hp1 hinj
  rw [hproj_eq] at hslice_ae
  have hdim_s : ∀ᵐ y ∂(μ.map fun z ↦ z 1),
      ENNReal.ofReal d_slice ≤ MeasureTheory.lowerMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ y) := by
    rw [hmap_y]
    exact hslice_ae.mono fun _ hy ↦ hy.1.symm.le
  have hslicing := MeasureTheory.ofReal_add_le_lowerMeasureHausdorffDim_of_condDistrib μ
    hd_y0 hd_slice0 hdim_y hdim_s
  rwa [hd_add] at hslicing

end MeasureDimHelpers

section FengHuFormulas

/-- **Feng--Hu exact Hausdorff dimension formula for Bernoulli self-affine measures**: for a finite
nonempty contracting diagonal affine IFS on $\mathbb{R}^2$ with $0 < |\alpha_i|, |\beta_i| < 1$,
positive probability weights $p_i > 0$ ($\sum_i p_i = 1$), strictly smaller vertical Lyapunov
exponent $\chi_y < \chi_x$, $\mathbb{P}_p$-almost everywhere injectivity of the coding map
$\Pi$, and exact Hausdorff dimension $d_y$ of the vertical projection $\Pi_y{}_* \mathbb{P}_p$,
the self-affine measure $\mu = \Pi_* \mathbb{P}_p$ has exact Hausdorff dimension
$\frac{h_p}{\chi_x} + \bigl(1 - \frac{\chi_y}{\chi_x}\bigr) d_y$
(Feng and Hu, *Comm. Pure Appl. Math.* 62(11), 2009, 1435–1500, Theorem 2.8 and Theorem 2.11). -/
theorem fengHu_diagonalSelfAffine_measure_dim {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hχ : -∑ i, p i * Real.log |β i| < -∑ i, p i * Real.log |α i|)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S)
    {d_y : ℝ} (hd_y0 : 0 ≤ d_y)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y)) :
    MeasureTheory.HasMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p)
      (ENNReal.ofReal
        ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |α i|) +
          (1 - (-∑ i, p i * Real.log |β i|) / (-∑ i, p i * Real.log |α i|)) * d_y)) := by
  have _ : IsProbabilityMeasure (bernoulliDiagSelfAffineMeasure α β tx ty p) :=
    isProbabilityMeasure_bernoulliDiagSelfAffineMeasure hα0 hα1 hβ0 hβ1 (fun i ↦ (hp0 i).le) hp1
  obtain ⟨hd0, hlo⟩ :=
    lowerMeasureHausdorffDim_diagSelfAffine_ge hα0 hα1 hβ0 hβ1 hp0 hp1 hinj hd_y0 hd_y
  have hup :=
    upperMeasureHausdorffDim_diagSelfAffine_le (tx := tx) hα0 hα1 hβ0 hβ1 hp0 hp1 hχ hd_y0 hd_y hd0
  have hle := MeasureTheory.lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim
    (IsProbabilityMeasure.ne_zero (bernoulliDiagSelfAffineMeasure α β tx ty p))
  exact ⟨le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩

/-- **Feng--Hu conditional slice dimension formula**: under the hypotheses of
`Dynamics.fengHu_diagonalSelfAffine_measure_dim`, if $\mu = \Pi_* \mathbb{P}_p$ has exact
Hausdorff dimension $d_\nu \ge 0$ and its vertical projection $\nu_y = \Pi_y{}_* \mathbb{P}_p$ has
exact Hausdorff dimension $d_y \ge 0$, then for $\nu_y$-almost every $y \in \mathbb{R}$ the
conditional fiber measure `condDistrib (fun z ↦ z 0) (fun z ↦ z 1) μ y` has exact Hausdorff
dimension $d_\nu - d_y$
(Feng and Hu, *Comm. Pure Appl. Math.* 62(11), 2009, 1435–1500, Theorem 2.11). -/
theorem fengHu_diagonalSelfAffine_slice_dim {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hχ : -∑ i, p i * Real.log |β i| < -∑ i, p i * Real.log |α i|)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S)
    {d_y d_ν : ℝ} (hd_y0 : 0 ≤ d_y) (hd_ν0 : 0 ≤ d_ν)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y))
    (hd_ν : MeasureTheory.HasMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p)
      (ENNReal.ofReal d_ν)) :
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      MeasureTheory.HasMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) y)
        (ENNReal.ofReal (d_ν - d_y)) := by
  let h_p := -∑ i, p i * Real.log (p i)
  let χ_x := -∑ i, p i * Real.log |α i|
  let χ_y := -∑ i, p i * Real.log |β i|
  let π_y := affineSimCodingMap β ty
  have hχx_pos : 0 < χ_x := lyapunov_pos_fh hα0 hα1 hp0
  have hproj_eq : bernoulliProjectionEntropy p π_y = χ_y * d_y :=
    bernoulliProjectionEntropy_eq_lyapunov_mul_dim_of_hasMeasureHausdorffDim
      hβ0 hβ1 hp0 hp1 hd_y0 hd_y
  have hproj_le : bernoulliProjectionEntropy p π_y ≤ h_p :=
    bernoulliProjectionEntropy_le_entropy p π_y
  have hd_target0 : 0 ≤ h_p / χ_x + (1 - χ_y / χ_x) * d_y := by
    have hs : 0 ≤ (h_p - χ_y * d_y) / χ_x :=
      div_nonneg (sub_nonneg.mpr (hproj_eq ▸ hproj_le)) hχx_pos.le
    have heq : d_y + (h_p - χ_y * d_y) / χ_x = h_p / χ_x + (1 - χ_y / χ_x) * d_y := by
      field_simp [hχx_pos.ne']; ring
    linarith
  have hd_meas :=
    fengHu_diagonalSelfAffine_measure_dim hα0 hα1 hβ0 hβ1 hp0 hp1 hχ hinj hd_y0 hd_y
  have hd_eq_enn : ENNReal.ofReal d_ν =
      ENNReal.ofReal (h_p / χ_x + (1 - χ_y / χ_x) * d_y) := hd_ν.2.symm.trans hd_meas.2
  have hd_eq : d_ν = h_p / χ_x + (1 - χ_y / χ_x) * d_y :=
    (ENNReal.ofReal_eq_ofReal_iff hd_ν0 hd_target0).mp hd_eq_enn
  have hsub_eq : d_ν - d_y = (h_p - bernoulliProjectionEntropy p π_y) / χ_x := by
    rw [hd_eq, hproj_eq]
    field_simp [hχx_pos.ne']
    ring
  rw [hsub_eq]
  exact hasMeasureHausdorffDim_condDistrib_bernoulliDiagSelfAffineMeasure_ae
    hα0 hα1 hβ0 hβ1 hp0 hp1 hinj

end FengHuFormulas

section Corollaries

/-- **Almost-everywhere horizontal slice Hausdorff dimension lower bound**: under the hypotheses
of `Dynamics.fengHu_diagonalSelfAffine_slice_dim`, for
`bernoulliSelfSimilarMeasure β ty p`-almost every $y \in \mathbb{R}$, the horizontal slice
$\Lambda_y = \{x \in \mathbb{R} : (x, y) \in \Lambda\}$ of the attractor satisfies
`ENNReal.ofReal (d_ν - d_y) ≤ dimH (horizontalSlice (diagAffineAttractor α β tx ty) y)`. -/
theorem fengHu_ae_le_dimH_horizontalSlice {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hχ : -∑ i, p i * Real.log |β i| < -∑ i, p i * Real.log |α i|)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S)
    {d_y d_ν : ℝ} (hd_y0 : 0 ≤ d_y) (hd_ν0 : 0 ≤ d_ν)
    (hd_y : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure β ty p)
      (ENNReal.ofReal d_y))
    (hd_ν : MeasureTheory.HasMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p)
      (ENNReal.ofReal d_ν)) :
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      ENNReal.ofReal (d_ν - d_y) ≤ dimH (horizontalSlice (diagAffineAttractor α β tx ty) y) := by
  classical
  let μ := bernoulliDiagSelfAffineMeasure α β tx ty p
  let ν := bernoulliSelfSimilarMeasure β ty p
  let Λ := diagAffineAttractor α β tx ty
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  have hX : Measurable X := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hY : Measurable Y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bernoulliDiagSelfAffineMeasure hα0 hα1 hβ0 hβ1 (fun i ↦ (hp0 i).le) hp1
  have _ : IsProbabilityMeasure ν := by
    dsimp [ν]; rw [← map_proj_one_bernoulliDiagSelfAffineMeasure (tx := tx) hα0 hα1 hβ0 hβ1]
    exact (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hXY : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Y z, X z)) := hY.prodMk hX
  have hΛ_cpt : IsCompact Λ := isCompact_diagAffineAttractor (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1
  have hcomp : μ.map (fun z ↦ (Y z, X z)) = ν.compProd (ProbabilityTheory.condDistrib X Y μ) := by
    have h := ProbabilityTheory.compProd_map_condDistrib (μ := μ) hY.aemeasurable hX.aemeasurable
    have hmapY : μ.map Y = ν :=
      map_proj_one_bernoulliDiagSelfAffineMeasure (tx := tx) hα0 hα1 hβ0 hβ1
    rw [← hmapY]; exact h.symm
  have hswap_eq :
      (fun q : ℝ × ℝ ↦ (q.2, q.1)) '' (euclid2Equiv '' Λ) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1, x 0)) '' Λ := by
    rw [← Set.image_comp]; rfl
  have hswap_meas : MeasurableSet ((fun q : ℝ × ℝ ↦ (q.2, q.1)) '' (euclid2Equiv '' Λ))ᶜ := by
    rw [hswap_eq]
    exact (hΛ_cpt.image
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).isClosed.measurableSet.compl
  have hzero_prod : (ν.compProd (ProbabilityTheory.condDistrib X Y μ))
      ((fun q : ℝ × ℝ ↦ (q.2, q.1)) '' (euclid2Equiv '' Λ))ᶜ = 0 := by
    rw [← hcomp, Measure.map_apply hXY hswap_meas]
    refine measure_mono_null (fun z hz ↦ ?_)
      (bernoulliDiagSelfAffineMeasure_support hα0 hα1 hβ0 hβ1)
    intro hzΛ
    apply hz
    exact ⟨(z 0, z 1), ⟨z, hzΛ, rfl⟩, rfl⟩
  have hae_pair : ∀ᵐ q ∂(ν.compProd (ProbabilityTheory.condDistrib X Y μ)),
      q ∈ (fun q : ℝ × ℝ ↦ (q.2, q.1)) '' (euclid2Equiv '' Λ) := by
    rw [ae_iff]; exact hzero_prod
  have hae_slice : ∀ᵐ y ∂ν, ∀ᵐ x ∂(ProbabilityTheory.condDistrib X Y μ y),
      x ∈ horizontalSlice Λ y := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hae_pair] with y hy
    filter_upwards [hy] with x hx
    rcases hx with ⟨⟨x', y'⟩, ⟨z, hzΛ, hzeq⟩, hswap⟩
    rw [euclid2Equiv_apply] at hzeq
    have hxy : x' = x ∧ y' = y := by
      have := congrArg Prod.swap hswap
      simpa using this
    have hz0 : z 0 = x := (congrArg Prod.fst hzeq).trans hxy.1
    have hz1 : z 1 = y := (congrArg Prod.snd hzeq).trans hxy.2
    rw [mem_horizontalSlice_iff]
    have hzeq' : z = euclid2 x y := by ext i; fin_cases i <;> simp [hz0, hz1]
    exact hzeq' ▸ hzΛ
  have hdim_ae :=
    fengHu_diagonalSelfAffine_slice_dim hα0 hα1 hβ0 hβ1 hp0 hp1 hχ hinj hd_y0 hd_ν0 hd_y hd_ν
  filter_upwards [hae_slice, hdim_ae] with y hy_slice hy_dim
  have hy_compl : ProbabilityTheory.condDistrib X Y μ y (horizontalSlice Λ y)ᶜ = 0 := by
    change ProbabilityTheory.condDistrib X Y μ y {x | ¬ x ∈ horizontalSlice Λ y} = 0
    rw [← ae_iff]; exact hy_slice
  exact hy_dim.2 ▸ MeasureTheory.upperMeasureHausdorffDim_le_of_compl_eq_zero hy_compl

end Corollaries

section BaseCasesAndSharpness

private lemma bernoulliDiagSelfAffineMeasure_dirac_of_forall_fixed {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (α β tx ty p : ι → ℝ)
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {x₀ y₀ : ℝ} (hfix_x : ∀ i, affineSimIFS α tx i x₀ = x₀)
    (hfix_y : ∀ i, affineSimIFS β ty i y₀ = y₀) :
    bernoulliDiagSelfAffineMeasure α β tx ty p = Measure.dirac (euclid2 x₀ y₀) := by
  have _ : Nonempty ι := by
    by_contra! hempty
    simp at hp1
  have _ := isProbabilityMeasure_bernoulliDiagSelfAffineMeasure (tx := tx) (ty := ty)
    hα0 hα1 hβ0 hβ1 hp0 hp1
  have hrange_x : ∀ ω : ℕ → ι, affineSimCodingMap α tx ω = x₀ := fun ω ↦ by
    have hmem : affineSimCodingMap α tx ω ∈ Set.range (affineSimCodingMap α tx) :=
      Set.mem_range_self ω
    have hsub : Set.range (affineSimCodingMap α tx) ⊆ {x₀} :=
      range_affineSimCodingMap_subset_of_mapsTo_abs hα0 hα1 isClosed_singleton
        (Set.singleton_nonempty x₀) fun i x hx ↦ by
          rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hfix_x i]
    exact hsub hmem
  have hrange_y : ∀ ω : ℕ → ι, affineSimCodingMap β ty ω = y₀ := fun ω ↦ by
    have hmem : affineSimCodingMap β ty ω ∈ Set.range (affineSimCodingMap β ty) :=
      Set.mem_range_self ω
    have hsub : Set.range (affineSimCodingMap β ty) ⊆ {y₀} :=
      range_affineSimCodingMap_subset_of_mapsTo_abs hβ0 hβ1 isClosed_singleton
        (Set.singleton_nonempty y₀) fun i y hy ↦ by
          rw [Set.mem_singleton_iff] at hy ⊢; rw [hy, hfix_y i]
    exact hsub hmem
  have hconst : diagAffineCodingMap α β tx ty = fun _ ↦ euclid2 x₀ y₀ := funext fun ω ↦ by
    rw [diagAffineCodingMap_def, hrange_x ω, hrange_y ω]
  rw [bernoulliDiagSelfAffineMeasure_def, hconst,
    Measure.map_const (bernoulliSymMeasure p) (euclid2 x₀ y₀)]
  have hp_univ : bernoulliSymMeasure p Set.univ = 1 := by
    simpa using bernoulliSymMeasure_wordCylinder hp0 hp1 ([] : Word ι)
  rw [hp_univ, one_smul]

/-- **Single-branch base case for the Feng--Hu measure dimension formula**: when
`Fintype.card ι = 1`, `bernoulliDiagSelfAffineMeasure α β tx ty p` collapses to a Dirac mass at the
unique fixed point $(x_0, y_0)$ and has exact Hausdorff dimension `0`, matching the Feng--Hu
formula. -/
theorem hasMeasureHausdorffDim_bernoulliDiagSelfAffineMeasure_of_card_eq_one {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : Fintype.card ι = 1) {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.HasMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β tx ty p)
      (ENNReal.ofReal 0) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let x₀ := tx i₀ / (1 - α i₀); let y₀ := ty i₀ / (1 - β i₀)
  have h1α : 1 - α i₀ ≠ 0 := by have := (le_abs_self (α i₀)).trans_lt (hα1 i₀); linarith
  have h1β : 1 - β i₀ ≠ 0 := by have := (le_abs_self (β i₀)).trans_lt (hβ1 i₀); linarith
  have hμ := bernoulliDiagSelfAffineMeasure_dirac_of_forall_fixed α β tx ty p hα0 hα1 hβ0 hβ1
    (fun i ↦ (hp0 i).le) hp1
    (x₀ := x₀) (y₀ := y₀)
    (fun i ↦ by rw [hi₀ i, affineSimIFS_apply]; dsimp [x₀]; field_simp [h1α]; ring)
    (fun i ↦ by rw [hi₀ i, affineSimIFS_apply]; dsimp [y₀]; field_simp [h1β]; ring)
  rw [hμ, ENNReal.ofReal_zero]
  exact MeasureTheory.hasMeasureHausdorffDim_dirac (euclid2 x₀ y₀)

/-- **Single-branch base case for the Feng--Hu slice dimension formula**: when
`Fintype.card ι = 1`, the conditional distribution of $z_0$ given $z_1$ is `Measure.dirac x₀`
almost everywhere under `bernoulliSelfSimilarMeasure β ty p` and has exact Hausdorff dimension
`0`. -/
theorem condDistrib_bernoulliDiagSelfAffineMeasure_of_card_eq_one {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : Fintype.card ι = 1) {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      MeasureTheory.HasMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) y)
        (ENNReal.ofReal 0) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let x₀ := tx i₀ / (1 - α i₀); let y₀ := ty i₀ / (1 - β i₀)
  have h1α : 1 - α i₀ ≠ 0 := by have := (le_abs_self (α i₀)).trans_lt (hα1 i₀); linarith
  have h1β : 1 - β i₀ ≠ 0 := by have := (le_abs_self (β i₀)).trans_lt (hβ1 i₀); linarith
  have hμ := bernoulliDiagSelfAffineMeasure_dirac_of_forall_fixed α β tx ty p hα0 hα1 hβ0 hβ1
    (fun i ↦ (hp0 i).le) hp1
    (x₀ := x₀) (y₀ := y₀)
    (fun i ↦ by rw [hi₀ i, affineSimIFS_apply]; dsimp [x₀]; field_simp [h1α]; ring)
    (fun i ↦ by rw [hi₀ i, affineSimIFS_apply]; dsimp [y₀]; field_simp [h1β]; ring)
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  have hX : Measurable X := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hY : Measurable Y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hν : bernoulliSelfSimilarMeasure β ty p = Measure.dirac y₀ := by
    rw [← map_proj_one_bernoulliDiagSelfAffineMeasure (tx := tx) hα0 hα1 hβ0 hβ1, hμ]
    ext s hs
    rw [Measure.map_apply hY hs, Measure.dirac_apply' (euclid2 x₀ y₀) (hY hs),
      Measure.dirac_apply' y₀ hs]
    rfl
  have hmapY : (bernoulliDiagSelfAffineMeasure α β tx ty p).map Y = Measure.dirac y₀ := by
    simpa [Y, map_proj_one_bernoulliDiagSelfAffineMeasure (tx := tx) hα0 hα1 hβ0 hβ1] using hν
  have hy₀_ne : (bernoulliDiagSelfAffineMeasure α β tx ty p).map Y {y₀} ≠ 0 := by
    rw [hmapY, Measure.dirac_apply' y₀ (measurableSet_singleton y₀), Set.indicator_of_mem rfl]
    exact one_ne_zero
  have hcond : ProbabilityTheory.condDistrib X Y
      (bernoulliDiagSelfAffineMeasure α β tx ty p) y₀ = Measure.dirac x₀ := by
    ext s hs
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hY hX y₀ hy₀_ne s, hmapY,
      Measure.dirac_apply' y₀ (measurableSet_singleton y₀), Set.indicator_of_mem rfl,
      Pi.one_apply, inv_one, one_mul, hμ,
      Measure.map_apply (hY.prodMk hX) ((measurableSet_singleton y₀).prod hs),
      Measure.dirac_apply' (euclid2 x₀ y₀)
        ((hY.prodMk hX) ((measurableSet_singleton y₀).prod hs)),
      Measure.dirac_apply' x₀ hs]
    by_cases hxs : x₀ ∈ s <;> simp [X, Y, hxs]
  rw [hν, ae_iff]
  refine measure_mono_null (t := ({y₀} : Set ℝ)ᶜ) (fun y hy (hyeq : y ∈ ({y₀} : Set ℝ)) ↦ ?_)
    (by rw [Measure.dirac_apply' y₀ (measurableSet_singleton y₀).compl]; simp)
  dsimp only at hy
  rw [Set.mem_singleton_iff.mp hyeq] at hy
  apply hy
  rw [hcond, ENNReal.ofReal_zero]
  exact MeasureTheory.hasMeasureHausdorffDim_dirac x₀

/-- **Sharpness of the `bernoulliSymMeasure`-a.e. injectivity hypothesis `hinj`**: when
$\iota = \mathrm{Fin}\, 2$ with uniform weights $p_0 = p_1 = 1/2$ and identical diagonal branches
$f_0(x, y) = f_1(x, y) = (\tfrac{1}{3} x, \tfrac{1}{2} y)$, the measure
`bernoulliDiagSelfAffineMeasure` equals `Measure.dirac (0, 0)` of exact Hausdorff dimension $0$,
whereas the symbolic entropy-over-Lyapunov ratio $\log 2 / \log 3$ is strictly positive. -/
theorem bernoulliDiagSelfAffineMeasure_identicalBranches_eq_dirac :
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let t : Fin 2 → ℝ := fun _ ↦ 0
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    bernoulliDiagSelfAffineMeasure α β t t p = Measure.dirac (euclid2 0 0) ∧
      MeasureTheory.HasMeasureHausdorffDim (bernoulliDiagSelfAffineMeasure α β t t p) 0 ∧
      0 < (-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |α i|) := by
  intro α β t p
  have hα0 : ∀ i : Fin 2, 0 < |α i| := fun _ ↦ by norm_num [α]
  have hα1 : ∀ i : Fin 2, |α i| < 1 := fun _ ↦ by norm_num [α]
  have hβ0 : ∀ i : Fin 2, 0 < |β i| := fun _ ↦ by norm_num [β]
  have hβ1 : ∀ i : Fin 2, |β i| < 1 := fun _ ↦ by norm_num [β]
  have hp0 : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
  have hp1 : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hμ := bernoulliDiagSelfAffineMeasure_dirac_of_forall_fixed α β t t p hα0 hα1 hβ0 hβ1
    (fun i ↦ (hp0 i).le) hp1 (x₀ := 0) (y₀ := 0)
    (fun i ↦ by simp [affineSimIFS_apply, α, t])
    (fun i ↦ by simp [affineSimIFS_apply, β, t])
  have hent_pos :
      0 < (-∑ i : Fin 2, p i * Real.log (p i)) / (-∑ i : Fin 2, p i * Real.log |α i|) := by
    refine div_pos ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_pos (fun i _ ↦ by
        nlinarith [hp0 i, Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)])
        Finset.univ_nonempty
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_pos (fun i _ ↦ by
        nlinarith [hp0 i, Real.log_neg (hα0 i) (hα1 i)]) Finset.univ_nonempty
  exact ⟨hμ, hμ ▸ MeasureTheory.hasMeasureHausdorffDim_dirac (euclid2 0 0), hent_pos⟩

end BaseCasesAndSharpness

end Dynamics
