module

public import PaperLib.Statistics.GaussianProcess.IsotropicCorrelation

import PaperLib.MeasureTheory.Geometric.SubspaceBall
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euclid's Hat Compactly Supported Isotropic Correlation Family

This module defines Euclid's hat (radial ball self-convolution) correlation family
`ProbabilityTheory.euclidHatCorrelation` in arbitrary dimension $d \in \mathbb{N}$:
$$\psi_d(r; a) =
  \begin{cases}
    \dfrac{\int_{r/a}^{1} (1 - u^2)^{(d - 1)/2}\,\mathrm{d}u}
          {\int_{0}^{1} (1 - u^2)^{(d - 1)/2}\,\mathrm{d}u}, & 0 \le r \le a, \\[6pt]
    0, & r > a,
  \end{cases}$$
proves $\psi_d(\cdot; a) \in \Phi_d$ for all $d \in \mathbb{N}$ and $a > 0$ via the normalized
self-convolution of the closed ball $B(0, 1/2) \subset \mathbb{R}^d$, and establishes a general
scale-mixture sufficiency criterion
(`ProbabilityTheory.isIsotropicCorrelation_euclidHat_scaleMixture`) for constructing additional
compactly supported correlation functions in $\Phi_d$.

## Main declarations

* `ProbabilityTheory.euclidHatCorrelation`: Euclid's hat radial correlation function
  $\psi_d(r; a)$.
* `ProbabilityTheory.isIsotropicCorrelation_euclidHatCorrelation`: membership
  $\psi_d(\cdot; a) \in \Phi_d$ for all $d \in \mathbb{N}$ and $a > 0$.
* `ProbabilityTheory.isIsotropicCorrelation_euclidHat_scaleMixture`: scale-mixture sufficiency
  lifting nonnegative $L^1(0, 1)$ mixtures of rescaled Euclid's hat kernels into $\Phi_d$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Helpers

private lemma posSemidef_congr_entry {X : Type*} {K L : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (h : ∀ x y, K x y = L x y) :
    Matrix.PosSemidef L := by
  have heq : K = L := funext fun x ↦ funext fun y ↦ h x y
  exact heq ▸ hK

private lemma posSemidef_mul_self {X : Type*} (f : X → ℝ) :
    Matrix.PosSemidef (fun x y ↦ f x * f y) := by
  refine ⟨by ext x y; exact mul_comm (f y) (f x), fun v ↦ ?_⟩
  have hsq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (f i * f j) * vj) =
      (v.sum fun i vi ↦ vi * f i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma posSemidef_integral {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Ω → X → X → ℝ} (hK : ∀ᵐ ω ∂μ, Matrix.PosSemidef (K ω))
    (hint : ∀ x y, Integrable (fun ω ↦ K ω x y) μ) :
    Matrix.PosSemidef (fun x y ↦ ∫ ω, K ω x y ∂μ) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    change (∫ ω, K ω y x ∂μ) = ∫ ω, K ω x y ∂μ
    refine integral_congr_ae ?_
    filter_upwards [hK] with ω hω
    exact congrFun (congrFun hω.1 x) y
  · have hsum_eq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (∫ ω, K ω i j ∂μ) * vj) =
        ∫ ω, v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * K ω i j * vj ∂μ := by
      simp only [Finsupp.sum, star_trivial]
      have hint_term (i j : X) : Integrable (fun ω ↦ v i * K ω i j * v j) μ := by
        have h1 : Integrable (fun ω ↦ v i * (K ω i j * v j)) μ :=
          ((hint i j).mul_const (v j)).const_mul (v i)
        exact h1.congr (Eventually.of_forall fun ω ↦ by ring)
      have h_inner (i : X) :
          (∑ j ∈ v.support, v i * (∫ ω, K ω i j ∂μ) * v j) =
            ∫ ω, ∑ j ∈ v.support, v i * K ω i j * v j ∂μ := by
        rw [integral_finsetSum v.support fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpull : (∫ ω, v i * K ω i j * v j ∂μ) = v i * (∫ ω, K ω i j ∂μ) * v j := by
          have : (fun ω ↦ v i * K ω i j * v j) = fun ω ↦ (v i * v j) * K ω i j := by
            ext ω; ring
          rw [this, integral_const_mul]; ring
        exact hpull.symm
      simp_rw [h_inner]
      rw [integral_finsetSum v.support fun i _ ↦
        integrable_finsetSum v.support fun j _ ↦ hint_term i j]
    rw [hsum_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hK] with ω hω
    exact hω.2 v

private noncomputable def euclidHatIntegrand (d : ℕ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)

private lemma euclidHatIntegrand_nonneg (d : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ euclidHatIntegrand d u := by
  refine Real.rpow_nonneg (sub_nonneg.mpr ?_) _
  rw [← sq_abs]
  have habs : |u| ≤ 1 := abs_le.mpr hu
  nlinarith [abs_nonneg u]

private lemma integrableOn_Icc_euclidHatIntegrand (d : ℕ) :
    IntegrableOn (euclidHatIntegrand d) (Set.Icc (0 : ℝ) 1) volume := by
  have hpos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have hIoo := TauCeti.integrableOn_Ioo_one_sub_sq_rpow hpos
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hcongr : IntegrableOn (euclidHatIntegrand d) (Set.Ioo (0 : ℝ) 1) volume :=
    (hIoo.mono_set hsub).congr_fun
      (fun u _ ↦ by dsimp [euclidHatIntegrand]; congr 1; ring) measurableSet_Ioo
  exact hcongr.congr_set_ae Ioo_ae_eq_Icc.symm

private lemma intervalIntegrable_euclidHatIntegrand (d : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (euclidHatIntegrand d) volume a b := by
  have hIcc := integrableOn_Icc_euclidHatIntegrand d
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hIcc
  have hsub : Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Set.uIcc_subset_Icc ha hb
  exact hIcc.mono_set hsub

private lemma euclidHatNormConst_pos (d : ℕ) :
    0 < ∫ u : ℝ in (0 : ℝ)..1, euclidHatIntegrand d u := by
  have h1 : IntervalIntegrable (euclidHatIntegrand d) volume 0 (1 / 2) :=
    intervalIntegrable_euclidHatIntegrand d ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have h2 : IntervalIntegrable (euclidHatIntegrand d) volume (1 / 2) 1 :=
    intervalIntegrable_euclidHatIntegrand d ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hcont : ContinuousOn (euclidHatIntegrand d) (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.rpow_const
      ((continuous_const.sub (continuous_pow 2)).continuousOn) fun u hu ↦ Or.inl ?_
    have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    linarith
  have hpos_left : 0 < ∫ u : ℝ in (0 : ℝ)..(1 / 2), euclidHatIntegrand d u := by
    refine intervalIntegral.integral_pos (by norm_num) hcont (fun u hu ↦ ?_)
      ⟨(0 : ℝ), ⟨le_rfl, by norm_num⟩, ?_⟩
    · exact euclidHatIntegrand_nonneg d ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · simp [euclidHatIntegrand]
  have hnonneg_right : 0 ≤ ∫ u : ℝ in (1 / 2 : ℝ)..1, euclidHatIntegrand d u := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    exact euclidHatIntegrand_nonneg d ⟨by linarith [hu.1], hu.2⟩
  linarith

private lemma integral_euclidHatIntegrand_le (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ u : ℝ in r..1, euclidHatIntegrand d u ≤ ∫ u : ℝ in (0 : ℝ)..1, euclidHatIntegrand d u := by
  have h1 : IntervalIntegrable (euclidHatIntegrand d) volume 0 r :=
    intervalIntegrable_euclidHatIntegrand d ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩
  have h2 : IntervalIntegrable (euclidHatIntegrand d) volume r 1 :=
    intervalIntegrable_euclidHatIntegrand d ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h0r : 0 ≤ ∫ u : ℝ in (0 : ℝ)..r, euclidHatIntegrand d u :=
    intervalIntegral.integral_nonneg hr0 fun u hu ↦
      euclidHatIntegrand_nonneg d ⟨by linarith [hu.1], hu.2.trans hr1⟩
  linarith

private lemma integral_euclidHatIntegrand_nonneg (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ ∫ u : ℝ in r..1, euclidHatIntegrand d u :=
  intervalIntegral.integral_nonneg hr1 fun u hu ↦
    euclidHatIntegrand_nonneg d ⟨by linarith [hu.1], hu.2⟩

private noncomputable def halfBallInd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)).indicator
    (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x

private lemma measurable_halfBallInd (n : ℕ) : Measurable (halfBallInd n) :=
  measurable_const.indicator measurableSet_closedBall

private noncomputable def halfBallSelfConv (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin (n + 1)), halfBallInd n (z - v) * halfBallInd n z

private lemma integrable_halfBall_prod (n : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      halfBallInd n (z - x) * halfBallInd n (z - y)) volume := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let B : Set E := Metric.closedBall y (1 / 2)
  have hmeas : Measurable (fun z : E ↦ halfBallInd n (z - x) * halfBallInd n (z - y)) :=
    ((measurable_halfBallInd n).comp (measurable_id.sub measurable_const)).mul
      ((measurable_halfBallInd n).comp (measurable_id.sub measurable_const))
  have hfin : (volume B) ≠ ⊤ := (isCompact_closedBall y (1 / 2)).measure_lt_top.ne
  have hint_ind : Integrable (B.indicator fun _ : E ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hfin))
  refine hint_ind.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs]
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz]
    have hbd (w : E) : |halfBallInd n w| ≤ 1 := by
      unfold halfBallInd
      by_cases hw : w ∈ Metric.closedBall (0 : E) (1 / 2)
      · rw [Set.indicator_of_mem hw, Pi.one_apply, abs_one]
      · rw [Set.indicator_of_notMem hw, abs_zero]; norm_num
    rw [abs_mul]
    nlinarith [hbd (z - x), hbd (z - y), abs_nonneg (halfBallInd n (z - x)),
      abs_nonneg (halfBallInd n (z - y))]
  · have hnot : z - y ∉ Metric.closedBall (0 : E) (1 / 2) := by
      simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz
    have hzero : halfBallInd n (z - y) = 0 := Set.indicator_of_notMem hnot _
    rw [Set.indicator_of_notMem hz, hzero, mul_zero, abs_zero]

private lemma halfBallSelfConv_zero_pos (n : ℕ) : 0 < halfBallSelfConv n 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have heq : (fun z : E ↦ halfBallInd n (z - 0) * halfBallInd n z) =
      (Metric.closedBall (0 : E) (1 / 2)).indicator (1 : E → ℝ) := by
    ext z
    rw [sub_zero]
    by_cases hz : z ∈ Metric.closedBall (0 : E) (1 / 2)
    · simp only [halfBallInd, Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    · simp only [halfBallInd, Set.indicator_of_notMem hz, mul_zero]
  rw [halfBallSelfConv, heq, integral_indicator_one measurableSet_closedBall,
    Measure.real, EuclideanSpace.volume_closedBall_toReal_eq (n + 1) (by norm_num)]
  exact mul_pos (EuclideanSpace.unitBallVolume_pos (n + 1)) (pow_pos (by norm_num) _)

private lemma halfBallSelfConv_eq_norm_smul_basis_zero (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    halfBallSelfConv n v =
      halfBallSelfConv n (‖v‖ • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e₀ : E := EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0
  let w : E := ‖v‖ • e₀
  by_cases hvw : v = w
  · calc halfBallSelfConv n v = halfBallSelfConv n w := by rw [hvw]
      _ = halfBallSelfConv n (‖v‖ • e₀) := rfl
  · have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0
    have hw_norm : ‖w‖ = ‖v‖ := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg v), he₀_norm, mul_one]
    let u : E := v - w
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hvw
    let L : Submodule ℝ E := Submodule.span ℝ {u}
    let S : Submodule ℝ E := Lᗮ
    let T : E ≃ₗᵢ[ℝ] E := S.reflection
    have hsum_orth : v + w ∈ S := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [real_inner_smul_left]
      have huv : inner ℝ u (v + w) = 0 := by
        dsimp only [u]
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm w v,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm]
        ring
      rw [huv, mul_zero]
    have hu_proj : S.starProjection u = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span (Set.mem_singleton u)
    have hTu : T u = -u := by
      change S.reflection u = -u
      rw [Submodule.reflection_apply, hu_proj, smul_zero, zero_sub]
    have hTsum : T (v + w) = v + w := (S.reflection_eq_self_iff (v + w)).mpr hsum_orth
    have hTv : T v = w := by
      have h2v : (2 : ℝ) • v = (v + w) + u := by dsimp [u]; module
      have h2w : (2 : ℝ) • w = (v + w) - u := by dsimp [u]; module
      have hmap : (2 : ℝ) • T v = (2 : ℝ) • w := by
        calc (2 : ℝ) • T v = T ((2 : ℝ) • v) := (T.map_smul (2 : ℝ) v).symm
          _ = T ((v + w) + u) := by rw [h2v]
          _ = T (v + w) + T u := T.map_add _ _
          _ = (v + w) + (-u) := by rw [hTsum, hTu]
          _ = (2 : ℝ) • w := by rw [← sub_eq_add_neg, h2w]
      exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) hmap
    have hmp : MeasurePreserving T volume volume := T.measurePreserving
    have hinj : ∫ z : E, halfBallInd n (T z - w) * halfBallInd n (T z) =
        ∫ z : E, halfBallInd n (z - v) * halfBallInd n z := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have h1 : ‖T z - w‖ = ‖z - v‖ := by
        rw [← hTv, ← T.map_sub, T.norm_map]
      have h2 : ‖T z‖ = ‖z‖ := T.norm_map z
      have heq1 : halfBallInd n (T z - w) = halfBallInd n (z - v) := by
        by_cases hzm : ‖z - v‖ ≤ 1 / 2
        · have hm1 : T z - w ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right, h1] using hzm
          have hm2 : z - v ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hzm
          simp only [halfBallInd, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply]
        · have hm1 : T z - w ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right, h1] using hzm
          have hm2 : z - v ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hzm
          simp only [halfBallInd]
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      have heq2 : halfBallInd n (T z) = halfBallInd n z := by
        by_cases hzn : ‖z‖ ≤ 1 / 2
        · have hn1 : T z ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right, h2] using hzn
          have hn2 : z ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hzn
          simp only [halfBallInd, Set.indicator_of_mem hn1, Set.indicator_of_mem hn2, Pi.one_apply]
        · have hn1 : T z ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right, h2] using hzn
          have hn2 : z ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hzn
          simp only [halfBallInd]
          rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
      dsimp only
      rw [heq1, heq2]
    rw [halfBallSelfConv, halfBallSelfConv, ← hinj]
    dsimp only [w, e₀]
    exact hmp.integral_comp T.toHomeomorph.measurableEmbedding
      (fun z : E ↦ halfBallInd n (z - w) * halfBallInd n z)

private noncomputable def splitEuclidSucc (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

private lemma measurePreserving_splitEuclidSucc (n : ℕ) :
    MeasurePreserving (splitEuclidSucc n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  exact (h3.comp h2).comp h1

private lemma splitEuclidSucc_symm_apply_zero (n : ℕ)
    (u : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ((splitEuclidSucc n).symm (u, y)).ofLp 0 = u := by
  dsimp [splitEuclidSucc]
  change (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 u y.ofLp) 0 = u
  exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ ℝ) 0 u y.ofLp

private lemma splitEuclidSucc_symm_apply_succ (n : ℕ)
    (u : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ((splitEuclidSucc n).symm (u, y)).ofLp (Fin.succ j) = y.ofLp j := by
  dsimp [splitEuclidSucc]
  change (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 u y.ofLp) (Fin.succ j) = y.ofLp j
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ ℝ) 0 u y.ofLp j

private lemma norm_sq_splitEuclidSucc_symm (n : ℕ)
    (u : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖(splitEuclidSucc n).symm (u, y)‖ ^ 2 = u ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, splitEuclidSucc_symm_apply_zero,
    splitEuclidSucc_symm_apply_succ]

private lemma norm_sq_splitEuclidSucc_symm_sub_basis_zero (n : ℕ)
    (r u : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖(splitEuclidSucc n).symm (u, y) - r • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0‖ ^ 2 =
      (u - r) ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : ((splitEuclidSucc n).symm (u, y) -
      r • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0).ofLp 0 = u - r := by
    simp [splitEuclidSucc_symm_apply_zero]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
  have hj : ((splitEuclidSucc n).symm (u, y) -
      r • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0).ofLp (Fin.succ j) = y.ofLp j := by
    simp [splitEuclidSucc_symm_apply_succ, Fin.succ_ne_zero]
  rw [hj]

private lemma halfBallSelfConv_smul_basis_zero_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    halfBallSelfConv n (r • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0) =
      if r ≤ 1 then
        EuclideanSpace.unitBallVolume n * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
          ∫ v : ℝ in r..1, euclidHatIntegrand (n + 1) v
      else 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F := EuclideanSpace ℝ (Fin n)
  let e₀ : E := EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0
  let e := splitEuclidSucc n
  have hmp : MeasurePreserving e.symm volume volume := (measurePreserving_splitEuclidSucc n).symm
  let g : E → ℝ := fun z ↦ halfBallInd n (z - r • e₀) * halfBallInd n z
  have hg_int : Integrable g volume := integrable_halfBall_prod n (r • e₀) 0 |>.congr
    (Eventually.of_forall fun z ↦ by simp [g])
  have hg_comp_int : Integrable (fun p : ℝ × F ↦ g (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
  have hconv_prod : halfBallSelfConv n (r • e₀) =
      ∫ u : ℝ, ∫ y : F, g (e.symm (u, y)) := by
    rw [halfBallSelfConv, ← hmp.integral_comp' g]
    exact MeasureTheory.integral_prod (fun p : ℝ × F ↦ g (e.symm p)) hg_comp_int
  have hslice (u : ℝ) :
      (∫ y : F, g (e.symm (u, y))) =
        if max (u ^ 2) ((u - r) ^ 2) ≤ 1 / 4 then
          EuclideanSpace.unitBallVolume n *
            (1 / 4 - max (u ^ 2) ((u - r) ^ 2)) ^ ((n : ℝ) / 2)
        else 0 := by
    by_cases hu : max (u ^ 2) ((u - r) ^ 2) ≤ 1 / 4
    · rw [ite_eq_left hu]
      set Rsq : ℝ := 1 / 4 - max (u ^ 2) ((u - r) ^ 2)
      have hRsq : 0 ≤ Rsq := sub_nonneg.mpr hu
      set R : ℝ := Real.sqrt Rsq
      have heq_y : (fun y : F ↦ g (e.symm (u, y))) =
          (Metric.closedBall (0 : F) R).indicator (1 : F → ℝ) := by
        ext y
        dsimp only [g]
        have hcond : (‖e.symm (u, y) - r • e₀‖ ≤ 1 / 2 ∧ ‖e.symm (u, y)‖ ≤ 1 / 2) ↔
            ‖y‖ ≤ R := by
          have hn1 : ‖e.symm (u, y) - r • e₀‖ ^ 2 = (u - r) ^ 2 + ‖y‖ ^ 2 :=
            norm_sq_splitEuclidSucc_symm_sub_basis_zero n r u y
          have hn2 : ‖e.symm (u, y)‖ ^ 2 = u ^ 2 + ‖y‖ ^ 2 :=
            norm_sq_splitEuclidSucc_symm n u y
          have hsq1 : (‖e.symm (u, y) - r • e₀‖ ≤ 1 / 2) ↔
              ‖e.symm (u, y) - r • e₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            constructor
            · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
            · intro h; nlinarith [norm_nonneg (e.symm (u, y) - r • e₀)]
          have hsq2 : (‖e.symm (u, y)‖ ≤ 1 / 2) ↔ ‖e.symm (u, y)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            constructor
            · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
            · intro h; nlinarith [norm_nonneg (e.symm (u, y))]
          have hsq3 : ‖y‖ ≤ R ↔ ‖y‖ ^ 2 ≤ Rsq := by
            rw [← Real.sq_sqrt hRsq]
            constructor
            · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
            · intro h; nlinarith [norm_nonneg y, Real.sqrt_nonneg Rsq]
          rw [hsq1, hsq2, hsq3, hn1, hn2]
          norm_num [Rsq]
          constructor
          · intro h
            have hmax : max (u ^ 2) ((u - r) ^ 2) ≤ 1 / 4 - ‖y‖ ^ 2 :=
              max_le (by linarith [h.2]) (by linarith [h.1])
            linarith
          · intro h
            have hmax : max (u ^ 2) ((u - r) ^ 2) ≤ 1 / 4 - ‖y‖ ^ 2 := by linarith
            exact ⟨by linarith [le_max_right (u ^ 2) ((u - r) ^ 2)],
              by linarith [le_max_left (u ^ 2) ((u - r) ^ 2)]⟩
        by_cases hy : ‖y‖ ≤ R
        · have h12 := hcond.mpr hy
          have hmem1 : e.symm (u, y) - r • e₀ ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using h12.1
          have hmem2 : e.symm (u, y) ∈ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using h12.2
          have hmemy : y ∈ Metric.closedBall (0 : F) R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy
          simp only [halfBallInd]
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2,
            Set.indicator_of_mem hmemy]
          simp
        · have hnoty : y ∉ Metric.closedBall (0 : F) R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hnot : ¬ (‖e.symm (u, y) - r • e₀‖ ≤ 1 / 2 ∧ ‖e.symm (u, y)‖ ≤ 1 / 2) :=
            fun h ↦ hy (hcond.mp h)
          rw [not_and_or] at hnot
          rcases hnot with h1 | h2
          · have hnot1 : e.symm (u, y) - r • e₀ ∉ Metric.closedBall (0 : E) (1 / 2) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using h1
            simp only [halfBallInd]
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnoty, zero_mul]
          · have hnot2 : e.symm (u, y) ∉ Metric.closedBall (0 : E) (1 / 2) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using h2
            simp only [halfBallInd]
            rw [Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnoty, mul_zero]
      rw [heq_y, integral_indicator_one measurableSet_closedBall, Measure.real,
        EuclideanSpace.volume_closedBall_toReal_eq n (Real.sqrt_nonneg Rsq)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hRsq]
      ring_nf
    · rw [ite_eq_right hu]
      push Not at hu
      have hzero : (fun y : F ↦ g (e.symm (u, y))) = fun _ ↦ 0 := by
        ext y
        dsimp only [g]
        have hn1 : ‖e.symm (u, y) - r • e₀‖ ^ 2 = (u - r) ^ 2 + ‖y‖ ^ 2 :=
          norm_sq_splitEuclidSucc_symm_sub_basis_zero n r u y
        have hn2 : ‖e.symm (u, y)‖ ^ 2 = u ^ 2 + ‖y‖ ^ 2 :=
          norm_sq_splitEuclidSucc_symm n u y
        rcases lt_max_iff.mp hu with h1 | h2
        · have hbig : (1 / 2 : ℝ) < ‖e.symm (u, y)‖ := by
            have hsq : (1 / 2 : ℝ) ^ 2 < ‖e.symm (u, y)‖ ^ 2 := by
              nlinarith [sq_nonneg ‖y‖]
            nlinarith [norm_nonneg (e.symm (u, y))]
          have hnot2 : e.symm (u, y) ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hbig
          simp only [halfBallInd]
          rw [Set.indicator_of_notMem hnot2, mul_zero]
        · have hbig : (1 / 2 : ℝ) < ‖e.symm (u, y) - r • e₀‖ := by
            have hsq : (1 / 2 : ℝ) ^ 2 < ‖e.symm (u, y) - r • e₀‖ ^ 2 := by
              nlinarith [sq_nonneg ‖y‖]
            nlinarith [norm_nonneg (e.symm (u, y) - r • e₀)]
          have hnot1 : e.symm (u, y) - r • e₀ ∉ Metric.closedBall (0 : E) (1 / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hbig
          simp only [halfBallInd]
          rw [Set.indicator_of_notMem hnot1, zero_mul]
      rw [hzero, integral_zero]
  simp_rw [hslice] at hconv_prod
  let φ : ℝ → ℝ := fun t ↦
    if (|t| + r / 2) ^ 2 ≤ 1 / 4 then
      EuclideanSpace.unitBallVolume n * (1 / 4 - (|t| + r / 2) ^ 2) ^ ((n : ℝ) / 2)
    else 0
  have hmax_eq (t : ℝ) : max ((t + r / 2) ^ 2) ((t - r / 2) ^ 2) = (|t| + r / 2) ^ 2 := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht]
      have h1 : (t + r / 2) ^ 2 ≤ (-t + r / 2) ^ 2 := by nlinarith
      have hsub : (t - r / 2) ^ 2 = (-t + r / 2) ^ 2 := by ring
      rw [hsub, max_eq_right h1]
    · rw [abs_of_nonneg ht]
      have h1 : (t - r / 2) ^ 2 ≤ (t + r / 2) ^ 2 := by nlinarith
      rw [max_eq_left h1]
  have hshift :
      (∫ u : ℝ,
        if max (u ^ 2) ((u - r) ^ 2) ≤ 1 / 4 then
          EuclideanSpace.unitBallVolume n *
            (1 / 4 - max (u ^ 2) ((u - r) ^ 2)) ^ ((n : ℝ) / 2)
        else 0) =
      ∫ t : ℝ, φ t := by
    rw [← integral_add_right_eq_self _ (r / 2)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have h1 : t + r / 2 - r = t - r / 2 := by ring
    dsimp only [φ]
    rw [h1, hmax_eq t]
  rw [hconv_prod, hshift]
  by_cases hr1 : r ≤ 1
  · rw [ite_eq_left hr1]
    set c : ℝ := (1 - r) / 2
    have hc : 0 ≤ c := by dsimp [c]; linarith
    have hsupp : ∫ t : ℝ, φ t = ∫ t : ℝ in Set.Icc (-c) c, φ t := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      rw [Set.mem_Icc, not_and_or, not_le] at ht
      have hgt : 1 / 4 < (|t| + r / 2) ^ 2 := by
        have hhalf : 1 / 2 < |t| + r / 2 := by
          rcases ht with h1 | h2
          · have : -t > c := by linarith
            rw [abs_of_neg (by linarith)]; dsimp [c] at this; linarith
          · rw [abs_of_nonneg (by linarith)]; dsimp [c] at h2; linarith
        nlinarith
      dsimp only [φ]
      rw [ite_eq_right (not_le.mpr hgt)]
    have hsplit : ∫ t : ℝ in Set.Icc (-c) c, φ t =
        (∫ t : ℝ in (-c)..0, φ t) + ∫ t : ℝ in (0 : ℝ)..c, φ t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hcont_seg : ContinuousOn φ (Set.Icc (-c) c) := by
        have hc0 : ContinuousOn
            (fun t : ℝ ↦ EuclideanSpace.unitBallVolume n *
              (1 / 4 - (|t| + r / 2) ^ 2) ^ ((n : ℝ) / 2))
            (Set.Icc (-c) c) :=
          continuousOn_const.mul ((continuousOn_const.sub
            ((continuous_abs.add continuous_const).pow 2).continuousOn).rpow_const
              fun t _ ↦ Or.inr (by positivity))
        refine hc0.congr fun t ht ↦ ?_
        have hle : (|t| + r / 2) ^ 2 ≤ 1 / 4 := by
          have habs : |t| ≤ c := abs_le.mpr ht
          have hsum : |t| + r / 2 ≤ 1 / 2 := by dsimp [c] at habs; linarith
          nlinarith [abs_nonneg t]
        dsimp only [φ]
        rw [ite_eq_left hle]
      have h_int_left : IntervalIntegrable φ volume (-c) 0 :=
        (hcont_seg.mono (Set.Icc_subset_Icc_right hc)).intervalIntegrable_of_Icc (by linarith)
      have h_int_right : IntervalIntegrable φ volume 0 c :=
        (hcont_seg.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hc
      exact (intervalIntegral.integral_add_adjacent_intervals h_int_left h_int_right).symm
    have heven : ∫ t : ℝ in (-c)..0, φ t = ∫ t : ℝ in (0 : ℝ)..c, φ t := by
      have hneg := intervalIntegral.integral_comp_neg φ (a := 0) (b := c)
      rw [neg_zero] at hneg
      have hev_fn : (fun t : ℝ ↦ φ (-t)) = φ := by
        ext t; simp [φ, abs_neg]
      rw [hev_fn] at hneg
      exact hneg.symm
    have h0c : ∫ t : ℝ in (0 : ℝ)..c, φ t =
        EuclideanSpace.unitBallVolume n *
          ∫ t : ℝ in (0 : ℝ)..c, (1 / 4 - (t + r / 2) ^ 2) ^ ((n : ℝ) / 2) := by
      have hcongr : ∫ t : ℝ in (0 : ℝ)..c, φ t =
          ∫ t : ℝ in (0 : ℝ)..c,
            EuclideanSpace.unitBallVolume n * (1 / 4 - (t + r / 2) ^ 2) ^ ((n : ℝ) / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hc] at ht
        have hle : (|t| + r / 2) ^ 2 ≤ 1 / 4 := by
          rw [abs_of_nonneg ht.1]
          have hsum : t + r / 2 ≤ 1 / 2 := by dsimp [c] at ht; linarith [ht.2]
          nlinarith [ht.1]
        dsimp only [φ]
        rw [ite_eq_left hle, abs_of_nonneg ht.1]
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub_v :
        (∫ t : ℝ in (0 : ℝ)..c, (1 / 4 - (t + r / 2) ^ 2) ^ ((n : ℝ) / 2)) =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
            ∫ v : ℝ in r..1, euclidHatIntegrand (n + 1) v := by
      have hcongr_inner :
          (∫ t : ℝ in (0 : ℝ)..c, (1 / 4 - (t + r / 2) ^ 2) ^ ((n : ℝ) / 2)) =
            (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
              ∫ t : ℝ in (0 : ℝ)..c, euclidHatIntegrand (n + 1) (2 * t + r) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hc] at ht
        have hfac : 1 / 4 - (t + r / 2) ^ 2 = (1 / 4) * (1 - (2 * t + r) ^ 2) := by ring
        have hge0 : 0 ≤ 1 - (2 * t + r) ^ 2 := by
          have hle1 : 2 * t + r ≤ 1 := by dsimp [c] at ht; linarith [ht.2]
          have hge0' : 0 ≤ 2 * t + r := by linarith [ht.1]
          nlinarith
        rw [hfac, Real.mul_rpow (by norm_num) hge0]
        dsimp [euclidHatIntegrand]
        congr 2; push_cast; ring
      have hcomp := intervalIntegral.integral_comp_mul_add
        (euclidHatIntegrand (n + 1)) (a := (0 : ℝ)) (b := c) (c := (2 : ℝ)) (d := r) two_ne_zero
      rw [mul_zero, zero_add, show (2 : ℝ) * c + r = 1 by dsimp [c]; ring] at hcomp
      rw [hcongr_inner, hcomp, smul_eq_mul]
      ring
    rw [hsupp, hsplit, heven, ← two_mul, h0c, hsub_v]
    ring
  · rw [ite_eq_right hr1]
    push Not at hr1
    have hzero : φ = fun _ ↦ 0 := by
      ext t
      have hhalf : 1 / 2 < |t| + r / 2 := by linarith [abs_nonneg t]
      have hgt : 1 / 4 < (|t| + r / 2) ^ 2 := by nlinarith [abs_nonneg t]
      dsimp only [φ]
      rw [ite_eq_right (not_le.mpr hgt)]
    rw [hzero, integral_zero]

end Helpers

namespace ProbabilityTheory

/-! ### 1. Euclid's hat radial correlation family -/

/-- Euclid's hat (radial ball self-convolution) correlation function in dimension `d` with range
parameter `a > 0`:
$$\psi_d(r; a) =
  \begin{cases}
    \dfrac{\int_{r/a}^{1} (1 - u^2)^{(d - 1)/2}\,\mathrm{d}u}
          {\int_{0}^{1} (1 - u^2)^{(d - 1)/2}\,\mathrm{d}u}, & 0 \le r \le a, \\[6pt]
    0, & r > a.
  \end{cases}$$ -/
noncomputable def euclidHatCorrelation (d : ℕ) (a r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ a then
    (∫ u : ℝ in (r / a)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) /
      (∫ u : ℝ in (0 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.euclidHatCorrelation`. -/
theorem euclidHatCorrelation_def (d : ℕ) (a r : ℝ) :
    euclidHatCorrelation d a r =
      if 0 ≤ r ∧ r ≤ a then
        (∫ u : ℝ in (r / a)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) /
          (∫ u : ℝ in (0 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2))
      else 0 := by
  unfold euclidHatCorrelation; rfl

/-- Evaluation of `ProbabilityTheory.euclidHatCorrelation` on `[0, a]`. -/
@[simp, grind =]
theorem euclidHatCorrelation_of_mem_Icc (d : ℕ) {a r : ℝ} (hr : r ∈ Set.Icc 0 a) :
    euclidHatCorrelation d a r =
      (∫ u : ℝ in (r / a)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) /
        (∫ u : ℝ in (0 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
  simp [euclidHatCorrelation_def, hr.1, hr.2]

/-- Evaluation of `ProbabilityTheory.euclidHatCorrelation` for `r ≥ a > 0`. -/
theorem euclidHatCorrelation_of_ge (d : ℕ) {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    euclidHatCorrelation d a r = 0 := by
  rw [euclidHatCorrelation_def]
  split_ifs with h
  · have heq : r = a := le_antisymm h.2 hr
    rw [heq, div_self ha.ne', intervalIntegral.integral_same, zero_div]
  · rfl

/-- At `r = 0`, Euclid's hat correlation with `0 ≤ a` equals `1`. -/
theorem euclidHatCorrelation_zero (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    euclidHatCorrelation d a 0 = 1 := by
  rw [euclidHatCorrelation_of_mem_Icc d ⟨le_rfl, ha⟩, zero_div]
  exact div_self (euclidHatNormConst_pos d).ne'

/-- Euclid's hat correlation is nonnegative everywhere for `0 < a`. -/
theorem euclidHatCorrelation_nonneg (d : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 ≤ euclidHatCorrelation d a r := by
  rw [euclidHatCorrelation_def]
  split_ifs with hr
  · exact div_nonneg (integral_euclidHatIntegrand_nonneg d (div_nonneg hr.1 ha.le)
      ((div_le_one ha).mpr hr.2)) (euclidHatNormConst_pos d).le
  · exact le_rfl

/-- Euclid's hat correlation is bounded above by `1` for `0 < a`. -/
theorem euclidHatCorrelation_le_one (d : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    euclidHatCorrelation d a r ≤ 1 := by
  rw [euclidHatCorrelation_def]
  split_ifs with hr
  · exact (div_le_one (euclidHatNormConst_pos d)).mpr
      (integral_euclidHatIntegrand_le d (div_nonneg hr.1 ha.le) ((div_le_one ha).mpr hr.2))
  · exact zero_le_one

/-- Scale-normalization identity `euclidHatCorrelation d a r = euclidHatCorrelation d 1 (r / a)`
for `a > 0`. -/
theorem euclidHatCorrelation_eq_comp_div (d : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    euclidHatCorrelation d a r = euclidHatCorrelation d 1 (r / a) := by
  simp only [euclidHatCorrelation_def, div_one]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 ⟨div_nonneg h1.1 ha.le, (div_le_one ha).mpr h1.2⟩
  · exfalso
    exact h1 ⟨(div_nonneg_iff.mp h3.1).resolve_right (fun ⟨_, h⟩ ↦ not_lt.mpr h ha) |>.1,
      (div_le_one ha).mp h3.2⟩
  · rfl

/-- Continuity of `ProbabilityTheory.euclidHatCorrelation d a` on `[0, ∞)` for `a > 0`. -/
theorem continuousOn_euclidHatCorrelation (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (euclidHatCorrelation d a) (Set.Ici 0) := by
  let I : ℝ := ∫ u : ℝ in (0 : ℝ)..1, euclidHatIntegrand d u
  have hprim : ContinuousOn (fun x : ℝ ↦ (∫ u : ℝ in x..1, euclidHatIntegrand d u) / I)
      (Set.Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval_left
      (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (f := euclidHatIntegrand d)
      (by simpa [Set.uIcc_of_le zero_le_one] using integrableOn_Icc_euclidHatIntegrand d)
    rw [Set.uIcc_of_le zero_le_one] at h1
    exact h1.div_const I
  have hcomp : ContinuousOn
      (fun r : ℝ ↦ (∫ u : ℝ in (r / a)..1, euclidHatIntegrand d u) / I) (Set.Icc 0 a) := by
    refine hprim.comp (continuous_id.div_const a).continuousOn fun r hr ↦ ?_
    exact ⟨div_nonneg hr.1 ha.le, (div_le_one ha).mpr hr.2⟩
  have hglue : ContinuousOn
      (fun r : ℝ ↦ if r ≤ a then
        (∫ u : ℝ in (r / a)..1, euclidHatIntegrand d u) / I else 0) (Set.Ici 0) := by
    refine ContinuousOn.if (fun r hr ↦ ?_) ?_ continuousOn_const
    · have hfr : r ∈ frontier (Set.Iic a) := hr.2
      rw [frontier_Iic, Set.mem_singleton_iff] at hfr
      rw [hfr, div_self ha.ne', intervalIntegral.integral_same, zero_div]
    · have hclo : closure {r : ℝ | r ≤ a} = Set.Iic a := isClosed_Iic.closure_eq
      rw [hclo]
      exact hcomp.mono fun r hr ↦ hr
  refine hglue.congr fun r (hr : 0 ≤ r) ↦ ?_
  rw [euclidHatCorrelation_def]
  by_cases hra : r ≤ a
  · simp [hr, hra, euclidHatIntegrand, I]
  · simp [hra]

/-! ### 2. Positive semidefiniteness of Euclid's hat correlation in dimension `d` -/

/-- **Euclid's hat correlation in $\Phi_d$**: for every dimension $d \in \mathbb{N}$ and scale
$a > 0$, `euclidHatCorrelation d a` belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_euclidHatCorrelation (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation d (euclidHatCorrelation d a) := by
  have hunit : IsIsotropicCorrelation d (euclidHatCorrelation d 1) := by
    refine ⟨continuousOn_euclidHatCorrelation d zero_lt_one,
      euclidHatCorrelation_zero d zero_le_one, ?_⟩
    cases d with
    | zero =>
      refine posSemidef_congr_entry (posSemidef_mul_self fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ))
        fun x y ↦ ?_
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      rw [sub_self, norm_zero, euclidHatCorrelation_zero 0 zero_le_one, mul_one]
    | succ n =>
      let E := EuclideanSpace ℝ (Fin (n + 1))
      let C₀ : ℝ := halfBallSelfConv n 0
      have hC₀ : 0 < C₀ := halfBallSelfConv_zero_pos n
      have hK_psd : ∀ z : E,
          Matrix.PosSemidef (fun x y : E ↦ halfBallInd n (z - x) * halfBallInd n (z - y)) :=
        fun z ↦ posSemidef_mul_self fun x : E ↦ halfBallInd n (z - x)
      have hK_int : ∀ x y : E,
          Integrable (fun z : E ↦ halfBallInd n (z - x) * halfBallInd n (z - y)) volume :=
        integrable_halfBall_prod n
      have hint_psd := (posSemidef_integral (Eventually.of_forall hK_psd) hK_int).smul
        (one_div_nonneg.mpr hC₀.le)
      refine posSemidef_congr_entry hint_psd fun x y ↦ ?_
      change (1 / C₀) * (∫ z : E, halfBallInd n (z - x) * halfBallInd n (z - y)) =
        euclidHatCorrelation (n + 1) 1 ‖x - y‖
      have hshift :
          (∫ z : E, halfBallInd n (z - x) * halfBallInd n (z - y)) =
            halfBallSelfConv n (x - y) := by
        have heq : (fun z : E ↦ halfBallInd n (z - x) * halfBallInd n (z - y)) =
            fun z : E ↦ halfBallInd n ((z - y) - (x - y)) * halfBallInd n (z - y) := by
          ext z; congr 2; abel
        rw [heq, halfBallSelfConv]
        exact MeasureTheory.integral_sub_right_eq_self
          (fun w : E ↦ halfBallInd n (w - (x - y)) * halfBallInd n w) y
      rw [hshift, halfBallSelfConv_eq_norm_smul_basis_zero n (x - y),
        halfBallSelfConv_smul_basis_zero_eq n (norm_nonneg (x - y))]
      have hC₀_eq : C₀ =
          EuclideanSpace.unitBallVolume n * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
            ∫ v : ℝ in (0 : ℝ)..1, euclidHatIntegrand (n + 1) v := by
        have h0 := halfBallSelfConv_smul_basis_zero_eq n (r := 0) le_rfl
        simpa [C₀] using h0
      have hconst_pos : 0 < EuclideanSpace.unitBallVolume n * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) :=
        mul_pos (EuclideanSpace.unitBallVolume_pos n) (Real.rpow_pos_of_pos (by norm_num) _)
      by_cases hnorm : ‖x - y‖ ≤ 1
      · rw [ite_eq_left hnorm, euclidHatCorrelation_of_mem_Icc (n + 1) ⟨norm_nonneg _, hnorm⟩,
          div_one, hC₀_eq]
        rw [one_div_mul_eq_div]
        change (EuclideanSpace.unitBallVolume n * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
            ∫ v : ℝ in ‖x - y‖..1, euclidHatIntegrand (n + 1) v) /
            (EuclideanSpace.unitBallVolume n * (1 / 4 : ℝ) ^ ((n : ℝ) / 2) *
              ∫ v : ℝ in (0 : ℝ)..1, euclidHatIntegrand (n + 1) v) =
          (∫ u : ℝ in ‖x - y‖..1, euclidHatIntegrand (n + 1) u) /
            ∫ u : ℝ in (0 : ℝ)..1, euclidHatIntegrand (n + 1) u
        rw [mul_div_mul_left _ _ hconst_pos.ne']
      · rw [ite_eq_right hnorm, mul_zero,
          euclidHatCorrelation_of_ge (n + 1) zero_lt_one (not_le.mp hnorm).le]
  have heq : euclidHatCorrelation d a = fun r ↦ euclidHatCorrelation d 1 (r / a) :=
    funext (euclidHatCorrelation_eq_comp_div d ha)
  rw [heq]
  exact hunit.comp_div_const ha

/-! ### 3. Scale-mixture sufficiency for Euclid's hat -/

/-- **Euclid's hat scale-mixture sufficiency**: if $\varphi : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, \infty)$ with $\varphi(0) = 1$, and admits a nonnegative $L^1(0, 1)$
representation
$$\varphi(r) = c_0\,\psi_d(r; 1) + \int_{(0, 1)} \psi_d(r / s; 1)\,w(s)\,\mathrm{d}s
  \qquad (r \ge 0)$$
with $c_0 \ge 0$ and $w \ge 0$ integrable on $(0, 1)$, then $\varphi \in \Phi_d$. -/
theorem isIsotropicCorrelation_euclidHat_scaleMixture {d : ℕ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici 0)) (h0 : φ 0 = 1)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {w : ℝ → ℝ}
    (hw_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume)
    (hrep : ∀ r : ℝ, 0 ≤ r →
      φ r = c₀ * euclidHatCorrelation d 1 r +
        ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, euclidHatCorrelation d 1 (r / s) * w s) :
    IsIsotropicCorrelation d φ := by
  refine ⟨hcont, h0, ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hunit := isIsotropicCorrelation_euclidHatCorrelation d zero_lt_one
  have hK_psd : ∀ᵐ s ∂μ, Matrix.PosSemidef
      (fun x y : E ↦ euclidHatCorrelation d 1 (‖x - y‖ / s) * w s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact posSemidef_congr_entry
      ((hunit.comp_div_const hs.1).posSemidef.smul (hw_nonneg s hs))
      fun x y ↦ show w s * euclidHatCorrelation d 1 (‖x - y‖ / s) = _ from mul_comm _ _
  have hK_int : ∀ x y : E,
      Integrable (fun s : ℝ ↦ euclidHatCorrelation d 1 (‖x - y‖ / s) * w s) μ := by
    intro x y
    have hcont_hat : ContinuousOn (euclidHatCorrelation d 1) (Set.Ici 0) :=
      continuousOn_euclidHatCorrelation d zero_lt_one
    have hae :
        AEStronglyMeasurable (fun s : ℝ ↦ euclidHatCorrelation d 1 (‖x - y‖ / s) * w s) μ := by
      have hhat_meas :
          AEStronglyMeasurable (fun s : ℝ ↦ euclidHatCorrelation d 1 (‖x - y‖ / s)) μ := by
        have hcont_sub : ContinuousOn (fun s : ℝ ↦ euclidHatCorrelation d 1 (‖x - y‖ / s))
            (Set.Ioo (0 : ℝ) 1) :=
          hcont_hat.comp (continuousOn_const.div continuousOn_id fun s hs ↦ hs.1.ne')
            fun s hs ↦ div_nonneg (norm_nonneg _) hs.1.le
        exact hcont_sub.aestronglyMeasurable measurableSet_Ioo
      exact hhat_meas.mul hw_int.aestronglyMeasurable
    refine hw_int.mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (euclidHatCorrelation_nonneg d zero_lt_one _),
      abs_of_nonneg (hw_nonneg s hs)]
    exact mul_le_of_le_one_left (hw_nonneg s hs) (euclidHatCorrelation_le_one d zero_lt_one _)
  have hmix_psd := (hunit.posSemidef.smul hc₀).add (posSemidef_integral hK_psd hK_int)
  refine posSemidef_congr_entry hmix_psd fun x y ↦ ?_
  exact (hrep ‖x - y‖ (norm_nonneg (x - y))).symm

end ProbabilityTheory

end
