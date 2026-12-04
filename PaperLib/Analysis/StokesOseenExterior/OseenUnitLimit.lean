/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenLocalBounds

/-!
# Unit-Period Kyed Maximal $L^q$ Regularity via Density and Fast-Cauchy Limits

This module establishes the complete unit-period ($\mathcal{T} = 1$) Kyed time-periodic Oseen
maximal $L^q$ regularity theorem on $\mathbb{T}_1 \times \mathbb{R}^3$ for every $1 < q < \infty$:

1. **Weak-derivative limit stability** (`WeakLimitStability`): passage to the limit under local
   $L^q(\mathbb{T}_1 \times B_R)$ and slicewise $L^q(B_R)$ convergence for space-time weak spatial
   derivatives, weak time derivatives, and slicewise weak derivatives on $\mathbb{R}^3$.
2. **Unit-period Kyed theorem** (`kyed_oseen_unit_period`): given $f \in L^q(\mathbb{T}_1 \times
   \mathbb{R}^3; \mathbb{C}^3)$, approximates $f$ geometrically by `AnnulusTrigPoly` data $F_n$,
   passes the renormalized smooth solutions to the limit via `fastCauchy_lp_tendsto`,
   `ae_slice_fastCauchy_ball_tendsto`, and `fastCauchy_mixed_tendsto`, and recovers all
   distributional, weak-derivative, local $L^q$, global maximal regularity, and four conditional
   mixed $L^q_t L^r_x$ estimates (along with a.e. divergence-free and momentum identities for
   rescaling to general period $\mathcal{T} > 0$).
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Weak-Derivative Stability under Local $L^q$ Limits -/

section WeakLimitStability

private lemma integrable_and_integral_norm_le_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) (hμ : μ Set.univ < ⊤)
    {g : α → E} (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable g μ ∧
      ∫ x, ‖g x‖ ∂μ ≤ (μ Set.univ).toReal ^ (1 - 1 / q) * lpNorm g (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := by linarith
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1q hg.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0.le] at hle
  have hpow_lt : μ Set.univ ^ (1 - 1 / q) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hq hq0.le)) hμ.ne
  have hfin : eLpNorm g (ENNReal.ofReal q) μ * μ Set.univ ^ (1 - 1 / q) < ⊤ :=
    ENNReal.mul_lt_top hg.eLpNorm_lt_top hpow_lt
  have hg1 : MemLp g 1 μ := memLp_iff.2 (hle.trans_lt hfin)
  have hint : Integrable g μ := memLp_one_iff_integrable.1 hg1
  refine ⟨hint, ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable] at htr
  simpa only [lpNorm, mul_comm] using htr

private lemma locallyIntegrable_of_memLp_ball_torus {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 ≤ q) {u : AddCircle (1 : ℝ) × Euclid3 → E}
    (hu : ∀ R : ℝ, 0 < R →
      MemLp u (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) :
    LocallyIntegrable u (torusSpaceMeasure 1) := by
  intro z
  set R : ℝ := ‖z.2‖ + 1
  have hR : 0 < R := by positivity
  let s : Set (AddCircle (1 : ℝ) × Euclid3) := Set.univ ×ˢ Metric.ball (0 : Euclid3) R
  have hs_mem : s ∈ 𝓝 z :=
    (isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      ⟨Set.mem_univ _, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hfin : ((torusSpaceMeasure 1).restrict s) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, torusSpaceMeasure_prod, measure_univ, one_mul]
    exact measure_ball_lt_top
  exact ⟨s, hs_mem, (integrable_and_integral_norm_le_of_memLp hq hfin (hu R hR)).1⟩

private lemma locallyIntegrableOn_univ_of_memLp_ball {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 ≤ q) {u : Euclid3 → E}
    (hu : ∀ m : ℕ, MemLp u (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) :
    LocallyIntegrableOn u Set.univ volume := by
  rw [locallyIntegrableOn_univ]
  intro x
  let m : ℕ := Nat.floor ‖x‖
  let s : Set Euclid3 := Metric.ball (0 : Euclid3) (m + 1 : ℝ)
  have hs_mem : s ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖)
  have hfin : (volume.restrict s) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
  exact ⟨s, hs_mem, (integrable_and_integral_norm_le_of_memLp hq hfin (hu m)).1⟩

private lemma memLp_and_tendsto_of_clm {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {q : ℝ} (L : E →L[ℝ] F) (hL : ∀ x : E, ‖L x‖ ≤ ‖x‖)
    {u : ℕ → α → E} {u₀ : α → E}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) μ) (hu₀ : MemLp u₀ (ENNReal.ofReal q) μ)
    (htend : Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    (∀ n, MemLp (fun z ↦ L (u n z)) (ENNReal.ofReal q) μ) ∧
    MemLp (fun z ↦ L (u₀ z)) (ENNReal.ofReal q) μ ∧
    Tendsto (fun n ↦ lpNorm ((fun z ↦ L (u n z)) - (fun z ↦ L (u₀ z)))
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  have hmem : ∀ {v : α → E}, MemLp v (ENNReal.ofReal q) μ →
      MemLp (fun z ↦ L (v z)) (ENNReal.ofReal q) μ := fun {v} hv ↦
    hv.mono (L.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ hL (v z))
  refine ⟨fun n ↦ hmem (hu n), hmem hu₀, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend⟩
  have hdiff : MemLp (u n - u₀) (ENNReal.ofReal q) μ := (hu n).sub hu₀
  have hmono : eLpNorm ((fun z ↦ L (u n z)) - (fun z ↦ L (u₀ z))) (ENNReal.ofReal q) μ ≤
      eLpNorm (u n - u₀) (ENNReal.ofReal q) μ :=
    eLpNorm_mono (L.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable |>.congr
      (Eventually.of_forall fun z ↦ map_sub L (u n z) (u₀ z))) fun z ↦ by
        change ‖L (u n z) - L (u₀ z)‖ ≤ ‖u n z - u₀ z‖
        rw [← map_sub]
        exact hL _
  exact ENNReal.toReal_mono hdiff.eLpNorm_lt_top.ne hmono

private lemma tendsto_integral_mul_of_memLp_ball_torus {q R : ℝ} (hq : 1 ≤ q)
    {u : ℕ → AddCircle (1 : ℝ) × Euclid3 → ℂ} {u₀ : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
    (htend : Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    {ψ : AddCircle (1 : ℝ) × Euclid3 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ z : AddCircle (1 : ℝ) × Euclid3, R ≤ ‖z.2‖ → ψ z = 0) :
    Tendsto (fun n ↦ ∫ z, u n z * (ψ z : ℂ) ∂(torusSpaceMeasure 1)) atTop
      (𝓝 (∫ z, u₀ z * (ψ z : ℂ) ∂(torusSpaceMeasure 1))) := by
  let S : Set (AddCircle (1 : ℝ) × Euclid3) := Set.univ ×ˢ Metric.ball (0 : Euclid3) R
  let μR := (torusSpaceMeasure 1).restrict S
  have hfin : μR Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, torusSpaceMeasure_prod, measure_univ, one_mul]
    exact measure_ball_lt_top
  obtain ⟨M0, hM0⟩ :=
    (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)).exists_bound_of_continuousOn
      hψ_cont.continuousOn
  set M : ℝ := max 0 M0
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hψ_le : ∀ z : AddCircle (1 : ℝ) × Euclid3, ‖(ψ z : ℂ)‖ ≤ M := fun z ↦ by
    rw [Complex.norm_real]
    by_cases hz : R ≤ ‖z.2‖
    · rw [hψ_supp z hz, norm_zero]; exact hM_nn
    · push Not at hz
      exact (hM0 z ⟨Set.mem_univ _, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le⟩).trans (le_max_right _ _)
  have hset_eq : ∀ v : AddCircle (1 : ℝ) × Euclid3 → ℂ,
      ∫ z, v z * (ψ z : ℂ) ∂(torusSpaceMeasure 1) = ∫ z, v z * (ψ z : ℂ) ∂μR := fun v ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hge : R ≤ ‖z.2‖ := by
        by_contra hlt; push Not at hlt
        exact hz ⟨Set.mem_univ _, by rwa [Metric.mem_ball, dist_zero_right]⟩
      rw [hψ_supp z hge, Complex.ofReal_zero, mul_zero]).symm
  have hint_mul : ∀ v : AddCircle (1 : ℝ) × Euclid3 → ℂ,
      MemLp v (ENNReal.ofReal q) μR → Integrable (fun z ↦ v z * (ψ z : ℂ)) μR := fun v hv ↦ by
    have hv1 := (integrable_and_integral_norm_le_of_memLp hq hfin hv).1
    refine Integrable.mono' (hv1.norm.const_mul M)
      (hv.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_le z) (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set K : ℝ := M * (μR Set.univ).toReal ^ (1 - 1 / q)
  have hK_tend : Tendsto (fun n ↦ K * lpNorm (u n - u₀) (ENNReal.ofReal q) μR) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul K
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hK_tend
  rw [hset_eq (u n), hset_eq u₀,
    ← integral_sub (hint_mul (u n) (hu n)) (hint_mul u₀ hu₀)]
  have hdiff := integrable_and_integral_norm_le_of_memLp hq hfin ((hu n).sub hu₀)
  calc ‖∫ z, (u n z * (ψ z : ℂ) - u₀ z * (ψ z : ℂ)) ∂μR‖
      ≤ ∫ z, ‖u n z * (ψ z : ℂ) - u₀ z * (ψ z : ℂ)‖ ∂μR := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * ‖(u n - u₀) z‖ ∂μR := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hdiff.1.norm.const_mul M) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_le z) (norm_nonneg _)
    _ = M * ∫ z, ‖(u n - u₀) z‖ ∂μR := integral_const_mul M _
    _ ≤ M * ((μR Set.univ).toReal ^ (1 - 1 / q) * lpNorm (u n - u₀) (ENNReal.ofReal q) μR) :=
        mul_le_mul_of_nonneg_left hdiff.2 hM_nn
    _ = K * lpNorm (u n - u₀) (ENNReal.ofReal q) μR := by ring

private lemma tendsto_setIntegral_mul_of_memLp_ball_euclid {q : ℝ} (hq : 1 ≤ q)
    {u : ℕ → Euclid3 → ℝ} {u₀ : Euclid3 → ℝ}
    (hu : ∀ n (m : ℕ), MemLp (u n) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
    (hu₀ : ∀ m : ℕ, MemLp u₀ (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
    (htend : ∀ m : ℕ, Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Tendsto (fun n ↦ ∫ x in Set.univ, u n x * φ x) atTop (𝓝 (∫ x in Set.univ, u₀ x * φ x)) := by
  obtain ⟨R0, hR0⟩ := hφ.1.isBounded.subset_closedBall (0 : Euclid3)
  let m : ℕ := Nat.floor (max 0 R0) + 1
  have hsub : tsupport φ ⊆ Metric.ball (0 : Euclid3) (m + 1 : ℝ) := fun x hx ↦ by
    have h1 := Metric.mem_closedBall.1 (hR0 hx)
    rw [Metric.mem_ball]
    have h2 : max 0 R0 < (Nat.floor (max 0 R0) + 1 : ℝ) := Nat.lt_floor_add_one _
    have h3 : (Nat.floor (max 0 R0) + 1 : ℝ) < (m + 1 : ℝ) := by
      dsimp only [m]; push_cast; linarith
    linarith [le_max_right (0 : ℝ) R0]
  let S : Set Euclid3 := Metric.ball (0 : Euclid3) (m + 1 : ℝ)
  let μm := volume.restrict S
  have hfin : μm Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
  obtain ⟨M0, hM0⟩ := hφ.1.exists_bound_of_continuous hφ.2.1.continuous
  set M : ℝ := max 0 M0
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hφ_le : ∀ x : Euclid3, ‖φ x‖ ≤ M := fun x ↦ (hM0 x).trans (le_max_right _ _)
  have hset_eq : ∀ v : Euclid3 → ℝ, ∫ x in Set.univ, v x * φ x = ∫ x, v x * φ x ∂μm := fun v ↦ by
    rw [Measure.restrict_univ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm)
      rw [h0, mul_zero]).symm
  have hint_mul : ∀ v : Euclid3 → ℝ, MemLp v (ENNReal.ofReal q) μm →
      Integrable (fun x ↦ v x * φ x) μm := fun v hv ↦ by
    have hv1 := (integrable_and_integral_norm_le_of_memLp hq hfin hv).1
    refine Integrable.mono' (hv1.norm.const_mul M)
      (hv.aestronglyMeasurable.mul hφ.2.1.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set K : ℝ := M * (μm Set.univ).toReal ^ (1 - 1 / q)
  have hK_tend : Tendsto (fun n ↦ K * lpNorm (u n - u₀) (ENNReal.ofReal q) μm) atTop (𝓝 0) := by
    simpa only [mul_zero] using (htend m).const_mul K
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hK_tend
  rw [hset_eq (u n), hset_eq u₀,
    ← integral_sub (hint_mul (u n) (hu n m)) (hint_mul u₀ (hu₀ m))]
  have hdiff := integrable_and_integral_norm_le_of_memLp hq hfin ((hu n m).sub (hu₀ m))
  calc ‖∫ x, (u n x * φ x - u₀ x * φ x) ∂μm‖
      ≤ ∫ x, ‖u n x * φ x - u₀ x * φ x‖ ∂μm := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖(u n - u₀) x‖ ∂μm := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hdiff.1.norm.const_mul M) (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _)
    _ = M * ∫ x, ‖(u n - u₀) x‖ ∂μm := integral_const_mul M _
    _ ≤ M * ((μm Set.univ).toReal ^ (1 - 1 / q) * lpNorm (u n - u₀) (ENNReal.ofReal q) μm) :=
        mul_le_mul_of_nonneg_left hdiff.2 hM_nn
    _ = K * lpNorm (u n - u₀) (ENNReal.ofReal q) μm := by ring

private lemma hasSpaceTimeSpatialWeakDeriv_of_ball_tendsto {q : ℝ} (hq : 1 ≤ q)
    (α : Fin 3 → ℕ)
    {u w : ℕ → AddCircle (1 : ℝ) × Euclid3 → ℂ} {u₀ w₀ : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (hu : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (u n) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp u₀ (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    (hw : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (w n) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp w₀ (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (w n - w₀) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    (hwd : ∀ n, HasSpaceTimeSpatialWeakDeriv 1 α (u n) (w n)) :
    HasSpaceTimeSpatialWeakDeriv 1 α u₀ w₀ := by
  refine ⟨locallyIntegrable_of_memLp_ball_torus hq (fun R hR ↦ (hu R hR).2.1),
    locallyIntegrable_of_memLp_ball_torus hq (fun R hR ↦ (hw R hR).2.1), fun φ hφ ↦ ?_⟩
  have hφα := hφ.spaceMultiPartial α
  obtain ⟨R1, hR1_pos, hR1⟩ := hφα.2.2
  obtain ⟨R2, hR2_pos, hR2⟩ := hφ.2.2
  have hlhs := tendsto_integral_mul_of_memLp_ball_torus hq (hu R1 hR1_pos).1 (hu R1 hR1_pos).2.1
    (hu R1 hR1_pos).2.2
    (continuous_liftPeriodicSpaceTime 1 hφα.1.continuous hφα.2.1)
    (fun ⟨t, x⟩ hz ↦ by
      obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [liftPeriodicSpaceTime_coe]; exact hR1 τ x hz)
  have hrhs := (tendsto_integral_mul_of_memLp_ball_torus hq (hw R2 hR2_pos).1 (hw R2 hR2_pos).2.1
    (hw R2 hR2_pos).2.2
    (continuous_liftPeriodicSpaceTime 1 hφ.1.continuous hφ.2.1)
    (fun ⟨t, x⟩ hz ↦ by
      obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [liftPeriodicSpaceTime_coe]; exact hR2 τ x hz)).const_mul ((-1 : ℂ) ^ multiIndexAbs α)
  have heq : (fun n ↦ ∫ z, u n z * (liftPeriodicSpaceTime 1 (spaceMultiPartialSpaceTime α φ)
        (spaceMultiPartialSpaceTime_periodic α hφ.2.1) z : ℂ) ∂(torusSpaceMeasure 1)) =
      fun n ↦ (-1 : ℂ) ^ multiIndexAbs α *
        ∫ z, w n z * (liftPeriodicSpaceTime 1 φ hφ.2.1 z : ℂ) ∂(torusSpaceMeasure 1) :=
    funext fun n ↦ (hwd n).2.2 φ hφ
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma hasWeakShiftedTimeDerivVec_of_ball_tendsto {q : ℝ} (hq : 1 ≤ q)
    {u W : ℕ → AddCircle (1 : ℝ) × Euclid3 → Vec3C} {u₀ W₀ : AddCircle (1 : ℝ) × Euclid3 → Vec3C}
    (hu : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (u n) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp u₀ (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    (hW : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (W n) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp W₀ (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (W n - W₀) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    (hwt : ∀ n, HasWeakShiftedTimeDerivVec 1 0 (u n) (W n)) :
    HasWeakShiftedTimeDerivVec 1 0 u₀ W₀ := by
  refine ⟨locallyIntegrable_of_memLp_ball_torus hq (fun R hR ↦ (hu R hR).2.1),
    locallyIntegrable_of_memLp_ball_torus hq (fun R hR ↦ (hW R hR).2.1), fun j φ hφ ↦ ?_⟩
  have hφt := hφ.timePartial
  obtain ⟨R1, hR1_pos, hR1⟩ := hφt.2.2
  obtain ⟨R2, hR2_pos, hR2⟩ := hφ.2.2
  let Pj : Vec3C →L[ℝ] ℂ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j
  have hPj : ∀ v : Vec3C, ‖Pj v‖ ≤ ‖v‖ := fun v ↦ PiLp.norm_apply_le v j
  have huj := memLp_and_tendsto_of_clm Pj hPj (hu R1 hR1_pos).1 (hu R1 hR1_pos).2.1
    (hu R1 hR1_pos).2.2
  have hWj := memLp_and_tendsto_of_clm Pj hPj (hW R2 hR2_pos).1 (hW R2 hR2_pos).2.1
    (hW R2 hR2_pos).2.2
  have hlhs_neg := (tendsto_integral_mul_of_memLp_ball_torus hq huj.1 huj.2.1 huj.2.2
    (continuous_liftPeriodicSpaceTime 1 hφt.1.continuous hφt.2.1)
    (fun ⟨t, x⟩ hz ↦ by
      obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [liftPeriodicSpaceTime_coe]; exact hR1 τ x hz)).neg
  have hrhs := tendsto_integral_mul_of_memLp_ball_torus hq hWj.1 hWj.2.1 hWj.2.2
    (continuous_liftPeriodicSpaceTime 1 hφ.1.continuous hφ.2.1)
    (fun ⟨t, x⟩ hz ↦ by
      obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [liftPeriodicSpaceTime_coe]; exact hR2 τ x hz)
  have hsimp : ∀ v : AddCircle (1 : ℝ) × Euclid3 → Vec3C,
      ∫ z, v z j * ((Complex.I * ((0 : ℝ) : ℂ)) * (liftPeriodicSpaceTime 1 φ hφ.2.1 z : ℂ) -
        (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
          (timePartialSpaceTime_periodic hφ.2.1) z : ℂ)) ∂(torusSpaceMeasure 1) =
      -∫ z, Pj (v z) * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) z : ℂ) ∂(torusSpaceMeasure 1) := fun v ↦ by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [Pj]
  rw [hsimp u₀]
  have heq : (fun n ↦ -∫ z, Pj (u n z) * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) z : ℂ) ∂(torusSpaceMeasure 1)) =
      fun n ↦ ∫ z, Pj (W n z) * (liftPeriodicSpaceTime 1 φ hφ.2.1 z : ℂ)
        ∂(torusSpaceMeasure 1) := funext fun n ↦ by
    rw [← hsimp (u n)]
    exact (hwt n).2.2 j φ hφ
  rw [heq] at hlhs_neg
  exact tendsto_nhds_unique hlhs_neg hrhs

private lemma hasMultiIndexWeakDeriv_univ_of_ball_nat_tendsto {q : ℝ} (hq : 1 ≤ q)
    (α : Fin 3 → ℕ) {u w : ℕ → Euclid3 → ℝ} {u₀ w₀ : Euclid3 → ℝ}
    (hu : ∀ m : ℕ,
      (∀ n, MemLp (u n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hw : ∀ m : ℕ,
      (∀ n, MemLp (w n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp w₀ (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n ↦ lpNorm (w n - w₀) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hwd : ∀ n, HasMultiIndexWeakDeriv Set.univ α (u n) (w n)) :
    HasMultiIndexWeakDeriv Set.univ α u₀ w₀ := by
  refine ⟨locallyIntegrableOn_univ_of_memLp_ball hq (fun m ↦ (hu m).2.1),
    locallyIntegrableOn_univ_of_memLp_ball hq (fun m ↦ (hw m).2.1), fun φ hφ ↦ ?_⟩
  have hlhs := tendsto_setIntegral_mul_of_memLp_ball_euclid hq
    (fun n m ↦ (hu m).1 n) (fun m ↦ (hu m).2.1) (fun m ↦ (hu m).2.2)
    (hφ.multiIndexPartialDeriv α)
  have hrhs := (tendsto_setIntegral_mul_of_memLp_ball_euclid hq
    (fun n m ↦ (hw m).1 n) (fun m ↦ (hw m).2.1) (fun m ↦ (hw m).2.2) hφ).const_mul
      ((-1 : ℝ) ^ multiIndexAbs α)
  have heq : (fun n ↦ ∫ x in Set.univ, u n x * multiIndexPartialDeriv α φ x) =
      fun n ↦ (-1 : ℝ) ^ multiIndexAbs α * ∫ x in Set.univ, w n x * φ x :=
    funext fun n ↦ (hwd n).2.2 φ hφ
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma hasComplexMultiIndexWeakDeriv_univ_of_ball_nat_tendsto {q : ℝ} (hq : 1 ≤ q)
    (α : Fin 3 → ℕ) {u w : ℕ → Euclid3 → ℂ} {u₀ w₀ : Euclid3 → ℂ}
    (hu : ∀ m : ℕ,
      (∀ n, MemLp (u n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hw : ∀ m : ℕ,
      (∀ n, MemLp (w n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp w₀ (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n ↦ lpNorm (w n - w₀) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hwd : ∀ n, HasComplexMultiIndexWeakDeriv Set.univ α (u n) (w n)) :
    HasComplexMultiIndexWeakDeriv Set.univ α u₀ w₀ := by
  have hre : ∀ z : ℂ, ‖Complex.reCLM z‖ ≤ ‖z‖ := fun z ↦ by
    rw [Complex.reCLM_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm z
  have him : ∀ z : ℂ, ‖Complex.imCLM z‖ ≤ ‖z‖ := fun z ↦ by
    rw [Complex.imCLM_apply, Real.norm_eq_abs]; exact Complex.abs_im_le_norm z
  refine ⟨hasMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq α
      (fun m ↦ memLp_and_tendsto_of_clm Complex.reCLM hre (hu m).1 (hu m).2.1 (hu m).2.2)
      (fun m ↦ memLp_and_tendsto_of_clm Complex.reCLM hre (hw m).1 (hw m).2.1 (hw m).2.2)
      (fun n ↦ (hwd n).1),
    hasMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq α
      (fun m ↦ memLp_and_tendsto_of_clm Complex.imCLM him (hu m).1 (hu m).2.1 (hu m).2.2)
      (fun m ↦ memLp_and_tendsto_of_clm Complex.imCLM him (hw m).1 (hw m).2.1 (hw m).2.2)
      (fun n ↦ (hwd n).2)⟩

private lemma ae_torus_of_ae_restrict_ball_nat {P : AddCircle (1 : ℝ) × Euclid3 → Prop}
    (h : ∀ m : ℕ, ∀ᵐ z ∂((torusSpaceMeasure 1).restrict
      (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ))), P z) :
    ∀ᵐ z ∂(torusSpaceMeasure 1), P z := by
  have hunion : (⋃ m : ℕ, ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ
      Metric.ball (0 : Euclid3) (m + 1 : ℝ))) = Set.univ := by
    ext ⟨t, x⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, Metric.mem_ball,
      dist_zero_right, iff_true]
    exact ⟨Nat.floor ‖x‖, Nat.lt_floor_add_one ‖x‖⟩
  have h1 : ∀ᵐ z ∂((torusSpaceMeasure 1).restrict
      (⋃ m : ℕ, ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ
        Metric.ball (0 : Euclid3) (m + 1 : ℝ)))), P z :=
    (ae_restrict_iUnion_iff _ _).2 h
  rwa [hunion, Measure.restrict_univ] at h1

private lemma lpNorm_restrict_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} {s : Set α} {v : α → E}
    (hv : MemLp v (ENNReal.ofReal q) μ) :
    lpNorm v (ENNReal.ofReal q) (μ.restrict s) ≤ lpNorm v (ENNReal.ofReal q) μ :=
  ENNReal.toReal_mono hv.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

private lemma memLp_restrict_ball_euclid_of_cont {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} (hq : 0 < q) {v : Euclid3 → E} (hv : Continuous v) :
    MemLp v (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) R)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hv.continuousOn
  refine memLp_iff.2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      hv.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  have hle : ∫⁻ x in Metric.ball (0 : Euclid3) R, ‖v x‖ₑ ^ q ≤
      ENNReal.ofReal (max 0 B) ^ q * volume (Metric.ball (0 : Euclid3) R) := by
    calc ∫⁻ x in Metric.ball (0 : Euclid3) R, ‖v x‖ₑ ^ q
        ≤ ∫⁻ _ in Metric.ball (0 : Euclid3) R, ENNReal.ofReal (max 0 B) ^ q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          refine ENNReal.rpow_le_rpow ?_ hq.le
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hB x (Metric.ball_subset_closedBall hx)).trans
            (le_max_right _ _))
      _ = ENNReal.ofReal (max 0 B) ^ q * volume (Metric.ball (0 : Euclid3) R) := by
          rw [setLIntegral_const]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) measure_ball_lt_top)).ne)

private lemma memLp_restrict_ball_of_global {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} {v : AddCircle (1 : ℝ) × Euclid3 → E}
    (hv : MemLp v (ENNReal.ofReal q) (torusSpaceMeasure 1)) :
    MemLp v (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) :=
  hv.restrict _

private lemma tendsto_lpNorm_restrict_ball_of_global {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} {u : ℕ → AddCircle (1 : ℝ) × Euclid3 → E} {u₀ : AddCircle (1 : ℝ) × Euclid3 → E}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (torusSpaceMeasure 1))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (torusSpaceMeasure 1))
    (htend : Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q) (torusSpaceMeasure 1))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (u n - u₀) (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (fun n ↦ lpNorm_restrict_le ((hu n).sub hu₀)) htend

private lemma summable_of_le_mul_two_pow {a : ℕ → ℝ} (K : ℝ)
    (hnn : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ K * ((1 : ℝ) / 2) ^ n) :
    Summable a :=
  Summable.of_nonneg_of_le hnn hle (summable_geometric_two.mul_left K)

end WeakLimitStability

/-! ### Section 2: Unit-Period Kyed Maximal $L^q$ Regularity Theorem -/

section UnitPeriodKyed

/-- **Unit-period Kyed maximal $L^q$ regularity for the time-periodic Oseen system on
$\mathbb{T}_1 \times \mathbb{R}^3$**: for every $1 < q < \infty$, there exists $C_0 > 0$ such that
for every $\lambda > 0$ and $f \in L^q(\mathbb{T}_1 \times \mathbb{R}^3; \mathbb{C}^3)$, there
exists a distributional time-periodic Oseen solution $(u, p)$ with weak spatial derivatives
$(Du, D^2 u, Dp)$ and weak time derivative $W_t$, satisfying a.e. divergence-free and momentum
identities, a.e.-$t$ slicewise weak derivatives, local $L^q(\mathbb{T}_1 \times B_R)$ bounds,
global maximal $L^q$ regularity, and all four subcritical mixed $L^q; L^r$ estimates with
constant $C = C_0 \, \Theta(\lambda^2 / (2\pi))$. -/
theorem kyed_oseen_unit_period {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (lam : ℝ), 0 < lam →
        ∀ f : AddCircle (1 : ℝ) × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure 1) →
          let om : ℝ := 2 * Real.pi / 1
          let C := C₀ * oseenThetaPoly (lam ^ 2 / om)
          ∃ (u Wt Dp : AddCircle (1 : ℝ) × Euclid3 → Vec3C)
            (Du : AddCircle (1 : ℝ) × Euclid3 → Mat3C)
            (D2u : AddCircle (1 : ℝ) × Euclid3 → Hess3C) (p : AddCircle (1 : ℝ) × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen 1 lam 0 f u p ∧
            HasSpaceTimeSpatialHessVec 1 u Du D2u ∧ HasSpaceTimeSpatialGradScalar 1 p Dp ∧
            HasWeakShiftedTimeDerivVec 1 0 u Wt ∧
            (∀ᵐ z ∂(torusSpaceMeasure 1), divOfGrad (Du z) = 0) ∧
            (∀ᵐ z ∂(torusSpaceMeasure 1), ∀ j : Fin 3,
              Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) - (lam : ℂ) * Du z (j, 0) + Dp z j =
                f z j) ∧
            (∀ᵐ t : AddCircle (1 : ℝ) ∂(@AddCircle.haarAddCircle 1 _),
              HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
                (fun x ↦ D2u (t, x)) ∧
              HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x))) ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure 1) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure 1) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            (q < 4 →
              MemMixedTorusSpaceLp 1 q (4 * q / (4 - q)) Du ∧
              lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm 1 q (4 * q / (4 - q)) Du ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
            (q < 3 →
              MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) Du ∧
              MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) p ∧
              mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) Du +
                mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) p ≤
                  C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
            (q < 2 →
              MemMixedTorusSpaceLp 1 q (2 * q / (2 - q)) u ∧
              lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm 1 q (2 * q / (2 - q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
            (q < 3 / 2 →
              MemMixedTorusSpaceLp 1 q (3 * q / (3 - 2 * q)) u ∧
              mixedTorusSpaceLpNorm 1 q (3 * q / (3 - 2 * q)) u ≤
                C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₀, hC₀_pos, hbounds⟩ := exists_smooth_oseen_unit_period_bounds hq
  refine ⟨C₀, hC₀_pos, fun lam hlam f hf ↦ ?_⟩
  dsimp only
  set C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
  have hC_pos : 0 < C := mul_pos hC₀_pos (oseenThetaPoly_pos (by positivity))
  have hC_eq : C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi / 1)) = C := by
    simp only [div_one, C]
  rw [hC_eq]
  -- Choose fast-Cauchy approximating sequence `F : ℕ → AnnulusTrigPoly`
  have hexF : ∀ n : ℕ, ∃ G : AnnulusTrigPoly,
      lpNorm (f - G.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) <
        ((1 : ℝ) / 2) ^ (n + 1) :=
    fun n ↦ exists_annulusTrigPoly_lpNorm_sub_lt hq hf (by positivity)
  choose F hF_approx using hexF
  have hF_mem : ∀ n : ℕ, MemLp (F n).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    fun n ↦ (F n).memLp_eval hq.le
  have hF_diff_le : ∀ n : ℕ,
      lpNorm ((F (n + 1)).eval - (F n).eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        ((1 : ℝ) / 2) ^ n := fun n ↦ by
    have heq : (F (n + 1)).eval - (F n).eval = (f - (F n).eval) - (f - (F (n + 1)).eval) := by
      ext z j; simp
    rw [heq]
    have htri := lpNorm_sub_le_of_one_le hq.le (hf.sub (hF_mem n)) (hf.sub (hF_mem (n + 1)))
    have h1 := hF_approx n
    have h2 := hF_approx (n + 1)
    have hgeom : ((1 : ℝ) / 2) ^ (n + 1) + ((1 : ℝ) / 2) ^ (n + 2) ≤ ((1 : ℝ) / 2) ^ n := by
      rw [pow_succ, pow_succ, pow_succ]
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
      linarith
    linarith
  have hF_sub_le : ∀ n : ℕ,
      lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        ((1 : ℝ) / 2) ^ n := fun n ↦ by
    have heq : ((F (n + 1)).sub (F n)).eval = (F (n + 1)).eval - (F n).eval :=
      funext fun z ↦ AnnulusTrigPoly.eval_sub (F (n + 1)) (F n) z
    rw [heq]
    exact hF_diff_le n
  have hF_sum : Summable (fun n ↦
      lpNorm ((F (n + 1)).eval - (F n).eval) (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
    summable_of_le_mul_two_pow 1 (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ by simpa only [one_mul] using hF_diff_le n)
  have hF_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ (F n).eval) hF_mem hF_sum
  set fLim : AddCircle (1 : ℝ) × Euclid3 → Vec3C := fun z ↦ limUnder atTop (fun n ↦ (F n).eval z)
  have hfLim_ae : fLim =ᵐ[torusSpaceMeasure 1] f := by
    have hzero : lpNorm (f - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1) = 0 := by
      refine le_antisymm ?_ lpNorm_nonneg
      have hle_n : ∀ n : ℕ, lpNorm (f - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
          lpNorm (f - (F n).eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
          lpNorm ((F n).eval - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun n ↦ by
        have heq : f - fLim = (f - (F n).eval) + ((F n).eval - fLim) := by ext z j; simp
        rw [heq]
        exact lpNorm_add_le_of_one_le hq.le (hf.sub (hF_mem n)) ((hF_mem n).sub hF_fc.2.1)
      have ht1 : Tendsto (fun n ↦ lpNorm (f - (F n).eval) (ENNReal.ofReal q) (torusSpaceMeasure 1))
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hF_approx n).le)
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_add_atTop_nat 1))
      have ht_sum : Tendsto (fun n ↦
          lpNorm (f - (F n).eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
          lpNorm ((F n).eval - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1)) atTop (𝓝 0) := by
        simpa only [add_zero] using ht1.add hF_fc.2.2.1
      exact ge_of_tendsto ht_sum (Eventually.of_forall hle_n)
    have hdiff_mem : MemLp (f - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1) := hf.sub hF_fc.2.1
    have he0 : eLpNorm (f - fLim) (ENNReal.ofReal q) (torusSpaceMeasure 1) = 0 := by
      rw [← ENNReal.ofReal_toReal hdiff_mem.eLpNorm_lt_top.ne]
      simpa only [lpNorm, ENNReal.ofReal_zero] using congrArg ENNReal.ofReal hzero
    have hae0 : (f - fLim) =ᵐ[torusSpaceMeasure 1] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hq0).ne').1 he0
    exact ((sub_ae_eq_zero f fLim).1 hae0).symm
  have hF_ae_f : ∀ᵐ z ∂(torusSpaceMeasure 1), Tendsto (fun n ↦ (F n).eval z) atTop (𝓝 (f z)) := by
    filter_upwards [hF_fc.1, hfLim_ae] with z hz heq
    rwa [← heq]
  have hF_norm_tend : Tendsto (fun n ↦ lpNorm (F n).eval (ENNReal.ofReal q) (torusSpaceMeasure 1))
      atTop (𝓝 (lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1))) := by
    have heq_n : lpNorm fLim (ENNReal.ofReal q) (torusSpaceMeasure 1) =
        lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      dsimp only [lpNorm]; rw [eLpNorm_congr_ae hfLim_ae]
    have hnt := hF_fc.2.2.2
    rwa [heq_n] at hnt
  -- Define pointwise limit fields
  set u : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
    fun z ↦ limUnder atTop (fun n ↦ renormU q lam (F n) z)
  set Du : AddCircle (1 : ℝ) × Euclid3 → Mat3C :=
    fun z ↦ limUnder atTop (fun n ↦ renormDu q lam (F n) z)
  set D2u : AddCircle (1 : ℝ) × Euclid3 → Hess3C :=
    fun z ↦ limUnder atTop (fun n ↦ smoothD2u lam (F n) z)
  set Wt : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
    fun z ↦ limUnder atTop (fun n ↦ smoothWt lam (F n) z)
  set p : AddCircle (1 : ℝ) × Euclid3 → ℂ :=
    fun z ↦ limUnder atTop (fun n ↦ renormP q (F n) z)
  set Dp : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
    fun z ↦ limUnder atTop (fun n ↦ smoothDp (F n) z)
  set DrLim : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
    fun z ↦ limUnder atTop (fun n ↦ gradCol (smoothDu lam (F n) z) 0)
  -- Global fast-Cauchy limits for Wt, D2u, gradCol Du 0, Dp
  have hB : ∀ G : AnnulusTrigPoly,
      MemLp (smoothWt lam G) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      MemLp (smoothD2u lam G) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      MemLp (fun z ↦ gradCol (smoothDu lam G z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      MemLp (smoothDp G) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (smoothWt lam G) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm (smoothD2u lam G) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lam * lpNorm (fun z ↦ gradCol (smoothDu lam G z) 0) (ENNReal.ofReal q)
          (torusSpaceMeasure 1) +
        lpNorm (smoothDp G) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
          C * lpNorm G.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    fun G ↦ let hG := hbounds lam hlam G; ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1⟩
  have hWt_sum : Summable (fun n ↦ lpNorm (smoothWt lam (F (n + 1)) - smoothWt lam (F n))
      (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
    refine summable_of_le_mul_two_pow C (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
    have heq : smoothWt lam (F (n + 1)) - smoothWt lam (F n) =
        smoothWt lam ((F (n + 1)).sub (F n)) :=
      funext fun z ↦ (smoothWt_sub lam (F (n + 1)) (F n) z).symm
    rw [heq]
    have hmax := (hB ((F (n + 1)).sub (F n))).2.2.2.2
    have h1 : lpNorm (smoothWt lam ((F (n + 1)).sub (F n))) (ENNReal.ofReal q)
        (torusSpaceMeasure 1) ≤ C * lpNorm ((F (n + 1)).sub (F n)).eval
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothD2u lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol
          (smoothDu lam ((F (n + 1)).sub (F n)) z) 0) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1)),
        lpNorm_nonneg (f := smoothDp ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
  have hD2u_sum : Summable (fun n ↦ lpNorm (smoothD2u lam (F (n + 1)) - smoothD2u lam (F n))
      (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
    refine summable_of_le_mul_two_pow C (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
    have heq : smoothD2u lam (F (n + 1)) - smoothD2u lam (F n) =
        smoothD2u lam ((F (n + 1)).sub (F n)) :=
      funext fun z ↦ (smoothD2u_sub lam (F (n + 1)) (F n) z).symm
    rw [heq]
    have hmax := (hB ((F (n + 1)).sub (F n))).2.2.2.2
    have h1 : lpNorm (smoothD2u lam ((F (n + 1)).sub (F n))) (ENNReal.ofReal q)
        (torusSpaceMeasure 1) ≤ C * lpNorm ((F (n + 1)).sub (F n)).eval
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothWt lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol
          (smoothDu lam ((F (n + 1)).sub (F n)) z) 0) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1)),
        lpNorm_nonneg (f := smoothDp ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
  have hDr_sum : Summable (fun n ↦ lpNorm ((fun z ↦ gradCol (smoothDu lam (F (n + 1)) z) 0) -
      (fun z ↦ gradCol (smoothDu lam (F n) z) 0)) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
    refine summable_of_le_mul_two_pow (C / lam) (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
    have heq : (fun z ↦ gradCol (smoothDu lam (F (n + 1)) z) 0) -
        (fun z ↦ gradCol (smoothDu lam (F n) z) 0) =
        fun z ↦ gradCol (smoothDu lam ((F (n + 1)).sub (F n)) z) 0 := by
      ext z j; simp [smoothDu_sub]
    rw [heq]
    have hmax := (hB ((F (n + 1)).sub (F n))).2.2.2.2
    have h1 : lpNorm (fun z ↦ gradCol (smoothDu lam ((F (n + 1)).sub (F n)) z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (C / lam) * lpNorm ((F (n + 1)).sub (F n)).eval
          (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
      linarith [lpNorm_nonneg (f := smoothWt lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothD2u lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothDp ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) (div_nonneg hC_pos.le hlam.le))
  have hDp_sum : Summable (fun n ↦ lpNorm (smoothDp (F (n + 1)) - smoothDp (F n))
      (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
    refine summable_of_le_mul_two_pow C (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
    have heq : smoothDp (F (n + 1)) - smoothDp (F n) = smoothDp ((F (n + 1)).sub (F n)) :=
      funext fun z ↦ (smoothDp_sub (F (n + 1)) (F n) z).symm
    rw [heq]
    have hmax := (hB ((F (n + 1)).sub (F n))).2.2.2.2
    have h1 : lpNorm (smoothDp ((F (n + 1)).sub (F n))) (ENNReal.ofReal q)
        (torusSpaceMeasure 1) ≤ C * lpNorm ((F (n + 1)).sub (F n)).eval
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothWt lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothD2u lam ((F (n + 1)).sub (F n)))
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol
          (smoothDu lam ((F (n + 1)).sub (F n)) z) 0) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1))]
    exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
  have hWt_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ smoothWt lam (F n))
    (fun n ↦ (hB (F n)).1) hWt_sum
  have hD2u_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ smoothD2u lam (F n))
    (fun n ↦ (hB (F n)).2.1) hD2u_sum
  have hDr_fc := fastCauchy_lp_tendsto hq.le (fun n z ↦ gradCol (smoothDu lam (F n) z) 0)
    (fun n ↦ (hB (F n)).2.2.1) hDr_sum
  have hDp_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ smoothDp (F n))
    (fun n ↦ (hB (F n)).2.2.2.1) hDp_sum
  -- Local L^q(T_1 × B_R) fast-Cauchy limits for u, Du, p on every ball R > 0
  have hloc_ball : ∀ R : ℝ, 0 < R →
      let μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
      ((∀ n, MemLp (renormU q lam (F n)) (ENNReal.ofReal q) μR) ∧
        MemLp u (ENNReal.ofReal q) μR ∧
        Tendsto (fun n ↦ lpNorm (renormU q lam (F n) - u) (ENNReal.ofReal q) μR) atTop (𝓝 0) ∧
        Summable (fun n ↦ lpNorm (renormU q lam (F (n + 1)) - renormU q lam (F n))
          (ENNReal.ofReal q) μR) ∧
        (∀ᵐ z ∂μR, Tendsto (fun n ↦ renormU q lam (F n) z) atTop (𝓝 (u z)))) ∧
      ((∀ n, MemLp (renormDu q lam (F n)) (ENNReal.ofReal q) μR) ∧
        MemLp Du (ENNReal.ofReal q) μR ∧
        Tendsto (fun n ↦ lpNorm (renormDu q lam (F n) - Du) (ENNReal.ofReal q) μR) atTop (𝓝 0) ∧
        Summable (fun n ↦ lpNorm (renormDu q lam (F (n + 1)) - renormDu q lam (F n))
          (ENNReal.ofReal q) μR) ∧
        (∀ᵐ z ∂μR, Tendsto (fun n ↦ renormDu q lam (F n) z) atTop (𝓝 (Du z)))) ∧
      ((∀ n, MemLp (renormP q (F n)) (ENNReal.ofReal q) μR) ∧
        MemLp p (ENNReal.ofReal q) μR ∧
        Tendsto (fun n ↦ lpNorm (renormP q (F n) - p) (ENNReal.ofReal q) μR) atTop (𝓝 0) ∧
        Summable (fun n ↦ lpNorm (renormP q (F (n + 1)) - renormP q (F n))
          (ENNReal.ofReal q) μR) ∧
        (∀ᵐ z ∂μR, Tendsto (fun n ↦ renormP q (F n) z) atTop (𝓝 (p z)))) := by
    intro R hR
    obtain ⟨KR, hKR_pos, hKR⟩ := exists_renorm_local_lq_bound (q := q) hq hlam hR
    set μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
    have hU_mem : ∀ n, MemLp (renormU q lam (F n)) (ENNReal.ofReal q) μR := fun n ↦ (hKR (F n)).1
    have hDu_mem : ∀ n, MemLp (renormDu q lam (F n)) (ENNReal.ofReal q) μR :=
      fun n ↦ (hKR (F n)).2.1
    have hP_mem : ∀ n, MemLp (renormP q (F n)) (ENNReal.ofReal q) μR := fun n ↦ (hKR (F n)).2.2.1
    have hU_sum : Summable (fun n ↦ lpNorm (renormU q lam (F (n + 1)) - renormU q lam (F n))
        (ENNReal.ofReal q) μR) := by
      refine summable_of_le_mul_two_pow KR (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
      have heq : renormU q lam (F (n + 1)) - renormU q lam (F n) =
          renormU q lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (renormU_sub q lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have hsum3 := (hKR ((F (n + 1)).sub (F n))).2.2.2
      have h1 : lpNorm (renormU q lam ((F (n + 1)).sub (F n))) (ENNReal.ofReal q) μR ≤
          KR * lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        linarith [lpNorm_nonneg (f := renormDu q lam ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR),
          lpNorm_nonneg (f := renormP q ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR)]
      exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hKR_pos.le)
    have hDu_sum : Summable (fun n ↦ lpNorm (renormDu q lam (F (n + 1)) - renormDu q lam (F n))
        (ENNReal.ofReal q) μR) := by
      refine summable_of_le_mul_two_pow KR (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
      have heq : renormDu q lam (F (n + 1)) - renormDu q lam (F n) =
          renormDu q lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (renormDu_sub q lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have hsum3 := (hKR ((F (n + 1)).sub (F n))).2.2.2
      have h1 : lpNorm (renormDu q lam ((F (n + 1)).sub (F n))) (ENNReal.ofReal q) μR ≤
          KR * lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        linarith [lpNorm_nonneg (f := renormU q lam ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR),
          lpNorm_nonneg (f := renormP q ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR)]
      exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hKR_pos.le)
    have hP_sum : Summable (fun n ↦ lpNorm (renormP q (F (n + 1)) - renormP q (F n))
        (ENNReal.ofReal q) μR) := by
      refine summable_of_le_mul_two_pow KR (fun _ ↦ lpNorm_nonneg) fun n ↦ ?_
      have heq : renormP q (F (n + 1)) - renormP q (F n) = renormP q ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (renormP_sub q (F (n + 1)) (F n) z).symm
      rw [heq]
      have hsum3 := (hKR ((F (n + 1)).sub (F n))).2.2.2
      have h1 : lpNorm (renormP q ((F (n + 1)).sub (F n))) (ENNReal.ofReal q) μR ≤
          KR * lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        linarith [lpNorm_nonneg (f := renormU q lam ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR),
          lpNorm_nonneg (f := renormDu q lam ((F (n + 1)).sub (F n)))
            (p := ENNReal.ofReal q) (μ := μR)]
      exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hKR_pos.le)
    have hU_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ renormU q lam (F n)) hU_mem hU_sum
    have hDu_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ renormDu q lam (F n)) hDu_mem hDu_sum
    have hP_fc := fastCauchy_lp_tendsto hq.le (fun n ↦ renormP q (F n)) hP_mem hP_sum
    exact ⟨⟨hU_mem, hU_fc.2.1, hU_fc.2.2.1, hU_sum, hU_fc.1⟩,
      ⟨hDu_mem, hDu_fc.2.1, hDu_fc.2.2.1, hDu_sum, hDu_fc.1⟩,
      ⟨hP_mem, hP_fc.2.1, hP_fc.2.2.1, hP_sum, hP_fc.1⟩⟩
  -- Global a.e. pointwise convergence of renormDu to Du
  have hDu_ae : ∀ᵐ z ∂(torusSpaceMeasure 1),
      Tendsto (fun n ↦ renormDu q lam (F n) z) atTop (𝓝 (Du z)) :=
    ae_torus_of_ae_restrict_ball_nat fun m ↦ (hloc_ball (m + 1 : ℝ) (by positivity)).2.1.2.2.2.2
  -- Identify `gradCol (Du z) 0` with `DrLim` a.e.
  have hDr_ae_eq : (fun z ↦ gradCol (Du z) 0) =ᵐ[torusSpaceMeasure 1] DrLim := by
    filter_upwards [hDu_ae, hDr_fc.1] with z hDuz hDrz
    have h1 : Tendsto (fun n ↦ gradCol (renormDu q lam (F n) z) 0) atTop
        (𝓝 (gradCol (Du z) 0)) := (continuous_gradCol 0).continuousAt.tendsto.comp hDuz
    have heq : (fun n ↦ gradCol (renormDu q lam (F n) z) 0) =
        fun n ↦ gradCol (smoothDu lam (F n) z) 0 :=
      funext fun n ↦ gradCol_renormDu_zero q lam (F n) z
    rw [heq] at h1
    exact tendsto_nhds_unique h1 hDrz
  have hDr_mem : MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    hDr_fc.2.1.ae_eq hDr_ae_eq.symm
  have hDr_norm_eq : lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) =
      lpNorm DrLim (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    dsimp only [lpNorm]; rw [eLpNorm_congr_ae hDr_ae_eq]
  -- Global a.e. divergence-free and momentum PDE identities
  have hdiv_ae : ∀ᵐ z ∂(torusSpaceMeasure 1), divOfGrad (Du z) = 0 := by
    filter_upwards [hDu_ae] with z hz
    have hcont_div : Continuous (divOfGrad : Mat3C → ℂ) := by
      have heq : (divOfGrad : Mat3C → ℂ) =
          fun A ↦ A (0, 0) + A (1, 1) + A (2, 2) :=
        funext fun A ↦ by rw [divOfGrad_def, Fin.sum_univ_three]
      rw [heq]
      exact ((PiLp.continuous_apply 2 _ (0, 0)).add
        (PiLp.continuous_apply 2 _ (1, 1))).add (PiLp.continuous_apply 2 _ (2, 2))
    have h1 : Tendsto (fun n ↦ divOfGrad (renormDu q lam (F n) z)) atTop
        (𝓝 (divOfGrad (Du z))) := hcont_div.continuousAt.tendsto.comp hz
    have h0 : (fun n ↦ divOfGrad (renormDu q lam (F n) z)) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ divOfGrad_renormDu q lam (F n) z
    rw [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hmom_ae : ∀ᵐ z ∂(torusSpaceMeasure 1), ∀ j : Fin 3,
      Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) - (lam : ℂ) * Du z (j, 0) + Dp z j = f z j := by
    filter_upwards [hWt_fc.1, hD2u_fc.1, hDu_ae, hDp_fc.1, hF_ae_f] with
      z hWtz hD2uz hDuz hDpz hFz j
    have ht_w : Tendsto (fun n ↦ smoothWt lam (F n) z j) atTop (𝓝 (Wt z j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hWtz
    have ht_d2 : Tendsto (fun n ↦ ∑ k : Fin 3, smoothD2u lam (F n) z (j, k, k)) atTop
        (𝓝 (∑ k : Fin 3, D2u z (j, k, k))) := by
      simp_rw [Fin.sum_univ_three]
      exact (((PiLp.continuous_apply 2 _ (j, 0, 0)).continuousAt.tendsto.comp hD2uz).add
        ((PiLp.continuous_apply 2 _ (j, 1, 1)).continuousAt.tendsto.comp hD2uz)).add
        ((PiLp.continuous_apply 2 _ (j, 2, 2)).continuousAt.tendsto.comp hD2uz)
    have ht_du : Tendsto (fun n ↦ (lam : ℂ) * renormDu q lam (F n) z (j, 0)) atTop
        (𝓝 ((lam : ℂ) * Du z (j, 0))) :=
      ((PiLp.continuous_apply 2 _ (j, 0)).continuousAt.tendsto.comp hDuz).const_mul (lam : ℂ)
    have ht_dp : Tendsto (fun n ↦ smoothDp (F n) z j) atTop (𝓝 (Dp z j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hDpz
    have ht_f : Tendsto (fun n ↦ (F n).eval z j) atTop (𝓝 (f z j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hFz
    have ht_lhs : Tendsto (fun n ↦ smoothWt lam (F n) z j -
        (∑ k : Fin 3, smoothD2u lam (F n) z (j, k, k)) -
        (lam : ℂ) * renormDu q lam (F n) z (j, 0) + smoothDp (F n) z j) atTop
        (𝓝 (Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) - (lam : ℂ) * Du z (j, 0) + Dp z j)) :=
      ((ht_w.sub ht_d2).sub ht_du).add ht_dp
    have heq_n : (fun n ↦ smoothWt lam (F n) z j -
        (∑ k : Fin 3, smoothD2u lam (F n) z (j, k, k)) -
        (lam : ℂ) * renormDu q lam (F n) z (j, 0) + smoothDp (F n) z j) =
        fun n ↦ (F n).eval z j :=
      funext fun n ↦ renorm_oseen_pde_pointwise q lam (F n) z j
    rw [heq_n] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_f
  -- Space-time weak derivatives via local L^q convergence on balls
  have hD2u_loc : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (smoothD2u lam (F n)) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp D2u (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (smoothD2u lam (F n) - D2u) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0) :=
    fun R _ ↦ ⟨fun n ↦ memLp_restrict_ball_of_global (hB (F n)).2.1,
      memLp_restrict_ball_of_global hD2u_fc.2.1,
      tendsto_lpNorm_restrict_ball_of_global (fun n ↦ (hB (F n)).2.1) hD2u_fc.2.1 hD2u_fc.2.2.1⟩
  have hWt_loc : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (smoothWt lam (F n)) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp Wt (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (smoothWt lam (F n) - Wt) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0) :=
    fun R _ ↦ ⟨fun n ↦ memLp_restrict_ball_of_global (hB (F n)).1,
      memLp_restrict_ball_of_global hWt_fc.2.1,
      tendsto_lpNorm_restrict_ball_of_global (fun n ↦ (hB (F n)).1) hWt_fc.2.1 hWt_fc.2.2.1⟩
  have hDp_loc : ∀ R : ℝ, 0 < R →
      (∀ n, MemLp (smoothDp (F n)) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) ∧
      MemLp Dp (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ∧
      Tendsto (fun n ↦ lpNorm (smoothDp (F n) - Dp) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0) :=
    fun R _ ↦ ⟨fun n ↦ memLp_restrict_ball_of_global (hB (F n)).2.2.2.1,
      memLp_restrict_ball_of_global hDp_fc.2.1,
      tendsto_lpNorm_restrict_ball_of_global (fun n ↦ (hB (F n)).2.2.2.1) hDp_fc.2.1
        hDp_fc.2.2.1⟩
  have hhess : HasSpaceTimeSpatialHessVec 1 u Du D2u := by
    refine ⟨fun j k ↦ hasSpaceTimeSpatialWeakDeriv_of_ball_tendsto hq.le (unitMultiIndex k)
        (fun R hR ↦ memLp_and_tendsto_of_clm
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) (fun v ↦ PiLp.norm_apply_le v j)
          (hloc_ball R hR).1.1 (hloc_ball R hR).1.2.1 (hloc_ball R hR).1.2.2.1)
        (fun R hR ↦ memLp_and_tendsto_of_clm
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, k))
          (fun M ↦ PiLp.norm_apply_le M (j, k))
          (hloc_ball R hR).2.1.1 (hloc_ball R hR).2.1.2.1 (hloc_ball R hR).2.1.2.2.1)
        (fun n ↦ (hasSpaceTimeSpatialHessVec_renorm q lam (F n)).1 j k),
      fun j k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_ball_tendsto hq.le
          (unitMultiIndex k + unitMultiIndex l)
          (fun R hR ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) (fun v ↦ PiLp.norm_apply_le v j)
            (hloc_ball R hR).1.1 (hloc_ball R hR).1.2.1 (hloc_ball R hR).1.2.2.1)
          (fun R hR ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ) (j, k, l))
            (fun H ↦ PiLp.norm_apply_le H (j, k, l))
            (hD2u_loc R hR).1 (hD2u_loc R hR).2.1 (hD2u_loc R hR).2.2)
          (fun n ↦ ((hasSpaceTimeSpatialHessVec_renorm q lam (F n)).2 j k l).1),
        hasSpaceTimeSpatialWeakDeriv_of_ball_tendsto hq.le (unitMultiIndex l)
          (fun R hR ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, k))
            (fun M ↦ PiLp.norm_apply_le M (j, k))
            (hloc_ball R hR).2.1.1 (hloc_ball R hR).2.1.2.1 (hloc_ball R hR).2.1.2.2.1)
          (fun R hR ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ) (j, k, l))
            (fun H ↦ PiLp.norm_apply_le H (j, k, l))
            (hD2u_loc R hR).1 (hD2u_loc R hR).2.1 (hD2u_loc R hR).2.2)
          (fun n ↦ ((hasSpaceTimeSpatialHessVec_renorm q lam (F n)).2 j k l).2)⟩⟩
  have hgradp : HasSpaceTimeSpatialGradScalar 1 p Dp := fun k ↦
    hasSpaceTimeSpatialWeakDeriv_of_ball_tendsto hq.le (unitMultiIndex k)
      (fun R hR ↦ ⟨(hloc_ball R hR).2.2.1, (hloc_ball R hR).2.2.2.1,
        (hloc_ball R hR).2.2.2.2.1⟩)
      (fun R hR ↦ memLp_and_tendsto_of_clm
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) k) (fun v ↦ PiLp.norm_apply_le v k)
        (hDp_loc R hR).1 (hDp_loc R hR).2.1 (hDp_loc R hR).2.2)
      (fun n ↦ hasSpaceTimeSpatialGradScalar_renorm q (F n) k)
  have hwt : HasWeakShiftedTimeDerivVec 1 0 u Wt :=
    hasWeakShiftedTimeDerivVec_of_ball_tendsto hq.le
      (fun R hR ↦ ⟨(hloc_ball R hR).1.1, (hloc_ball R hR).1.2.1, (hloc_ball R hR).1.2.2.1⟩)
      hWt_loc (fun n ↦ hasWeakShiftedTimeDerivVec_renorm q lam (F n))
  have hf_loc : LocallyIntegrable f (torusSpaceMeasure 1) :=
    locallyIntegrable_of_memLp_ball_torus hq.le (fun _ _ ↦ memLp_restrict_ball_of_global hf)
  have hdist : IsDistributionalModifiedTimePeriodicOseen 1 lam 0 f u p :=
    isDistributionalModifiedTimePeriodicOseen_of_weak_eq hf_loc hhess hgradp hwt hdiv_ae hmom_ae
  -- Slicewise a.e.-t weak derivatives via ae_slice_fastCauchy_ball_tendsto over m : ℕ
  have hslice_all : ∀ᵐ t : AddCircle (1 : ℝ) ∂(@AddCircle.haarAddCircle 1 _),
      HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
        (fun x ↦ D2u (t, x)) ∧
      HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) := by
    have hD2u_sum_ball : ∀ m : ℕ, Summable (fun n ↦
        lpNorm (smoothD2u lam (F (n + 1)) - smoothD2u lam (F n)) (ENNReal.ofReal q)
          ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) :=
      fun m ↦ Summable.of_nonneg_of_le (fun _ ↦ lpNorm_nonneg)
        (fun n ↦ lpNorm_restrict_le ((hB (F (n + 1))).2.1.sub (hB (F n)).2.1)) hD2u_sum
    have hDp_sum_ball : ∀ m : ℕ, Summable (fun n ↦
        lpNorm (smoothDp (F (n + 1)) - smoothDp (F n)) (ENNReal.ofReal q)
          ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) :=
      fun m ↦ Summable.of_nonneg_of_le (fun _ ↦ lpNorm_nonneg)
        (fun n ↦ lpNorm_restrict_le ((hB (F (n + 1))).2.2.2.1.sub (hB (F n)).2.2.2.1)) hDp_sum
    have hU_sl := ae_all_iff.2 fun m : ℕ ↦
      ae_slice_fastCauchy_ball_tendsto (R := (m + 1 : ℝ)) hq.le (fun n ↦ renormU q lam (F n))
        (hloc_ball (m + 1 : ℝ) (by positivity)).1.1
        (hloc_ball (m + 1 : ℝ) (by positivity)).1.2.2.2.1
    have hDu_sl := ae_all_iff.2 fun m : ℕ ↦
      ae_slice_fastCauchy_ball_tendsto (R := (m + 1 : ℝ)) hq.le (fun n ↦ renormDu q lam (F n))
        (hloc_ball (m + 1 : ℝ) (by positivity)).2.1.1
        (hloc_ball (m + 1 : ℝ) (by positivity)).2.1.2.2.2.1
    have hD2u_sl := ae_all_iff.2 fun m : ℕ ↦
      ae_slice_fastCauchy_ball_tendsto (R := (m + 1 : ℝ)) hq.le (fun n ↦ smoothD2u lam (F n))
        (hD2u_loc (m + 1 : ℝ) (by positivity)).1 (hD2u_sum_ball m)
    have hP_sl := ae_all_iff.2 fun m : ℕ ↦
      ae_slice_fastCauchy_ball_tendsto (R := (m + 1 : ℝ)) hq.le (fun n ↦ renormP q (F n))
        (hloc_ball (m + 1 : ℝ) (by positivity)).2.2.1
        (hloc_ball (m + 1 : ℝ) (by positivity)).2.2.2.2.2.1
    have hDp_sl := ae_all_iff.2 fun m : ℕ ↦
      ae_slice_fastCauchy_ball_tendsto (R := (m + 1 : ℝ)) hq.le (fun n ↦ smoothDp (F n))
        (hDp_loc (m + 1 : ℝ) (by positivity)).1 (hDp_sum_ball m)
    filter_upwards [hU_sl, hDu_sl, hD2u_sl, hP_sl, hDp_sl] with t htU htDu htD2u htP htDp
    have hU_m : ∀ m : ℕ,
        (∀ n, MemLp (fun x ↦ renormU q lam (F n) (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
        MemLp (fun x ↦ u (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n ↦ lpNorm ((fun x ↦ renormU q lam (F n) (t, x)) - (fun x ↦ u (t, x)))
          (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
          atTop (𝓝 0) :=
      fun m ↦ ⟨fun n ↦ memLp_restrict_ball_euclid_of_cont hq0
          ((continuous_renormU q lam (F n)).comp (continuous_const.prodMk continuous_id)),
        (htU m).1, (htU m).2⟩
    have hDu_m : ∀ m : ℕ,
        (∀ n, MemLp (fun x ↦ renormDu q lam (F n) (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
        MemLp (fun x ↦ Du (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n ↦ lpNorm ((fun x ↦ renormDu q lam (F n) (t, x)) - (fun x ↦ Du (t, x)))
          (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
          atTop (𝓝 0) :=
      fun m ↦ ⟨fun n ↦ memLp_restrict_ball_euclid_of_cont hq0
          ((continuous_renormDu q lam (F n)).comp (continuous_const.prodMk continuous_id)),
        (htDu m).1, (htDu m).2⟩
    have hD2u_m : ∀ m : ℕ,
        (∀ n, MemLp (fun x ↦ smoothD2u lam (F n) (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
        MemLp (fun x ↦ D2u (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n ↦ lpNorm ((fun x ↦ smoothD2u lam (F n) (t, x)) - (fun x ↦ D2u (t, x)))
          (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
          atTop (𝓝 0) :=
      fun m ↦ ⟨fun n ↦ memLp_restrict_ball_euclid_of_cont hq0
          (((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun p ↦ continuous_smoothD2u_coord lam (F n) p)).comp
            (continuous_const.prodMk continuous_id)),
        (htD2u m).1, (htD2u m).2⟩
    have hP_m : ∀ m : ℕ,
        (∀ n, MemLp (fun x ↦ renormP q (F n) (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
        MemLp (fun x ↦ p (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n ↦ lpNorm ((fun x ↦ renormP q (F n) (t, x)) - (fun x ↦ p (t, x)))
          (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
          atTop (𝓝 0) :=
      fun m ↦ ⟨fun n ↦ memLp_restrict_ball_euclid_of_cont hq0
          ((continuous_renormP q (F n)).comp (continuous_const.prodMk continuous_id)),
        (htP m).1, (htP m).2⟩
    have hDp_m : ∀ m : ℕ,
        (∀ n, MemLp (fun x ↦ smoothDp (F n) (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
        MemLp (fun x ↦ Dp (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
        Tendsto (fun n ↦ lpNorm ((fun x ↦ smoothDp (F n) (t, x)) - (fun x ↦ Dp (t, x)))
          (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
          atTop (𝓝 0) :=
      fun m ↦ ⟨fun n ↦ memLp_restrict_ball_euclid_of_cont hq0
          (((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun a ↦ continuous_smoothDp_coord (F n) a)).comp
            (continuous_const.prodMk continuous_id)),
        (htDp m).1, (htDp m).2⟩
    refine ⟨⟨fun j k ↦ hasComplexMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq.le
          (unitMultiIndex k)
          (fun m ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) (fun v ↦ PiLp.norm_apply_le v j)
            (hU_m m).1 (hU_m m).2.1 (hU_m m).2.2)
          (fun m ↦ memLp_and_tendsto_of_clm
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, k))
            (fun M ↦ PiLp.norm_apply_le M (j, k))
            (hDu_m m).1 (hDu_m m).2.1 (hDu_m m).2.2)
          (fun n ↦ (hasWeakSpatialHessVec_renorm_slice q lam (F n) t).1 j k),
        fun j k l ↦ ⟨hasComplexMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq.le
            (unitMultiIndex k + unitMultiIndex l)
            (fun m ↦ memLp_and_tendsto_of_clm
              (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) (fun v ↦ PiLp.norm_apply_le v j)
              (hU_m m).1 (hU_m m).2.1 (hU_m m).2.2)
            (fun m ↦ memLp_and_tendsto_of_clm
              (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ) (j, k, l))
              (fun H ↦ PiLp.norm_apply_le H (j, k, l))
              (hD2u_m m).1 (hD2u_m m).2.1 (hD2u_m m).2.2)
            (fun n ↦ ((hasWeakSpatialHessVec_renorm_slice q lam (F n) t).2 j k l).1),
          hasComplexMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq.le (unitMultiIndex l)
            (fun m ↦ memLp_and_tendsto_of_clm
              (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, k))
              (fun M ↦ PiLp.norm_apply_le M (j, k))
              (hDu_m m).1 (hDu_m m).2.1 (hDu_m m).2.2)
            (fun m ↦ memLp_and_tendsto_of_clm
              (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ) (j, k, l))
              (fun H ↦ PiLp.norm_apply_le H (j, k, l))
              (hD2u_m m).1 (hD2u_m m).2.1 (hD2u_m m).2.2)
            (fun n ↦ ((hasWeakSpatialHessVec_renorm_slice q lam (F n) t).2 j k l).2)⟩⟩,
      fun k ↦ hasComplexMultiIndexWeakDeriv_univ_of_ball_nat_tendsto hq.le (unitMultiIndex k)
        hP_m
        (fun m ↦ memLp_and_tendsto_of_clm
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) k) (fun v ↦ PiLp.norm_apply_le v k)
          (hDp_m m).1 (hDp_m m).2.1 (hDp_m m).2.2)
        (fun n ↦ hasWeakGradScalarOn_renorm_slice q (F n) t k)⟩
  -- Global maximal regularity inequality by passing to the limit
  have hmax_le :
      lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    rw [hDr_norm_eq]
    have hlhs := ((hWt_fc.2.2.2.add hD2u_fc.2.2.2).add
      (hDr_fc.2.2.2.const_mul lam)).add hDp_fc.2.2.2
    have hrhs := hF_norm_tend.const_mul C
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ (hB (F n)).2.2.2.2)
  -- Conditional mixed-norm estimates
  have hmix4 : q < 4 →
      MemMixedTorusSpaceLp 1 q (4 * q / (4 - q)) Du ∧
      lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm 1 q (4 * q / (4 - q)) Du ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun hq4 ↦ by
    set r4 : ℝ := 4 * q / (4 - q)
    have hr4 : 1 ≤ r4 := by dsimp only [r4]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hlam14 : 0 < lam ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hsum : Summable (fun n ↦ mixedTorusSpaceLpNorm 1 q r4
        (smoothDu lam (F (n + 1)) - smoothDu lam (F n))) := by
      refine summable_of_le_mul_two_pow (C / lam ^ (1 / 4 : ℝ))
        (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) fun n ↦ ?_
      have heq : smoothDu lam (F (n + 1)) - smoothDu lam (F n) =
          smoothDu lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (smoothDu_sub lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have h1 := ((hbounds lam hlam ((F (n + 1)).sub (F n))).2.2.2.2.2.1 hq4).2
      have h2 : mixedTorusSpaceLpNorm 1 q r4 (smoothDu lam ((F (n + 1)).sub (F n))) ≤
          (C / lam ^ (1 / 4 : ℝ)) * lpNorm ((F (n + 1)).sub (F n)).eval
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hlam14]; exact h1
      exact h2.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) (div_nonneg hC_pos.le hlam14.le))
    have hfc := fastCauchy_mixed_tendsto hq.le hr4 (fun n ↦ smoothDu lam (F n))
      (fun n ↦ ((hbounds lam hlam (F n)).2.2.2.2.2.1 hq4).1) hsum
    have hlim_eq : (fun z ↦ limUnder atTop (fun n ↦ smoothDu lam (F n) z)) = Du :=
      funext fun z ↦ congrArg (limUnder atTop)
        (funext fun n ↦ (congrFun (renormDu_eq_smoothDu hq4 lam (F n)) z).symm)
    rw [hlim_eq] at hfc
    refine ⟨hfc.2.1, le_of_tendsto_of_tendsto (hfc.2.2.2.const_mul (lam ^ (1 / 4 : ℝ)))
      (hF_norm_tend.const_mul C) (Eventually.of_forall fun n ↦ ?_)⟩
    exact ((hbounds lam hlam (F n)).2.2.2.2.2.1 hq4).2
  have hmix3 : q < 3 →
      MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) Du ∧
      MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) p ∧
      mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) Du +
        mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) p ≤
          C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun hq3 ↦ by
    set r3 : ℝ := 3 * q / (3 - q)
    have hr3 : 1 ≤ r3 := by dsimp only [r3]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hq4 : q < 4 := by linarith
    have hsum_du : Summable (fun n ↦ mixedTorusSpaceLpNorm 1 q r3
        (smoothDu lam (F (n + 1)) - smoothDu lam (F n))) := by
      refine summable_of_le_mul_two_pow C
        (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) fun n ↦ ?_
      have heq : smoothDu lam (F (n + 1)) - smoothDu lam (F n) =
          smoothDu lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (smoothDu_sub lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have h1 := ((hbounds lam hlam ((F (n + 1)).sub (F n))).2.2.2.2.2.2.1 hq3).2.2
      have h2 : mixedTorusSpaceLpNorm 1 q r3 (smoothDu lam ((F (n + 1)).sub (F n))) ≤
          C * lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        linarith [mixedTorusSpaceLpNorm_nonneg 1 q r3 (smoothP ((F (n + 1)).sub (F n)))]
      exact h2.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
    have hsum_p : Summable (fun n ↦ mixedTorusSpaceLpNorm 1 q r3
        (smoothP (F (n + 1)) - smoothP (F n))) := by
      refine summable_of_le_mul_two_pow C
        (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) fun n ↦ ?_
      have heq : smoothP (F (n + 1)) - smoothP (F n) = smoothP ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (smoothP_sub (F (n + 1)) (F n) z).symm
      rw [heq]
      have h1 := ((hbounds lam hlam ((F (n + 1)).sub (F n))).2.2.2.2.2.2.1 hq3).2.2
      have h2 : mixedTorusSpaceLpNorm 1 q r3 (smoothP ((F (n + 1)).sub (F n))) ≤
          C * lpNorm ((F (n + 1)).sub (F n)).eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        linarith [mixedTorusSpaceLpNorm_nonneg 1 q r3 (smoothDu lam ((F (n + 1)).sub (F n)))]
      exact h2.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
    have hfc_du := fastCauchy_mixed_tendsto hq.le hr3 (fun n ↦ smoothDu lam (F n))
      (fun n ↦ ((hbounds lam hlam (F n)).2.2.2.2.2.2.1 hq3).1) hsum_du
    have hfc_p := fastCauchy_mixed_tendsto hq.le hr3 (fun n ↦ smoothP (F n))
      (fun n ↦ ((hbounds lam hlam (F n)).2.2.2.2.2.2.1 hq3).2.1) hsum_p
    have hlim_du : (fun z ↦ limUnder atTop (fun n ↦ smoothDu lam (F n) z)) = Du :=
      funext fun z ↦ congrArg (limUnder atTop)
        (funext fun n ↦ (congrFun (renormDu_eq_smoothDu hq4 lam (F n)) z).symm)
    have hlim_p : (fun z ↦ limUnder atTop (fun n ↦ smoothP (F n) z)) = p :=
      funext fun z ↦ congrArg (limUnder atTop)
        (funext fun n ↦ (congrFun (renormP_eq_smoothP hq3 (F n)) z).symm)
    rw [hlim_du] at hfc_du
    rw [hlim_p] at hfc_p
    refine ⟨hfc_du.2.1, hfc_p.2.1, le_of_tendsto_of_tendsto (hfc_du.2.2.2.add hfc_p.2.2.2)
      (hF_norm_tend.const_mul C) (Eventually.of_forall fun n ↦ ?_)⟩
    exact ((hbounds lam hlam (F n)).2.2.2.2.2.2.1 hq3).2.2
  have hmix2 : q < 2 →
      MemMixedTorusSpaceLp 1 q (2 * q / (2 - q)) u ∧
      lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm 1 q (2 * q / (2 - q)) u ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun hq2 ↦ by
    set r2 : ℝ := 2 * q / (2 - q)
    have hr2 : 1 ≤ r2 := by dsimp only [r2]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hlam12 : 0 < lam ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hsum : Summable (fun n ↦ mixedTorusSpaceLpNorm 1 q r2
        (smoothU lam (F (n + 1)) - smoothU lam (F n))) := by
      refine summable_of_le_mul_two_pow (C / lam ^ (1 / 2 : ℝ))
        (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) fun n ↦ ?_
      have heq : smoothU lam (F (n + 1)) - smoothU lam (F n) =
          smoothU lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (smoothU_sub lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have h1 := ((hbounds lam hlam ((F (n + 1)).sub (F n))).2.2.2.2.2.2.2.1 hq2).2
      have h2 : mixedTorusSpaceLpNorm 1 q r2 (smoothU lam ((F (n + 1)).sub (F n))) ≤
          (C / lam ^ (1 / 2 : ℝ)) * lpNorm ((F (n + 1)).sub (F n)).eval
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hlam12]; exact h1
      exact h2.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) (div_nonneg hC_pos.le hlam12.le))
    have hfc := fastCauchy_mixed_tendsto hq.le hr2 (fun n ↦ smoothU lam (F n))
      (fun n ↦ ((hbounds lam hlam (F n)).2.2.2.2.2.2.2.1 hq2).1) hsum
    have hlim_eq : (fun z ↦ limUnder atTop (fun n ↦ smoothU lam (F n) z)) = u :=
      funext fun z ↦ congrArg (limUnder atTop)
        (funext fun n ↦ (congrFun (renormU_eq_smoothU hq2 lam (F n)) z).symm)
    rw [hlim_eq] at hfc
    refine ⟨hfc.2.1, le_of_tendsto_of_tendsto (hfc.2.2.2.const_mul (lam ^ (1 / 2 : ℝ)))
      (hF_norm_tend.const_mul C) (Eventually.of_forall fun n ↦ ?_)⟩
    exact ((hbounds lam hlam (F n)).2.2.2.2.2.2.2.1 hq2).2
  have hmix32 : q < 3 / 2 →
      MemMixedTorusSpaceLp 1 q (3 * q / (3 - 2 * q)) u ∧
      mixedTorusSpaceLpNorm 1 q (3 * q / (3 - 2 * q)) u ≤
        C * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun hq32 ↦ by
    set r32 : ℝ := 3 * q / (3 - 2 * q)
    have hr32 : 1 ≤ r32 := by dsimp only [r32]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hq2 : q < 2 := by linarith
    have hsum : Summable (fun n ↦ mixedTorusSpaceLpNorm 1 q r32
        (smoothU lam (F (n + 1)) - smoothU lam (F n))) := by
      refine summable_of_le_mul_two_pow C
        (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) fun n ↦ ?_
      have heq : smoothU lam (F (n + 1)) - smoothU lam (F n) =
          smoothU lam ((F (n + 1)).sub (F n)) :=
        funext fun z ↦ (smoothU_sub lam (F (n + 1)) (F n) z).symm
      rw [heq]
      have h1 := ((hbounds lam hlam ((F (n + 1)).sub (F n))).2.2.2.2.2.2.2.2 hq32).2
      exact h1.trans (mul_le_mul_of_nonneg_left (hF_sub_le n) hC_pos.le)
    have hfc := fastCauchy_mixed_tendsto hq.le hr32 (fun n ↦ smoothU lam (F n))
      (fun n ↦ ((hbounds lam hlam (F n)).2.2.2.2.2.2.2.2 hq32).1) hsum
    have hlim_eq : (fun z ↦ limUnder atTop (fun n ↦ smoothU lam (F n) z)) = u :=
      funext fun z ↦ congrArg (limUnder atTop)
        (funext fun n ↦ (congrFun (renormU_eq_smoothU hq2 lam (F n)) z).symm)
    rw [hlim_eq] at hfc
    refine ⟨hfc.2.1, le_of_tendsto_of_tendsto hfc.2.2.2 (hF_norm_tend.const_mul C)
      (Eventually.of_forall fun n ↦ ?_)⟩
    exact ((hbounds lam hlam (F n)).2.2.2.2.2.2.2.2 hq32).2
  exact ⟨u, Wt, Dp, Du, D2u, p, hdist, hhess, hgradp, hwt, hdiv_ae, hmom_ae, hslice_all,
    fun R hR ↦ ⟨(hloc_ball R hR).1.2.1, (hloc_ball R hR).2.1.2.1, (hloc_ball R hR).2.2.2.1⟩,
    hWt_fc.2.1, hD2u_fc.2.1, hDr_mem, hDp_fc.2.1, hmax_le, hmix4, hmix3, hmix2, hmix32⟩

end UnitPeriodKyed

end TauCeti.PDE
