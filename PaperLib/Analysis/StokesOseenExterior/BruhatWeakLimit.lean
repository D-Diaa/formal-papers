module

public import PaperLib.Analysis.StokesOseenExterior.BruhatLimitTools

/-!
# Pairing Convergence and Weak/Distributional Limit Passage on Torus-Space

This module provides (under standard Lean axioms) $L^q_{\mathrm{loc}}$ pairing convergence and
limit-passage theorems
for weak spatial derivatives, shifted time derivatives, and distributional modified time-periodic
Oseen solutions:

* `TauCeti.PDE.memLp_piLp_coord`, `TauCeti.PDE.tendsto_lpNorm_piLp_coord`: coordinatewise $L^q$
  projections on `PiLp 2`.
* `TauCeti.PDE.tendsto_integral_mul_torusSpace_of_ball`,
  `TauCeti.PDE.tendsto_integral_mul_euclid3_of_ball`: pairing convergence under local $L^q(B_R)$
  convergence.
* `TauCeti.PDE.hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball`,
  `TauCeti.PDE.hasWeakSpatialHessVec_univ_of_tendsto_ball`,
  `TauCeti.PDE.hasWeakGradScalarOn_univ_of_tendsto_ball`: slicewise weak spatial derivative limits.
* `TauCeti.PDE.hasWeakShiftedTimeDerivVec_of_tendsto`,
  `TauCeti.PDE.isDistributionalModifiedTimePeriodicOseen_of_tendsto`: space-time weak shifted
  time-derivative and distributional modified Oseen limits.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal NNReal Topology

/-! ### Pairing Convergence and Weak/Distributional Limit Passage -/

section DistributionalLimitPassage

/-- Coordinate projection preserves `MemLp` on `PiLp 2`. -/
lemma memLp_piLp_coord {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {u : α → PiLp 2 fun _ : ι ↦ ℂ} (hu : MemLp u p μ) (i : ι) :
    MemLp (fun z ↦ u z i) p μ :=
  hu.norm.mono' ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hu.aestronglyMeasurable) (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (u z) i)

/-- Coordinate projection preserves `lpNorm` convergence to zero on `PiLp 2`. -/
lemma tendsto_lpNorm_piLp_coord {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {q : ℝ} {u_seq : ℕ → α → PiLp 2 fun _ : ι ↦ ℂ}
    {u : α → PiLp 2 fun _ : ι ↦ ℂ}
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q) μ)
    (hu : MemLp u (ENNReal.ofReal q) μ)
    (htend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q) μ) atTop (𝓝 0))
    (i : ι) :
    Tendsto (fun n : ℕ ↦ lpNorm (fun z ↦ u_seq n z i - u z i) (ENNReal.ofReal q) μ)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend
  have hsub := (hu_seq n).sub hu
  have hmeas := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hsub.aestronglyMeasurable
  have hmono : eLpNorm (fun z ↦ u_seq n z i - u z i) (ENNReal.ofReal q) μ ≤
      eLpNorm (u_seq n - u) (ENNReal.ofReal q) μ :=
    (eLpNorm_mono_real hmeas fun z ↦ PiLp.norm_apply_le ((u_seq n - u) z) i).trans_eq
      (eLpNorm_norm (hf := hsub.aestronglyMeasurable))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hsub.eLpNorm_lt_top.ne hmono

private lemma norm_integral_mul_le_lpNorm_of_restrict {α 𝕜 : Type*} [MeasurableSpace α]
    [NormedField 𝕜] [NormedSpace ℝ 𝕜] {μ : Measure α} {S : Set α}
    (hS_fin : μ S ≠ ⊤) {q : ℝ} (hq : 1 ≤ q)
    {v : α → 𝕜} (hv : MemLp v (ENNReal.ofReal q) (μ.restrict S))
    {ψ : α → 𝕜} {C : ℝ} (hC : 0 ≤ C) (hψ_bdd : ∀ z : α, ‖ψ z‖ ≤ C)
    (hψ_zero : ∀ z : α, z ∉ S → ψ z = 0) :
    ‖∫ z, v z * ψ z ∂μ‖ ≤
      C * ((μ S).toReal ^ (1 - 1 / q)) * lpNorm v (ENNReal.ofReal q) (μ.restrict S) := by
  have hq0 : 0 < q := by linarith
  have hμS_fin : (μ.restrict S) Set.univ ≠ ⊤ := by rwa [Measure.restrict_apply_univ]
  have hv_int : Integrable v (μ.restrict S) :=
    memLp_integrable_of_measure_ne_top (ENNReal.one_le_ofReal.mpr hq) hv hμS_fin
  have hset_eq : (∫ z, v z * ψ z ∂μ) = ∫ z in S, v z * ψ z ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hψ_zero z hz, mul_zero]).symm
  rw [hset_eq]
  have hnorm_le : ‖∫ z in S, v z * ψ z ∂μ‖ ≤ C * ∫ z in S, ‖v z‖ ∂μ := by
    calc ‖∫ z in S, v z * ψ z ∂μ‖
        ≤ ∫ z in S, ‖v z * ψ z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in S, C * ‖v z‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hv_int.norm.const_mul C) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hψ_bdd z) (norm_nonneg _)
      _ = C * ∫ z in S, ‖v z‖ ∂μ := integral_const_mul C _
  have hL1_le : (∫ z in S, ‖v z‖ ∂μ) ≤
      (μ S).toReal ^ (1 - 1 / q) * lpNorm v (ENNReal.ofReal q) (μ.restrict S) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr hq)
      hv.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hq0.le, div_one]
      at h1
    have hexp_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq hq0.le)
    have hfin_pow : (μ S) ^ (1 - 1 / q) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hexp_nn hS_fin).ne
    have hL1_eq : (∫ z in S, ‖v z‖ ∂μ) = (eLpNorm v 1 (μ.restrict S)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable]
    rw [hL1_eq, ← toReal_eLpNorm, mul_comm ((μ S).toReal ^ (1 - 1 / q))]
    calc (eLpNorm v 1 (μ.restrict S)).toReal
        ≤ (eLpNorm v (ENNReal.ofReal q) (μ.restrict S) * (μ S) ^ (1 - 1 / q)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_lt_top.ne hfin_pow) h1
      _ = (eLpNorm v (ENNReal.ofReal q) (μ.restrict S)).toReal * ((μ S) ^ (1 - 1 / q)).toReal :=
          ENNReal.toReal_mul
      _ = (eLpNorm v (ENNReal.ofReal q) (μ.restrict S)).toReal * (μ S).toReal ^ (1 - 1 / q) := by
          rw [ENNReal.toReal_rpow]
  calc ‖∫ z in S, v z * ψ z ∂μ‖
      ≤ C * ∫ z in S, ‖v z‖ ∂μ := hnorm_le
    _ ≤ C * ((μ S).toReal ^ (1 - 1 / q) * lpNorm v (ENNReal.ofReal q) (μ.restrict S)) :=
        mul_le_mul_of_nonneg_left hL1_le hC
    _ = C * (μ S).toReal ^ (1 - 1 / q) * lpNorm v (ENNReal.ofReal q) (μ.restrict S) := by ring

private lemma integrable_mul_of_memLp_restrict {α 𝕜 : Type*} [MeasurableSpace α]
    [NormedField 𝕜] {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (hS_fin : μ S ≠ ⊤)
    {q : ℝ} (hq : 1 ≤ q) {v ψ : α → 𝕜}
    (hv : MemLp v (ENNReal.ofReal q) (μ.restrict S))
    (hψ_m : AEStronglyMeasurable ψ (μ.restrict S)) {C : ℝ}
    (hψ_bdd : ∀ z : α, ‖ψ z‖ ≤ C) (hψ_zero : ∀ z : α, z ∉ S → ψ z = 0) :
    Integrable (fun z ↦ v z * ψ z) μ := by
  have hμS_fin : (μ.restrict S) Set.univ ≠ ⊤ := by rwa [Measure.restrict_apply_univ]
  have hv_int : Integrable v (μ.restrict S) :=
    memLp_integrable_of_measure_ne_top (ENNReal.one_le_ofReal.mpr hq) hv hμS_fin
  have hon : IntegrableOn (fun z ↦ v z * ψ z) S μ :=
    (hv_int.norm.const_mul C).mono' (hv.aestronglyMeasurable.mul hψ_m)
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hψ_bdd z) (norm_nonneg _))
  rw [← integrable_indicator_iff hS] at hon
  refine hon.congr (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ S
  · simp [Set.indicator_of_mem hz]
  · simp [Set.indicator_of_notMem hz, hψ_zero z hz]

/-- **Space-time pairing convergence**: $L^q(\mathbb{T}_{\mathcal{T}} \times B_R)$ convergence
($q \ge 1$) implies convergence of pairings against continuous test functions vanishing for
$\|x\| \ge R$. -/
theorem tendsto_integral_mul_torusSpace_of_ball (T : ℝ) [Fact (0 < T)] {q R : ℝ} (hq : 1 ≤ q)
    {u_seq : ℕ → AddCircle T × Euclid3 → ℂ} {u : AddCircle T × Euclid3 → ℂ}
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
    (hu : MemLp u (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
    (htend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    {ψ : AddCircle T × Euclid3 → ℂ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ z : AddCircle T × Euclid3, R ≤ ‖z.2‖ → ψ z = 0) :
    Tendsto (fun n : ℕ ↦ ∫ z, u_seq n z * ψ z ∂(torusSpaceMeasure T)) atTop
      (𝓝 (∫ z, u z * ψ z ∂(torusSpaceMeasure T))) := by
  set S : Set (AddCircle T × Euclid3) := Set.univ ×ˢ Metric.ball (0 : Euclid3) R
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hS_fin : torusSpaceMeasure T S ≠ ⊤ := by
    rw [torusSpaceMeasure_prod, measure_univ, one_mul]
    exact (measure_ball_lt_top (x := (0 : Euclid3)) (r := R)).ne
  have hK : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R :
      Set (AddCircle T × Euclid3)) :=
    isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hψ_cont.continuousOn
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hψ_bdd (z : AddCircle T × Euclid3) : ‖ψ z‖ ≤ C := by
    by_cases hz : ‖z.2‖ ≤ R
    · refine (hC₀ z ⟨Set.mem_univ z.1, ?_⟩).trans (le_max_left _ _)
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    · push Not at hz
      rw [hψ_supp z hz.le, norm_zero]
      exact hC
  have hψ_zero (z : AddCircle T × Euclid3) (hz : z ∉ S) : ψ z = 0 := by
    refine hψ_supp z ?_
    by_contra hlt; push Not at hlt
    exact hz ⟨Set.mem_univ z.1, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set Kconst : ℝ := C * (torusSpaceMeasure T S).toReal ^ (1 - 1 / q)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using htend.const_mul Kconst)
  rw [← integral_sub
    (integrable_mul_of_memLp_restrict hS_meas hS_fin hq (hu_seq n)
      hψ_cont.aestronglyMeasurable.restrict hψ_bdd hψ_zero)
    (integrable_mul_of_memLp_restrict hS_meas hS_fin hq hu
      hψ_cont.aestronglyMeasurable.restrict hψ_bdd hψ_zero)]
  have hsub_eq : (fun z : AddCircle T × Euclid3 ↦ u_seq n z * ψ z - u z * ψ z) =
      fun z ↦ (u_seq n - u) z * ψ z := by ext z; simp [sub_mul]
  rw [hsub_eq]
  exact norm_integral_mul_le_lpNorm_of_restrict hS_fin hq ((hu_seq n).sub hu) hC hψ_bdd hψ_zero

/-- **Spatial pairing convergence on $\mathbb{R}^3$**: $L^q(B_R)$ convergence ($q \ge 1$) implies
convergence of pairings against continuous real test functions vanishing for $\|x\| \ge R$. -/
theorem tendsto_integral_mul_euclid3_of_ball {q R : ℝ} (hq : 1 ≤ q)
    {u_seq : ℕ → Euclid3 → ℝ} {u : Euclid3 → ℝ}
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) R)))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) R)))
    (htend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) R))) atTop (𝓝 0))
    {ψ : Euclid3 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x : Euclid3, R ≤ ‖x‖ → ψ x = 0) :
    Tendsto (fun n : ℕ ↦ ∫ x, u_seq n x * ψ x) atTop (𝓝 (∫ x, u x * ψ x)) := by
  set S : Set Euclid3 := Metric.ball (0 : Euclid3) R
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hS_fin : (volume : Measure Euclid3) S ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Euclid3)) (r := R)).ne
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hψ_cont.continuousOn
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hψ_bdd (x : Euclid3) : ‖ψ x‖ ≤ C := by
    by_cases hx : ‖x‖ ≤ R
    · exact (hC₀ x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left _ _)
    · push Not at hx
      rw [hψ_supp x hx.le, norm_zero]
      exact hC
  have hψ_zero (x : Euclid3) (hx : x ∉ S) : ψ x = 0 := by
    refine hψ_supp x ?_
    by_contra hlt; push Not at hlt
    exact hx (by simpa [S, Metric.mem_ball, dist_zero_right] using hlt)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set Kconst : ℝ := C * ((volume : Measure Euclid3) S).toReal ^ (1 - 1 / q)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using htend.const_mul Kconst)
  rw [← integral_sub
    (integrable_mul_of_memLp_restrict hS_meas hS_fin hq (hu_seq n)
      hψ_cont.aestronglyMeasurable.restrict hψ_bdd hψ_zero)
    (integrable_mul_of_memLp_restrict hS_meas hS_fin hq hu
      hψ_cont.aestronglyMeasurable.restrict hψ_bdd hψ_zero)]
  have hsub_eq : (fun x : Euclid3 ↦ u_seq n x * ψ x - u x * ψ x) =
      fun x ↦ (u_seq n - u) x * ψ x := by ext x; simp [sub_mul]
  rw [hsub_eq]
  exact norm_integral_mul_le_lpNorm_of_restrict hS_fin hq ((hu_seq n).sub hu) hC hψ_bdd hψ_zero

private lemma hasMultiIndexWeakDeriv_univ_of_tendsto_ball {q : ℝ} (hq : 1 ≤ q)
    (α : Fin 3 → ℕ) {u_seq w_seq : ℕ → Euclid3 → ℝ} {u w : Euclid3 → ℝ}
    (hweak : ∀ n : ℕ, HasMultiIndexWeakDeriv Set.univ α (u_seq n) (w_seq n))
    (hu_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hw_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (w_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp w (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (w_seq n - w) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0)) :
    HasMultiIndexWeakDeriv Set.univ α u w := by
  refine ⟨(locallyIntegrable_of_memLp_ball (0 : Euclid3) (ENNReal.one_le_ofReal.mpr hq)
      fun m ↦ (hu_ball m).2.1).locallyIntegrableOn _,
    (locallyIntegrable_of_memLp_ball (0 : Euclid3) (ENNReal.one_le_ofReal.mpr hq)
      fun m ↦ (hw_ball m).2.1).locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  obtain ⟨R, hRsub⟩ := hφ.1.isCompact.isBounded.subset_ball (0 : Euclid3)
  let m : ℕ := Nat.ceil (max R 0)
  have hφ_zero (x : Euclid3) (hx : (m + 1 : ℝ) ≤ ‖x‖) : φ x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hRsub hm
    have hle : R ≤ (m : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    linarith
  have hdφ_zero (x : Euclid3) (hx : (m + 1 : ℝ) ≤ ‖x‖) :
      multiIndexPartialDeriv α φ x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hlt : ‖x‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using
        hRsub (tsupport_multiIndexPartialDeriv_subset α φ hm)
    have hle : R ≤ (m : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    linarith
  have hL := tendsto_integral_mul_euclid3_of_ball hq (hu_ball m).1 (hu_ball m).2.1 (hu_ball m).2.2
    (hφ.multiIndexPartialDeriv α).2.1.continuous hdφ_zero
  have hR := (tendsto_integral_mul_euclid3_of_ball hq (hw_ball m).1 (hw_ball m).2.1
    (hw_ball m).2.2 hφ.2.1.continuous hφ_zero).const_mul ((-1 : ℝ) ^ multiIndexAbs α)
  have heq_n (n : ℕ) : (∫ x, u_seq n x * multiIndexPartialDeriv α φ x) =
      (-1 : ℝ) ^ multiIndexAbs α * ∫ x, w_seq n x * φ x := by
    simpa [Measure.restrict_univ] using (hweak n).2.2 φ hφ
  simp_rw [Measure.restrict_univ]
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (heq_n n).symm)

private lemma memLp_re_im_of_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    {u : α → ℂ} (hu : MemLp u (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ (u x).re) (ENNReal.ofReal q) μ ∧
      MemLp (fun x ↦ (u x).im) (ENNReal.ofReal q) μ :=
  ⟨hu.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (u x)),
    hu.norm.mono' (Complex.continuous_im.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (u x))⟩

private lemma tendsto_lpNorm_re_im_of_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} {u_seq : ℕ → α → ℂ} {u : α → ℂ}
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q) μ)
    (hu : MemLp u (ENNReal.ofReal q) μ)
    (htend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ (u_seq n x).re - (u x).re) (ENNReal.ofReal q) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ (u_seq n x).im - (u x).im) (ENNReal.ofReal q) μ)
        atTop (𝓝 0) := by
  have hproj (f : ℂ → ℝ) (hf_c : Continuous f) (hf_le : ∀ z : ℂ, ‖f z‖ ≤ ‖z‖)
      (hf_sub : ∀ a b : ℂ, f (a - b) = f a - f b) :
      Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ f (u_seq n x) - f (u x)) (ENNReal.ofReal q) μ)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend
    have hsub := (hu_seq n).sub hu
    have heq : (fun x ↦ f (u_seq n x) - f (u x)) = fun x ↦ f ((u_seq n - u) x) :=
      funext fun x ↦ (hf_sub (u_seq n x) (u x)).symm
    rw [heq]
    have hmono : eLpNorm (fun x ↦ f ((u_seq n - u) x)) (ENNReal.ofReal q) μ ≤
        eLpNorm (u_seq n - u) (ENNReal.ofReal q) μ :=
      (eLpNorm_mono_real (hf_c.comp_aestronglyMeasurable hsub.aestronglyMeasurable)
        fun x ↦ hf_le ((u_seq n - u) x)).trans_eq (eLpNorm_norm (hf := hsub.aestronglyMeasurable))
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hsub.eLpNorm_lt_top.ne hmono
  exact ⟨hproj Complex.re Complex.continuous_re
      (fun z ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm z) Complex.sub_re,
    hproj Complex.im Complex.continuous_im
      (fun z ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm z) Complex.sub_im⟩

/-- **Limit passage for `HasComplexMultiIndexWeakDeriv` on $\mathbb{R}^3$** under local
$L^q(B_{m+1})$ convergence ($q \ge 1$). -/
theorem hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball {q : ℝ} (hq : 1 ≤ q)
    (α : Fin 3 → ℕ) {u_seq w_seq : ℕ → Euclid3 → ℂ} {u w : Euclid3 → ℂ}
    (hweak : ∀ n : ℕ, HasComplexMultiIndexWeakDeriv Set.univ α (u_seq n) (w_seq n))
    (hu_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hw_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (w_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp w (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (w_seq n - w) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0)) :
    HasComplexMultiIndexWeakDeriv Set.univ α u w :=
  ⟨hasMultiIndexWeakDeriv_univ_of_tendsto_ball hq α (fun n ↦ (hweak n).1)
      (fun m ↦ ⟨fun n ↦ (memLp_re_im_of_complex ((hu_ball m).1 n)).1,
        (memLp_re_im_of_complex (hu_ball m).2.1).1,
        (tendsto_lpNorm_re_im_of_complex (hu_ball m).1 (hu_ball m).2.1 (hu_ball m).2.2).1⟩)
      (fun m ↦ ⟨fun n ↦ (memLp_re_im_of_complex ((hw_ball m).1 n)).1,
        (memLp_re_im_of_complex (hw_ball m).2.1).1,
        (tendsto_lpNorm_re_im_of_complex (hw_ball m).1 (hw_ball m).2.1 (hw_ball m).2.2).1⟩),
    hasMultiIndexWeakDeriv_univ_of_tendsto_ball hq α (fun n ↦ (hweak n).2)
      (fun m ↦ ⟨fun n ↦ (memLp_re_im_of_complex ((hu_ball m).1 n)).2,
        (memLp_re_im_of_complex (hu_ball m).2.1).2,
        (tendsto_lpNorm_re_im_of_complex (hu_ball m).1 (hu_ball m).2.1 (hu_ball m).2.2).2⟩)
      (fun m ↦ ⟨fun n ↦ (memLp_re_im_of_complex ((hw_ball m).1 n)).2,
        (memLp_re_im_of_complex (hw_ball m).2.1).2,
        (tendsto_lpNorm_re_im_of_complex (hw_ball m).1 (hw_ball m).2.1 (hw_ball m).2.2).2⟩)⟩

/-- **Limit passage for `HasWeakSpatialHessVec` on $\mathbb{R}^3$** under local $L^q(B_{m+1})$
convergence ($q \ge 1$). -/
theorem hasWeakSpatialHessVec_univ_of_tendsto_ball {q : ℝ} (hq : 1 ≤ q)
    {u_seq : ℕ → Euclid3 → Vec3C} {Du_seq : ℕ → Euclid3 → Mat3C}
    {D2u_seq : ℕ → Euclid3 → Hess3C} {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    {D2u : Euclid3 → Hess3C}
    (hhess : ∀ n : ℕ, HasWeakSpatialHessVec Set.univ (u_seq n) (Du_seq n) (D2u_seq n))
    (hu_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hDu_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (Du_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (Du_seq n - Du) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hD2u_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (D2u_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (D2u_seq n - D2u) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0)) :
    HasWeakSpatialHessVec Set.univ u Du D2u := by
  have hu_c (j : Fin 3) (m : ℕ) :
      (∀ n : ℕ, MemLp (fun x ↦ u_seq n x j) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp (fun x ↦ u x j) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ u_seq n x j - u x j) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0) :=
    ⟨fun n ↦ memLp_piLp_coord ((hu_ball m).1 n) j, memLp_piLp_coord (hu_ball m).2.1 j,
      tendsto_lpNorm_piLp_coord (hu_ball m).1 (hu_ball m).2.1 (hu_ball m).2.2 j⟩
  have hDu_c (j k : Fin 3) (m : ℕ) :
      (∀ n : ℕ, MemLp (fun x ↦ Du_seq n x (j, k)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp (fun x ↦ Du x (j, k)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ Du_seq n x (j, k) - Du x (j, k)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0) :=
    ⟨fun n ↦ memLp_piLp_coord ((hDu_ball m).1 n) (j, k),
      memLp_piLp_coord (hDu_ball m).2.1 (j, k),
      tendsto_lpNorm_piLp_coord (hDu_ball m).1 (hDu_ball m).2.1 (hDu_ball m).2.2 (j, k)⟩
  have hD2u_c (j k l : Fin 3) (m : ℕ) :
      (∀ n : ℕ, MemLp (fun x ↦ D2u_seq n x (j, k, l)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp (fun x ↦ D2u x (j, k, l)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ D2u_seq n x (j, k, l) - D2u x (j, k, l))
        (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))))
        atTop (𝓝 0) :=
    ⟨fun n ↦ memLp_piLp_coord ((hD2u_ball m).1 n) (j, k, l),
      memLp_piLp_coord (hD2u_ball m).2.1 (j, k, l),
      tendsto_lpNorm_piLp_coord (hD2u_ball m).1 (hD2u_ball m).2.1 (hD2u_ball m).2.2 (j, k, l)⟩
  exact hasWeakSpatialHessVec_iff.mpr
    ⟨fun j k ↦ hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball hq (unitMultiIndex k)
        (fun n ↦ (hhess n).1 j k) (hu_c j) (hDu_c j k),
      fun j k l ↦ ⟨hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball hq
          (unitMultiIndex k + unitMultiIndex l) (fun n ↦ ((hhess n).2 j k l).1)
          (hu_c j) (hD2u_c j k l),
        hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball hq (unitMultiIndex l)
          (fun n ↦ ((hhess n).2 j k l).2) (hDu_c j k) (hD2u_c j k l)⟩⟩

/-- **Limit passage for `HasWeakGradScalarOn` on $\mathbb{R}^3$** under local $L^q(B_{m+1})$
convergence ($q \ge 1$). -/
theorem hasWeakGradScalarOn_univ_of_tendsto_ball {q : ℝ} (hq : 1 ≤ q)
    {p_seq : ℕ → Euclid3 → ℂ} {Dp_seq : ℕ → Euclid3 → Vec3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hgrad : ∀ n : ℕ, HasWeakGradScalarOn Set.univ (p_seq n) (Dp_seq n))
    (hp_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (p_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp p (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (p_seq n - p) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0))
    (hDp_ball : ∀ m : ℕ,
      (∀ n : ℕ, MemLp (Dp_seq n) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
      MemLp Dp (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (Dp_seq n - Dp) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0)) :
    HasWeakGradScalarOn Set.univ p Dp := fun k ↦
  hasComplexMultiIndexWeakDeriv_univ_of_tendsto_ball hq (unitMultiIndex k)
    (fun n ↦ hgrad n k) hp_ball
    (fun m ↦ ⟨fun n ↦ memLp_piLp_coord ((hDp_ball m).1 n) k,
      memLp_piLp_coord (hDp_ball m).2.1 k,
      tendsto_lpNorm_piLp_coord (hDp_ball m).1 (hDp_ball m).2.1 (hDp_ball m).2.2 k⟩)

private lemma tendsto_vec_coord_ball (T : ℝ) [Fact (0 < T)] {q : ℝ}
    {v_seq : ℕ → AddCircle T × Euclid3 → Vec3C} {v : AddCircle T × Euclid3 → Vec3C}
    (hv_s : ∀ n : ℕ, MemLp (v_seq n) (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hv : MemLp v (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hvt : Tendsto (fun n : ℕ ↦ lpNorm (v_seq n - v) (ENNReal.ofReal q) (torusSpaceMeasure T))
      atTop (𝓝 0)) (R : ℝ) (j : Fin 3) :
    Tendsto (fun n : ℕ ↦ lpNorm (fun z ↦ v_seq n z j - v z j) (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)))
      atTop (𝓝 0) := by
  have hc := tendsto_lpNorm_piLp_coord hv_s hv hvt j
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hc
  have hfin := ((memLp_piLp_coord (hv_s n) j).sub (memLp_piLp_coord hv j)).eLpNorm_lt_top.ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Limit passage for `HasWeakShiftedTimeDerivVec`** on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ under global $L^q$ convergence ($q \ge 1$). -/
theorem hasWeakShiftedTimeDerivVec_of_tendsto (T s : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q)
    {u_seq Wt_seq : ℕ → AddCircle T × Euclid3 → Vec3C}
    {u Wt : AddCircle T × Euclid3 → Vec3C}
    (htime : ∀ n : ℕ, HasWeakShiftedTimeDerivVec T s (u_seq n) (Wt_seq n))
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hu : MemLp u (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hu_tend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
      (torusSpaceMeasure T)) atTop (𝓝 0))
    (hWt_seq : ∀ n : ℕ, MemLp (Wt_seq n) (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hWt : MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hWt_tend : Tendsto (fun n : ℕ ↦ lpNorm (Wt_seq n - Wt) (ENNReal.ofReal q)
      (torusSpaceMeasure T)) atTop (𝓝 0)) :
    HasWeakShiftedTimeDerivVec T s u Wt := by
  refine ⟨hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hq),
    hWt.locallyIntegrable (ENNReal.one_le_ofReal.mpr hq), fun j φ hφ ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := hφ.2.2
  set S : Set (AddCircle T × Euclid3) := Set.univ ×ˢ Metric.ball (0 : Euclid3) R
  let ψ1 : AddCircle T × Euclid3 → ℂ := fun p ↦
    (Complex.I * (s : ℂ)) * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ) -
      (liftPeriodicSpaceTime T (timePartialSpaceTime φ) (timePartialSpaceTime_periodic hφ.2.1) p :
        ℂ)
  let ψ2 : AddCircle T × Euclid3 → ℂ := fun p ↦ (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ)
  have hψ2_c : Continuous ψ2 :=
    Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.2.1)
  have hψ1_c : Continuous ψ1 :=
    (continuous_const.mul hψ2_c).sub (Complex.continuous_ofReal.comp
      (continuous_liftPeriodicSpaceTime T hφ.timePartial.1.continuous hφ.timePartial.2.1))
  have hψ2_s (p : AddCircle T × Euclid3) (hp : R ≤ ‖p.2‖) : ψ2 p = 0 := by
    obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective p.1
    dsimp only [ψ2]
    rw [show p = ((τ : AddCircle T), p.2) from Prod.ext hτ.symm rfl, liftPeriodicSpaceTime_coe,
      hR τ p.2 hp, Complex.ofReal_zero]
  have hψ1_s (p : AddCircle T × Euclid3) (hp : R ≤ ‖p.2‖) : ψ1 p = 0 := by
    obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective p.1
    dsimp only [ψ1]
    rw [show p = ((τ : AddCircle T), p.2) from Prod.ext hτ.symm rfl, liftPeriodicSpaceTime_coe,
      liftPeriodicSpaceTime_coe, hR τ p.2 hp, timePartialSpaceTime_eq_zero_of_ge hR τ hp]
    simp
  have hL := tendsto_integral_mul_torusSpace_of_ball T hq
    (fun n ↦ (memLp_piLp_coord (hu_seq n) j).restrict S) ((memLp_piLp_coord hu j).restrict S)
    (tendsto_vec_coord_ball T hu_seq hu hu_tend R j) hψ1_c hψ1_s
  have hR' := tendsto_integral_mul_torusSpace_of_ball T hq
    (fun n ↦ (memLp_piLp_coord (hWt_seq n) j).restrict S) ((memLp_piLp_coord hWt j).restrict S)
    (tendsto_vec_coord_ball T hWt_seq hWt hWt_tend R j) hψ2_c hψ2_s
  exact tendsto_nhds_unique hL (hR'.congr fun n ↦ ((htime n).2.2 j φ hφ).symm)

private lemma tendsto_sum_pairings_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a_seq : Fin 3 → ℕ → α → ℂ} {a : Fin 3 → α → ℂ}
    (ha_int : ∀ (j : Fin 3) (n : ℕ), Integrable (a_seq j n) μ)
    (ha_lim_int : ∀ j : Fin 3, Integrable (a j) μ)
    (htend : ∀ j : Fin 3,
      Tendsto (fun n : ℕ ↦ ∫ z, a_seq j n z ∂μ) atTop (𝓝 (∫ z, a j z ∂μ))) :
    Tendsto (fun n : ℕ ↦ ∫ z, ∑ j : Fin 3, a_seq j n z ∂μ) atTop
      (𝓝 (∫ z, ∑ j : Fin 3, a j z ∂μ)) := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ ha_lim_int j]
  have hsum : Tendsto (fun n : ℕ ↦ ∑ j : Fin 3, ∫ z, a_seq j n z ∂μ) atTop
      (𝓝 (∑ j : Fin 3, ∫ z, a j z ∂μ)) := by
    simp only [Fin.sum_univ_three]
    exact ((htend 0).add (htend 1)).add (htend 2)
  refine hsum.congr fun n ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ ha_int j n]

private lemma integrable_loc_mul_cont_zero {T R : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → ℂ} (hu : LocallyIntegrable u (torusSpaceMeasure T))
    {ψ : AddCircle T × Euclid3 → ℂ} (hψ_c : Continuous ψ)
    (hψ_s : ∀ z : AddCircle T × Euclid3, R ≤ ‖z.2‖ → ψ z = 0) :
    Integrable (fun z ↦ u z * ψ z) (torusSpaceMeasure T) := by
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)) fun z hz ↦
        ⟨Set.mem_univ z.1, Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; by_contra hgt; push Not at hgt; exact hz (hψ_s z hgt.le))⟩
  simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hψ_c hcs

/-- **Limit passage for `IsDistributionalModifiedTimePeriodicOseen`**: global $L^q$ convergence
of $f_n \to f$ and $u_n \to u$ together with local $L^q(\mathbb{T}_{\mathcal{T}} \times B_R)$
convergence of $p_n \to p$ ($q \ge 1$) preserves distributional solutions of the modified
time-periodic Oseen system. -/
theorem isDistributionalModifiedTimePeriodicOseen_of_tendsto (T lam s : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 ≤ q)
    {f_seq u_seq : ℕ → AddCircle T × Euclid3 → Vec3C}
    {p_seq : ℕ → AddCircle T × Euclid3 → ℂ}
    {f u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hdist : ∀ n : ℕ, IsDistributionalModifiedTimePeriodicOseen T lam s (f_seq n) (u_seq n)
      (p_seq n))
    (hf_seq : ∀ n : ℕ, MemLp (f_seq n) (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hf : MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hf_tend : Tendsto (fun n : ℕ ↦ lpNorm (f_seq n - f) (ENNReal.ofReal q)
      (torusSpaceMeasure T)) atTop (𝓝 0))
    (hu_seq : ∀ n : ℕ, MemLp (u_seq n) (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hu : MemLp u (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hu_tend : Tendsto (fun n : ℕ ↦ lpNorm (u_seq n - u) (ENNReal.ofReal q)
      (torusSpaceMeasure T)) atTop (𝓝 0))
    (hp_loc : LocallyIntegrable p (torusSpaceMeasure T))
    (hp_ball : ∀ R : ℝ, 0 < R →
      let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
      (∀ n : ℕ, MemLp (p_seq n) (ENNReal.ofReal q) μR) ∧
      MemLp p (ENNReal.ofReal q) μR ∧
      Tendsto (fun n : ℕ ↦ lpNorm (p_seq n - p) (ENNReal.ofReal q) μR) atTop (𝓝 0)) :
    IsDistributionalModifiedTimePeriodicOseen T lam s f u p := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hu_loc := hu.locallyIntegrable hp1
  have hf_loc := hf.locallyIntegrable hp1
  refine ⟨hu_loc, hp_loc, hf_loc, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · obtain ⟨R, _, hR⟩ := hφ.2.2
    let ψ (k : Fin 3) (z : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) φ)
        (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) z : ℂ)
    have hψ_c (k : Fin 3) : Continuous (ψ k) :=
      Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T
        (hφ.spaceMultiPartial (unitMultiIndex k)).1.continuous
        (hφ.spaceMultiPartial (unitMultiIndex k)).2.1)
    have hψ_s (k : Fin 3) (z : AddCircle T × Euclid3) (hz : R + 1 ≤ ‖z.2‖) :
        ψ k z = 0 := by
      obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective z.1
      dsimp only [ψ]
      rw [show z = ((τ : AddCircle T), z.2) from Prod.ext hτ.symm rfl, liftPeriodicSpaceTime_coe,
        spaceMultiPartialSpaceTime_eq_zero_of_ge (unitMultiIndex k) hR τ hz, Complex.ofReal_zero]
    have hdiv_tend := tendsto_sum_pairings_fin3
      (a_seq := fun k n z ↦ u_seq n z k * ψ k z) (a := fun k z ↦ u z k * ψ k z)
      (fun k n ↦ integrable_loc_mul_cont_zero
        ((memLp_piLp_coord (hu_seq n) k).locallyIntegrable hp1) (hψ_c k) (hψ_s k))
      (fun k ↦ integrable_loc_mul_cont_zero ((memLp_piLp_coord hu k).locallyIntegrable hp1)
        (hψ_c k) (hψ_s k))
      (fun k ↦ tendsto_integral_mul_torusSpace_of_ball T hq
        (fun n ↦ (memLp_piLp_coord (hu_seq n) k).restrict _)
        ((memLp_piLp_coord hu k).restrict _) (tendsto_vec_coord_ball T hu_seq hu hu_tend (R + 1) k)
        (hψ_c k) (hψ_s k))
    exact tendsto_nhds_unique (hdiv_tend.congr fun n ↦ (hdist n).2.2.2.1 φ hφ)
      tendsto_const_nhds
  · choose Rj hRj_pos hRj using fun j : Fin 3 ↦ (hΦ j).2.2
    set R0 : ℝ := max (Rj 0) (max (Rj 1) (Rj 2))
    set R : ℝ := R0 + 1
    have hRpos : 0 < R := by
      linarith [lt_of_lt_of_le (hRj_pos 0) (le_max_left _ (max (Rj 1) (Rj 2)))]
    have hRj_le (j : Fin 3) : Rj j ≤ R0 := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hΦ_zero (j : Fin 3) (t : ℝ) (x : Euclid3) (hx : R0 ≤ ‖x‖) : Φ (t, x) j = 0 :=
      hRj j t x ((hRj_le j).trans hx)
    let ψt (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
    let ψu (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (Complex.I * (s : ℂ)) * ψt j q -
        (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
          (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ) -
        (∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
          (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
          (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)) +
        (lam : ℂ) * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex 0)
          (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)
    let ψp (q : AddCircle T × Euclid3) : ℂ :=
      ∑ k : Fin 3, (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k)
        (fun r ↦ Φ r k)) (spaceMultiPartialSpaceTime_periodic _ (hΦ k).2.1) q : ℂ)
    have hψt_c (j : Fin 3) : Continuous (ψt j) :=
      Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T (hΦ j).1.continuous
        (hΦ j).2.1)
    have hψu_c (j : Fin 3) : Continuous (ψu j) :=
      (((continuous_const.mul (hψt_c j)).sub (Complex.continuous_ofReal.comp
        (continuous_liftPeriodicSpaceTime T (hΦ j).timePartial.1.continuous
          (hΦ j).timePartial.2.1))).sub (continuous_finsetSum Finset.univ fun k _ ↦
        Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T
          ((hΦ j).spaceMultiPartial _).1.continuous ((hΦ j).spaceMultiPartial _).2.1))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T
          ((hΦ j).spaceMultiPartial _).1.continuous ((hΦ j).spaceMultiPartial _).2.1)))
    have hψp_c : Continuous ψp :=
      continuous_finsetSum Finset.univ fun k _ ↦ Complex.continuous_ofReal.comp
        (continuous_liftPeriodicSpaceTime T ((hΦ k).spaceMultiPartial _).1.continuous
          ((hΦ k).spaceMultiPartial _).2.1)
    have hψt_s (j : Fin 3) (z : AddCircle T × Euclid3) (hz : R ≤ ‖z.2‖) : ψt j z = 0 := by
      obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective z.1
      dsimp only [ψt]
      rw [show z = ((τ : AddCircle T), z.2) from Prod.ext hτ.symm rfl, liftPeriodicSpaceTime_coe,
        hΦ_zero j τ z.2 (by linarith), Complex.ofReal_zero]
    have hψu_s (j : Fin 3) (z : AddCircle T × Euclid3) (hz : R ≤ ‖z.2‖) : ψu j z = 0 := by
      obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective z.1
      have h0 := hψt_s j z hz
      have hdt : (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
          (timePartialSpaceTime_periodic (hΦ j).2.1) z : ℂ) = 0 := by
        rw [show z = ((τ : AddCircle T), z.2) from Prod.ext hτ.symm rfl,
          liftPeriodicSpaceTime_coe,
          timePartialSpaceTime_eq_zero_of_ge (hΦ_zero j) τ (by linarith), Complex.ofReal_zero]
      have hsp (α : Fin 3 → ℕ) : (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α
          (fun r ↦ Φ r j)) (spaceMultiPartialSpaceTime_periodic α (hΦ j).2.1) z : ℂ) =
          0 := by
        rw [show z = ((τ : AddCircle T), z.2) from Prod.ext hτ.symm rfl,
          liftPeriodicSpaceTime_coe,
          spaceMultiPartialSpaceTime_eq_zero_of_ge α (hΦ_zero j) τ hz, Complex.ofReal_zero]
      dsimp only [ψu]
      rw [h0, hdt, hsp (unitMultiIndex 0)]
      simp [hsp]
    have hψp_s (z : AddCircle T × Euclid3) (hz : R ≤ ‖z.2‖) : ψp z = 0 := by
      obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective z.1
      dsimp only [ψp]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [show z = ((τ : AddCircle T), z.2) from Prod.ext hτ.symm rfl, liftPeriodicSpaceTime_coe,
        spaceMultiPartialSpaceTime_eq_zero_of_ge (unitMultiIndex k) (hΦ_zero k) τ hz,
        Complex.ofReal_zero]
    have hu_sum_tend := tendsto_sum_pairings_fin3
      (a_seq := fun j n z ↦ u_seq n z j * ψu j z) (a := fun j z ↦ u z j * ψu j z)
      (fun j n ↦ integrable_loc_mul_cont_zero
        ((memLp_piLp_coord (hu_seq n) j).locallyIntegrable hp1) (hψu_c j) (hψu_s j))
      (fun j ↦ integrable_loc_mul_cont_zero ((memLp_piLp_coord hu j).locallyIntegrable hp1)
        (hψu_c j) (hψu_s j))
      (fun j ↦ tendsto_integral_mul_torusSpace_of_ball T hq
        (fun n ↦ (memLp_piLp_coord (hu_seq n) j).restrict _)
        ((memLp_piLp_coord hu j).restrict _)
        (tendsto_vec_coord_ball T hu_seq hu hu_tend R j) (hψu_c j) (hψu_s j))
    have hp_tend := tendsto_integral_mul_torusSpace_of_ball T hq
      (hp_ball R hRpos).1 (hp_ball R hRpos).2.1 (hp_ball R hRpos).2.2 hψp_c hψp_s
    have hf_sum_tend := tendsto_sum_pairings_fin3
      (a_seq := fun j n z ↦ f_seq n z j * ψt j z) (a := fun j z ↦ f z j * ψt j z)
      (fun j n ↦ integrable_loc_mul_cont_zero
        ((memLp_piLp_coord (hf_seq n) j).locallyIntegrable hp1) (hψt_c j) (hψt_s j))
      (fun j ↦ integrable_loc_mul_cont_zero ((memLp_piLp_coord hf j).locallyIntegrable hp1)
        (hψt_c j) (hψt_s j))
      (fun j ↦ tendsto_integral_mul_torusSpace_of_ball T hq
        (fun n ↦ (memLp_piLp_coord (hf_seq n) j).restrict _)
        ((memLp_piLp_coord hf j).restrict _) (tendsto_vec_coord_ball T hf_seq hf hf_tend R j)
        (hψt_c j) (hψt_s j))
    have hL_tend : Tendsto (fun n : ℕ ↦
        ∫ z, ((∑ j : Fin 3, u_seq n z j * ψu j z) - p_seq n z * ψp z)
          ∂(torusSpaceMeasure T))
        atTop (𝓝 (∫ z, ((∑ j : Fin 3, u z j * ψu j z) - p z * ψp z)
          ∂(torusSpaceMeasure T))) := by
      have hsub := hu_sum_tend.sub hp_tend
      have hint_u_lim : Integrable (fun z ↦ ∑ j : Fin 3, u z j * ψu j z)
          (torusSpaceMeasure T) :=
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_loc_mul_cont_zero ((memLp_piLp_coord hu j).locallyIntegrable hp1)
            (hψu_c j) (hψu_s j)
      have hint_p_lim : Integrable (fun z ↦ p z * ψp z) (torusSpaceMeasure T) :=
        integrable_loc_mul_cont_zero hp_loc hψp_c hψp_s
      rw [← integral_sub hint_u_lim hint_p_lim] at hsub
      refine hsub.congr fun n ↦ ?_
      have hint_un : Integrable (fun z ↦ ∑ j : Fin 3, u_seq n z j * ψu j z)
          (torusSpaceMeasure T) :=
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_loc_mul_cont_zero ((memLp_piLp_coord (hu_seq n) j).locallyIntegrable hp1)
            (hψu_c j) (hψu_s j)
      have hint_pn : Integrable (fun z ↦ p_seq n z * ψp z) (torusSpaceMeasure T) :=
        integrable_loc_mul_cont_zero (hdist n).2.1 hψp_c hψp_s
      rw [integral_sub hint_un hint_pn]
    exact tendsto_nhds_unique hL_tend (hf_sum_tend.congr fun n ↦ ((hdist n).2.2.2.2 Φ hΦ).symm)

end DistributionalLimitPassage

end TauCeti.PDE
