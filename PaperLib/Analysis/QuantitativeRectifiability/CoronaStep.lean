/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.SawtoothEstimate
public import PaperLib.Analysis.QuantitativeRectifiability.RieszConvexMonotone
public import PaperLib.Analysis.QuantitativeRectifiability.CoronaGluing

/-!
# Corona Single-Step Geometry, Scale Jump Potential, and Escape Partition

This module supplies the single-step building blocks for the layered Corona decomposition in
`CoronaDecomp`:

1. Wide-shell monotonicity and `(20 / 19)`-rescaling (`wideShellEnergy_scale2019_le`), Christ
   cube child cardinality bound (`card_rieszChildren_le`), interior descendant propagation, and the
   Tonelli cutoff radius selection (`exists_good_cutoff_radius`).
2. Slab predicate (`HasSlabAt`), ancestor-to-descendant and parent-to-child slab inheritance, and
   the Borel-measurable scale-only jump amplitude `scaleJumpAmp` (`Φ_k(z)`).
3. Construction of the `FlatTree` stopping-time tree at a flat-good cube, normal snap-back
   `‖ν_q - ν₀‖ ≤ α / 2`, classification of stopping cubes into
   `Stop_ws ∪ Stop_nf ∪ Stop_2`, non-flat jump drop on `B_bad(Q)`, and fixed-scale
   drop-ball overlap (`33^(n+1)`).
4. Bounded-branching escape partition (`buildEscapePartition`) at a non-flat good-energy cube
   via Theorem 3 (`escape_to_flat_of_wideShellEnergy`).
-/

open MeasureTheory Filter Topology Set Metric
open PaperLib.MeasureTheory (wideShellSet_mono)
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

@[expose] public section

variable {n : ℕ}

section WideShellAndCutoff

/-- Shifting a wide shell from radius `(20 / 19) * r` to radius `r` embeds into level `L + 1`. -/
lemma wideShellSet_scale2019_subset {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r) (L M : ℕ) :
    wideShellSet E x ((20 / 19 : ℝ) * r) L M ⊆ wideShellSet E x r (L + 1) M := by
  intro z hz
  rw [mem_wideShellSet_iff] at hz ⊢
  refine ⟨Metric.ball_subset_ball ?_ hz.1, ?_⟩
  · rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) L]
  · nlinarith [tenScale_pos M]

/-- Monotonicity of `wideShellEnergy` in `(L, M)` under finite outer lintegral. -/
lemma wideShellEnergy_mono_of_lt_top {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {L₁ L₂ M₁ M₂ : ℕ} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂)
    (hfin : ∫⁻ z in wideShellSet E x r L₂ M₂,
      ENNReal.ofReal (Metric.infDist z E *
        ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) :
    wideShellEnergy n E x r L₁ M₁ ≤ wideShellEnergy n E x r L₂ M₂ := by
  change r ^ (-(n : ℝ)) * _ ≤ r ^ (-(n : ℝ)) * _
  refine mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hfin.ne (lintegral_mono_set (wideShellSet_mono hr hL hM)))
    (Real.rpow_nonneg hr.le _)

/-- Wide-shell energy at `(20 / 19) * r` and `(L, M)` is bounded by radius `r`, `(L + 1, M)`. -/
lemma wideShellEnergy_scale2019_le {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r) (L M : ℕ)
    (hfin : ∫⁻ z in wideShellSet E x r (L + 1) M,
      ENNReal.ofReal (Metric.infDist z E *
        ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) :
    wideShellEnergy n E x ((20 / 19 : ℝ) * r) L M ≤ wideShellEnergy n E x r (L + 1) M := by
  change ((20 / 19 : ℝ) * r) ^ (-(n : ℝ)) * _ ≤ r ^ (-(n : ℝ)) * _
  have hrpow : ((20 / 19 : ℝ) * r) ^ (-(n : ℝ)) ≤ r ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n))
  have hint :
      (∫⁻ z in wideShellSet E x ((20 / 19 : ℝ) * r) L M,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume).toReal ≤
      (∫⁻ z in wideShellSet E x r (L + 1) M,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume).toReal :=
    ENNReal.toReal_mono hfin.ne (lintegral_mono_set (wideShellSet_scale2019_subset hr L M))
  exact mul_le_mul hrpow hint ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)

/-- Finiteness of the wide-shell Riesz gradient lintegral from the global `C_Riesz` bound. -/
lemma lintegral_wideShellSet_lt_top_of_rieszBound {C C_Riesz : ℝ} (hn : 1 ≤ n)
    (hC_Riesz : 0 < C_Riesz) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) (L M : ℕ) :
    ∫⁻ z in wideShellSet E x r L M,
      ENNReal.ofReal (Metric.infDist z E *
        ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤ := by
  have hsub : wideShellSet E x r L M ⊆ Metric.ball x (20 * (10 : ℝ) ^ L * r) ∩ Eᶜ := by
    intro z hz
    rw [mem_wideShellSet_iff] at hz
    refine ⟨hz.1, fun hzE ↦ ?_⟩
    have hpos : 0 < tenScale M * r := mul_pos (tenScale_pos M) hr
    linarith [Metric.infDist_zero_of_mem hzE, hz.2]
  have hcar := carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz hx
    (show 0 < 20 * (10 : ℝ) ^ L * r by positivity)
  exact (lintegral_mono_set hsub).trans_lt (hcar.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-- Every cube in a `NetHierarchy` has at most `21 ^ (n + 1)` children. -/
lemma card_rieszChildren_le {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (H.children k x).card ≤ 21 ^ (n + 1) := by
  have hδ : 0 < tenScale (k + 1) := tenScale_pos (k + 1)
  have hR : 0 < 10 * tenScale (k + 1) := by positivity
  have hsub : (↑(H.children k x) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.closedBall x (10 * tenScale (k + 1)) := by
    intro y hy
    rw [Finset.mem_coe, H.mem_children_iff] at hy
    rw [Metric.mem_closedBall, ← hy.2]
    have hlt := H.parent_dist_lt k y hy.1
    have hsc : tenScale k = 10 * tenScale (k + 1) := by
      rw [tenScale_succ]; ring
    linarith
  have hsep : ∀ a ∈ H.children k x, ∀ b ∈ H.children k x, a ≠ b →
      tenScale (k + 1) ≤ dist a b := fun a ha b hb hab ↦
    H.separated (k + 1) a (H.mem_children_iff.mp ha).1 b (H.mem_children_iff.mp hb).1 hab
  have hcard := card_le_of_separated_subset_closedBall hR hδ hsub hsep
  have hrat : (2 * (10 * tenScale (k + 1)) + tenScale (k + 1)) / tenScale (k + 1) =
      (21 : ℝ) := by field_simp [hδ.ne']; ring
  rw [hrat] at hcard
  exact_mod_cast hcard

/-- Distance from a net point `q` to `H.ancUp j k q` is at most `(10 / 9) * 10^{-j}`. -/
lemma dist_ancUp_le {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) {j k : ℕ} (hjk : j ≤ k) {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq : q ∈ H.net k) :
    dist q (H.ancUp j k q) ≤ (10 / 9 : ℝ) * tenScale j := by
  change dist q (H.ancestor j (k - j) q) ≤ (10 / 9 : ℝ) * tenScale j
  refine H.dist_ancestor_le_ten_ninths j (k - j) ?_
  rwa [Nat.add_sub_of_le hjk]

/-- Strict descendants of an interior cube (`‖x₀‖ < R₀ - 20 * 10^{-k₀}`) stay interior
at their own scale, and their `15 * 10^{-k}` ball stays in `ball 0 R₀`. -/
lemma interior_descendant_prop {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) {R₀ : ℝ} {k₀ k : ℕ} {x₀ q : EuclideanSpace ℝ (Fin (n + 1))}
    (hgt : k₀ < k) (hq : q ∈ H.net k) (hanc : H.ancUp k₀ k q = x₀)
    (hint : ‖x₀‖ < R₀ - 20 * tenScale k₀) :
    ‖q‖ < R₀ - 20 * tenScale k ∧
      Metric.closedBall q (15 * tenScale k) ⊆ Metric.ball 0 R₀ ∧
      H.cube k q ⊆ Metric.ball 0 R₀ := by
  have hd : dist q x₀ ≤ (10 / 9 : ℝ) * tenScale k₀ := by
    rw [← hanc]; exact dist_ancUp_le H hgt.le hq
  have hsc : tenScale k ≤ tenScale k₀ / 10 := by
    rw [← tenScale_succ]; exact dyadicScale_antitone hgt
  have htri : ‖q‖ ≤ ‖x₀‖ + dist q x₀ := by
    simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' q x₀
  have hq_int : ‖q‖ < R₀ - 20 * tenScale k := by
    linarith [tenScale_pos k₀, tenScale_pos k]
  refine ⟨hq_int, fun z hz ↦ Metric.mem_ball.mpr ?_, fun z hz ↦ Metric.mem_ball.mpr ?_⟩
  · rw [dist_zero_right]
    have hzq : dist z q ≤ 15 * tenScale k := Metric.mem_closedBall.mp hz
    have htz : ‖z‖ ≤ ‖q‖ + dist z q := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z q
    linarith [tenScale_pos k]
  · rw [dist_zero_right]
    have hzq : dist z q ≤ (10 / 9 : ℝ) * tenScale k :=
      Metric.mem_closedBall.mp (H.cube_subset_closedBall k q hz)
    have htz : ‖z‖ ≤ ‖q‖ + dist z q := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z q
    linarith [tenScale_pos k]

/-- Lower Hausdorff measure bound for a Christ cube in `K = E ∩ closedBall 0 4`. -/
lemma cube_measure_lower {C : ℝ} {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hE : IsADRegularSetWith n C E)
    (hK : K = E ∩ Metric.closedBall 0 4) (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) (hx3 : ‖x‖ ≤ 3) :
    ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * tenScale k) ^ n) ≤ μH[n] (H.cube k x) := by
  have hC : 0 < C := hE.pos_constant
  have hsc : tenScale k ≤ 1 := by
    simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
  have hball_sub : E ∩ Metric.ball x ((1 / 3 : ℝ) * tenScale k) ⊆ H.cube k x := by
    intro z ⟨hzE, hzB⟩
    have hzK : z ∈ K := by
      rw [hK]
      refine ⟨hzE, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_zero_right]
      have hdz : dist z x < (1 / 3 : ℝ) * tenScale k := Metric.mem_ball.mp hzB
      have htri : ‖z‖ ≤ ‖x‖ + dist z x := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x
      linarith
    have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
    exact H.inter_ball_subset_cube hKcl k hx
      ⟨hzK, Metric.ball_subset_ball (by linarith [tenScale_pos k]) hzB⟩
  have hxE : x ∈ E := (hK ▸ H.subset k hx).1
  have hr_pos : 0 < (1 / 3 : ℝ) * tenScale k := by have := tenScale_pos k; positivity
  have hr_diam : ENNReal.ofReal ((1 / 3 : ℝ) * tenScale k) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
  exact (hE.lower_bound hxE hr_pos hr_diam).trans (measure_mono hball_sub)

/-- Upper Hausdorff measure bound for a Christ cube in `K = E ∩ closedBall 0 4`. -/
lemma cube_measure_upper {C : ℝ} {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hE : IsADRegularSetWith n C E)
    (hK : K = E ∩ Metric.closedBall 0 4) (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) :
    μH[n] (H.cube k x) ≤ ENNReal.ofReal (C * (2 * tenScale k) ^ n) := by
  have hxE : x ∈ E := (hK ▸ H.subset k hx).1
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsub : H.cube k x ⊆ E ∩ Metric.ball x (2 * tenScale k) := fun z hz ↦
    ⟨(hK ▸ H.cube_subset_K hKcl k x hz).1, H.cube_subset_ball k x hz⟩
  have hsc : tenScale k ≤ 1 := by
    simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
  have hr_pos : 0 < 2 * tenScale k := by have := tenScale_pos k; positivity
  have hr_diam : ENNReal.ofReal (2 * tenScale k) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
  exact (measure_mono hsub).trans (hE.upper_bound hxE hr_pos hr_diam)

private lemma lintegral_swap_of_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (_hμ : IsFiniteMeasure μ) (_hν : IsFiniteMeasure ν)
    {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  lintegral_lintegral_swap hf

private lemma measurable_lintegral_prod_right_of_fin {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β) (_hν : IsFiniteMeasure ν)
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x ↦ ∫⁻ y, f (x, y) ∂ν :=
  hf.lintegral_prod_right'

/-- Tonelli selection of a cutoff radius `R₀ ∈ [2, 5 / 2]` whose multiscale boundary annuli
around `∂B(0, R₀)` have total `μH[n]`-measure at most `100 * 10^{-k_init} * μE(B₃)`. -/
lemma exists_good_cutoff_radius {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E) (k_init : ℕ) :
    ∃ R₀ ∈ Set.Icc (2 : ℝ) (5 / 2),
      let B₃ : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.closedBall 0 3
      ∑' m : ℕ, μH[n] {z ∈ B₃ | |‖z‖ - R₀| ≤ 22 * tenScale (k_init + m)} ≤
        ENNReal.ofReal (100 * tenScale k_init) * μH[n] B₃ := by
  set B₃ : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.closedBall 0 3
  set μE : Measure (EuclideanSpace ℝ (Fin (n + 1))) := μH[n].restrict B₃
  have hB₃_meas : MeasurableSet B₃ :=
    hE.isClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hB₃_lt_top : μH[n] B₃ < ⊤ := by
    have hsub : B₃ ⊆ Metric.ball 0 4 := fun z hz ↦
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) (by norm_num))
    have hle := (hE.hasUpperGrowth_restrict hn).2 0 4 (by norm_num)
    have h1 : μH[n] B₃ = (μH[n].restrict E) B₃ := by
      rw [Measure.restrict_apply hB₃_meas, inter_eq_left.mpr inter_subset_left]
    rw [h1]
    exact (measure_mono hsub).trans_lt (hle.trans_lt ENNReal.ofReal_lt_top)
  have hB₃_pos : 0 < μH[n] B₃ := by
    have hsub : E ∩ Metric.ball 0 2 ⊆ B₃ := fun z ⟨hzE, hzB⟩ ↦
      ⟨hzE, Metric.mem_closedBall.mpr (le_of_lt ((Metric.mem_ball.mp hzB).trans (by norm_num)))⟩
    have hge := hE.lower_bound h0E (by norm_num : (0 : ℝ) < 2) hdiam
    have hC := hE.pos_constant
    exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hge.trans (measure_mono hsub))
  have hfin_μE : IsFiniteMeasure μE :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB₃_lt_top⟩
  set I : Set ℝ := Set.Icc (2 : ℝ) (5 / 2)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume I = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Icc]; norm_num
  have hfin_I : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ, hI_vol]; exact ENNReal.ofReal_lt_top⟩
  let S : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin (n + 1))) := fun m ↦
    {p | |‖p.2‖ - p.1| ≤ 22 * tenScale (k_init + m)}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦
    measurableSet_le ((continuous_norm.comp continuous_snd).sub continuous_fst).abs.measurable
      measurable_const
  let f : ℝ → ℝ≥0∞ := fun R₀ ↦
    ∑' m : ℕ, μH[n] {z ∈ B₃ | |‖z‖ - R₀| ≤ 22 * tenScale (k_init + m)}
  have hf_eq : ∀ R₀ : ℝ,
      f R₀ = ∑' m : ℕ, ∫⁻ z, (S m).indicator 1 (R₀, z) ∂μE := by
    intro R₀
    refine tsum_congr fun m ↦ ?_
    have hset_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin (n + 1)) |
        |‖z‖ - R₀| ≤ 22 * tenScale (k_init + m)} :=
      measurableSet_le (continuous_norm.sub continuous_const).abs.measurable measurable_const
    have hind : (fun z ↦ (S m).indicator
        (1 : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞) (R₀, z)) =
        {z | |‖z‖ - R₀| ≤ 22 * tenScale (k_init + m)}.indicator 1 := by
      ext z; by_cases h : |‖z‖ - R₀| ≤ 22 * tenScale (k_init + m) <;> simp [S, h]
    rw [hind, lintegral_indicator_one hset_meas, Measure.restrict_apply hset_meas, inter_comm]
    rfl
  have htonelli : ∫⁻ R₀ in I, f R₀ ∂volume ≤
      ENNReal.ofReal ((440 / 9 : ℝ) * tenScale k_init) * μH[n] B₃ := by
    have heq_f : (fun R₀ ↦ f R₀) =
        fun R₀ ↦ ∑' m : ℕ, ∫⁻ z, (S m).indicator 1 (R₀, z) ∂μE := funext hf_eq
    have hmeas_prod : ∀ m, Measurable (fun R₀ ↦ ∫⁻ z,
        (S m).indicator (1 : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞) (R₀, z) ∂μE) :=
      fun m ↦
        measurable_lintegral_prod_right_of_fin μE hfin_μE (measurable_const.indicator (hS_meas m))
    rw [heq_f, lintegral_tsum fun m ↦ (hmeas_prod m).aemeasurable]
    have hswap : ∀ m : ℕ,
        ∫⁻ R₀ in I, (∫⁻ z, (S m).indicator 1 (R₀, z) ∂μE) ∂volume ≤
          ENNReal.ofReal (44 * tenScale (k_init + m)) * μH[n] B₃ := fun m ↦ by
      have hmeas_ind : Measurable ((S m).indicator
          (1 : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞)) :=
        measurable_const.indicator (hS_meas m)
      rw [lintegral_swap_of_fin (volume.restrict I) μE hfin_I hfin_μE hmeas_ind.aemeasurable]
      have hinner : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
          ∫⁻ R₀ in I, (S m).indicator 1 (R₀, z) ∂volume ≤
            ENNReal.ofReal (44 * tenScale (k_init + m)) := fun z ↦ by
        set r := 22 * tenScale (k_init + m)
        have hslice : {R₀ : ℝ | |‖z‖ - R₀| ≤ r} =
            Set.Icc (‖z‖ - r) (‖z‖ + r) := by
          ext R₀; simp only [Set.mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
          constructor <;> intro h <;> constructor <;> linarith
        have hind : (fun R₀ ↦ (S m).indicator
            (1 : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞) (R₀, z)) =
            (Set.Icc (‖z‖ - r) (‖z‖ + r)).indicator 1 := by
          ext R₀
          have hiff : (R₀, z) ∈ S m ↔ R₀ ∈ Set.Icc (‖z‖ - r) (‖z‖ + r) := by
            rw [← hslice]; rfl
          by_cases h : (R₀, z) ∈ S m
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
        rw [hind, lintegral_indicator_one measurableSet_Icc,
          Measure.restrict_apply measurableSet_Icc]
        calc volume (Set.Icc (‖z‖ - r) (‖z‖ + r) ∩ I)
            ≤ volume (Set.Icc (‖z‖ - r) (‖z‖ + r)) := measure_mono inter_subset_left
          _ = ENNReal.ofReal (44 * tenScale (k_init + m)) := by
              rw [Real.volume_Icc]; congr 1; dsimp only [r]; ring
      calc ∫⁻ z, (∫⁻ R₀ in I, (S m).indicator 1 (R₀, z) ∂volume) ∂μE
          ≤ ∫⁻ _z, ENNReal.ofReal (44 * tenScale (k_init + m)) ∂μE :=
            lintegral_mono hinner
        _ = ENNReal.ofReal (44 * tenScale (k_init + m)) * μH[n] B₃ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
    calc ∑' m : ℕ, ∫⁻ R₀ in I, (∫⁻ z, (S m).indicator 1 (R₀, z) ∂μE) ∂volume
        ≤ ∑' m : ℕ, ENNReal.ofReal (44 * tenScale (k_init + m)) * μH[n] B₃ :=
          tsum_le_tsum hswap
      _ = (∑' m : ℕ, ENNReal.ofReal (44 * tenScale (k_init + m))) * μH[n] B₃ := by
          rw [ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal ((440 / 9 : ℝ) * tenScale k_init) * μH[n] B₃ := by
          congr 1
          have hterm : ∀ m : ℕ, ENNReal.ofReal (44 * tenScale (k_init + m)) =
              ENNReal.ofReal (44 * tenScale k_init) * (ENNReal.ofReal (1 / 10 : ℝ)) ^ m :=
            fun m ↦ by
              rw [dyadicScale_add, dyadicScale_eq_pow m, ← mul_assoc,
                ENNReal.ofReal_mul (by have := tenScale_pos k_init; positivity),
                ENNReal.ofReal_pow (by norm_num)]
          simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hsub1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 10 : ℝ) =
              ENNReal.ofReal (9 / 10 : ℝ) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
          rw [hsub1, ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ← ENNReal.ofReal_mul (by have := tenScale_pos k_init; positivity)]
          congr 1; ring
  by_contra hall
  dsimp only at hall
  push Not at hall
  have hlow : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (100 * tenScale k_init) * μH[n] B₃) ≤
      ∫⁻ R₀ in I, f R₀ ∂volume := by
    calc ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (100 * tenScale k_init) * μH[n] B₃)
        = ∫⁻ _R₀ in I, ENNReal.ofReal (100 * tenScale k_init) * μH[n] B₃ ∂volume := by
          rw [setLIntegral_const, hI_vol, mul_comm]
      _ ≤ ∫⁻ R₀ in I, f R₀ ∂volume :=
          setLIntegral_mono' hI_meas fun R₀ hR₀ ↦ (hall R₀ hR₀).le
  have hle : μH[n] B₃ * ENNReal.ofReal (50 * tenScale k_init) ≤
      μH[n] B₃ * ENNReal.ofReal ((440 / 9 : ℝ) * tenScale k_init) := by
    have h50 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (100 * tenScale k_init) =
        ENNReal.ofReal (50 * tenScale k_init) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [← mul_assoc, h50] at hlow
    simpa [mul_comm] using hlow.trans htonelli
  have hcancel : ENNReal.ofReal (50 * tenScale k_init) ≤
      ENNReal.ofReal ((440 / 9 : ℝ) * tenScale k_init) :=
    (ENNReal.mul_le_mul_iff_right hB₃_pos.ne' hB₃_lt_top.ne).mp hle
  have hreal : 50 * tenScale k_init ≤ (440 / 9 : ℝ) * tenScale k_init :=
    (ENNReal.ofReal_le_ofReal_iff (by have := tenScale_pos k_init; positivity)).mp hcancel
  linarith [tenScale_pos k_init]

end WideShellAndCutoff

section SlabAndScaleJump

/-- Local slab condition at `(x, r)` with width `10 * ε_slab * r` on `closedBall x (81 * r)`. -/
def HasSlabAt (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r ε_slab : ℝ) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 ∧
    ∀ y ∈ E ∩ Metric.closedBall x (81 * r), |⟪y - x, ν⟫| ≤ 10 * ε_slab * r

@[simp] lemma hasSlabAt_empty (x : EuclideanSpace ℝ (Fin (n + 1))) (r ε_slab : ℝ) :
    HasSlabAt (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) x r ε_slab := by
  refine ⟨EuclideanSpace.single 0 1, ?_, fun y hy ↦ (hy.1).elim⟩
  simp

/-- A one-level-deeper Christ cube `(k + m + 1, y)` near a flat point `z ∈ E` at scale
`12 * tenScale (k + m)` inherits both bilateral flatness at `10 * r_y` and `HasSlabAt` at
`r_y`. -/
lemma flatAndSlab_of_ancestor_flat {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ E)
    {s r ε_flat ε₂ ε_slab : ℝ} (hr : 0 < r) (hs : s = 10 * r) (hε₂ : ε₂ ≤ 1)
    (hflat_le₁ : ε_flat ≤ ε_slab / 24) (hflat_le₂ : ε_flat ≤ ε₂ / 120)
    (hdist : dist y z ≤ (10 / 9 : ℝ) * r) (hflat : IsBilateralFlatWith E z (12 * s) ε_flat) :
    IsBilateralFlatWith E y (10 * r) ε₂ ∧ HasSlabAt E y r ε_slab := by
  obtain ⟨hεf_nn, p₀, ν, hν, _, h1, h2⟩ := hflat
  have h12s : 12 * s = 120 * r := by rw [hs]; ring
  rw [h12s] at h1 h2
  have hsub81 : Metric.closedBall y (81 * r) ⊆ Metric.closedBall z (120 * r) := fun w hw ↦
    Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hw, dist_triangle w y z])
  have hsub10 : Metric.closedBall y (10 * r) ⊆ Metric.closedBall z (120 * r) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub81
  have hy_in : |⟪y - p₀, ν⟫| ≤ ε_flat * (120 * r) :=
    h1 y ⟨hy, Metric.mem_closedBall.mpr (by linarith)⟩
  have hslab : HasSlabAt E y r ε_slab := by
    refine ⟨ν, hν, fun w ⟨hwE, hwB⟩ ↦ ?_⟩
    have hw_in : |⟪w - p₀, ν⟫| ≤ ε_flat * (120 * r) := h1 w ⟨hwE, hsub81 hwB⟩
    have heq : ⟪w - y, ν⟫ = ⟪w - p₀, ν⟫ - ⟪y - p₀, ν⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [heq]
    have habs := abs_sub ⟪w - p₀, ν⟫ ⟪y - p₀, ν⟫
    nlinarith
  have hflat_y : IsBilateralFlatWith E y (10 * r) ε₂ := by
    let p₁ : EuclideanSpace ℝ (Fin (n + 1)) := y - ⟪y - p₀, ν⟫ • ν
    have hp₁_dist : dist p₁ y ≤ (10 * r) / 2 := by
      rw [dist_eq_norm, show p₁ - y = -(⟪y - p₀, ν⟫ • ν) by dsimp only [p₁]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, hν, mul_one]
      nlinarith
    have hinner_eq : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
        ⟪w - p₁, ν⟫ = ⟪w - p₀, ν⟫ := fun w ↦ by
      have hsub : w - p₁ = (w - p₀) - (y - p₀) + ⟪y - p₀, ν⟫ • ν := by dsimp only [p₁]; abel
      rw [hsub, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν]
      ring
    refine ⟨by linarith, p₁, ν, hν, hp₁_dist, fun w ⟨hwE, hwB⟩ ↦ ?_,
      fun u huB hup ↦ ?_⟩
    · rw [hinner_eq]; exact (h1 w ⟨hwE, hsub10 hwB⟩).trans (by nlinarith)
    · rw [hinner_eq] at hup
      obtain ⟨w, hwE, hwd⟩ := h2 u (hsub10 huB) hup
      exact ⟨w, hwE, hwd.trans (by nlinarith)⟩
  exact ⟨hflat_y, hslab⟩

/-- Angle alignment between a bilateral flatness normal at `(q, 10 * r)` and a slab normal `ν_q`
at `(q, r)`. -/
lemma flat_normal_close_of_slab {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {q ν_q : EuclideanSpace ℝ (Fin (n + 1))} {r ε₂ ε_slab : ℝ}
    (hr : 0 < r) (hε₂_nn : 0 ≤ ε₂) (hε₂_slab : 20 * ε₂ ≤ ε_slab) (hε_slab_le : ε_slab ≤ 1)
    (hν_q : ‖ν_q‖ = 1)
    (hslab : ∀ y ∈ E ∩ Metric.closedBall q (81 * r), |⟪y - q, ν_q⟫| ≤ 10 * ε_slab * r)
    (hflat : IsBilateralFlatWith E q (10 * r) ε₂) :
    ∃ p ν : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ν‖ = 1 ∧ ‖ν - ν_q‖ ≤ 8 * ε_slab ∧
      (∀ y ∈ E ∩ Metric.closedBall q (10 * r), |⟪y - p, ν⟫| ≤ ε₂ * (10 * r)) := by
  obtain ⟨_, p₀, ν_raw, hν_raw, hp₀, h1, h2⟩ := hflat
  set ν : EuclideanSpace ℝ (Fin (n + 1)) := if 0 ≤ ⟪ν_raw, ν_q⟫ then ν_raw else -ν_raw
  have hν : ‖ν‖ = 1 := by dsimp only [ν]; split_ifs <;> simp [hν_raw]
  have hinner_nn : 0 ≤ ⟪ν, ν_q⟫ := by
    dsimp only [ν]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith
  have h1_ν : ∀ y ∈ E ∩ Metric.closedBall q (10 * r), |⟪y - p₀, ν⟫| ≤ ε₂ * (10 * r) := by
    intro y hy
    have h1y := h1 y hy
    dsimp only [ν]; split_ifs
    · exact h1y
    · rwa [inner_neg_right, abs_neg]
  have h2_ν : ∀ z ∈ Metric.closedBall q (10 * r), ⟪z - p₀, ν⟫ = 0 →
      ∃ y ∈ E, dist y z ≤ ε₂ * (10 * r) := by
    intro z hz hzp
    have hzp' : ⟪z - p₀, ν_raw⟫ = 0 := by
      dsimp only [ν] at hzp; split_ifs at hzp
      · exact hzp
      · rw [inner_neg_right, neg_eq_zero] at hzp; exact hzp
    exact h2 z hz hzp'
  have hangle : ‖ν - ν_q‖ ≤ 8 * ε_slab := by
    set u : EuclideanSpace ℝ (Fin (n + 1)) := ν_q - ⟪ν_q, ν⟫ • ν
    have hu_orth : ⟪u, ν⟫ = 0 := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    have hu_sq : ‖u‖ ^ 2 = 1 - ⟪ν, ν_q⟫ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one, hν_q, one_pow,
        sq_abs, real_inner_smul_right, real_inner_comm ν_q ν]
      ring
    have hdiff_sq : ‖ν - ν_q‖ ^ 2 = 2 * (1 - ⟪ν, ν_q⟫) := by
      rw [norm_sub_sq_real, hν, hν_q]; ring
    by_cases hu0 : ‖u‖ = 0
    · have h1pos : ⟪ν, ν_q⟫ = 1 := by nlinarith [hu_sq, hu0]
      have h0 : ‖ν - ν_q‖ = 0 := by
        have : ‖ν - ν_q‖ ^ 2 = 0 := by rw [hdiff_sq, h1pos]; ring
        nlinarith [norm_nonneg (ν - ν_q)]
      rw [h0]; linarith
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      set e : EuclideanSpace ℝ (Fin (n + 1)) := ‖u‖⁻¹ • u
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have he_orth : ⟪e, ν⟫ = 0 := by
        dsimp only [e]; rw [real_inner_smul_left, hu_orth, mul_zero]
      have he_ip : ⟪e, ν_q⟫ = ‖u‖ := by
        have h1 : ⟪u, ν_q⟫ = ‖u‖ ^ 2 := by
          rw [show ⟪u, ν_q⟫ = ⟪ν_q - ⟪ν_q, ν⟫ • ν, ν_q⟫ from rfl,
            inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q,
            real_inner_comm ν_q ν]
          rw [real_inner_comm ν ν_q]; nlinarith [hu_sq]
        dsimp only [e]
        rw [real_inner_smul_left, h1, sq, inv_mul_cancel_left₀ hu_pos.ne']
      set z₁ : EuclideanSpace ℝ (Fin (n + 1)) := p₀ + (5 * r) • e
      have hz₀_cb : p₀ ∈ Metric.closedBall q (10 * r) := Metric.mem_closedBall.mpr (by linarith)
      have hz₁_cb : z₁ ∈ Metric.closedBall q (10 * r) := by
        rw [Metric.mem_closedBall]
        have hd1 : dist z₁ p₀ = 5 * r := by
          dsimp only [z₁]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), he_norm, mul_one]
        linarith [dist_triangle z₁ p₀ q]
      obtain ⟨y₀, hy₀E, hy₀d⟩ := h2_ν p₀ hz₀_cb (by simp)
      obtain ⟨y₁, hy₁E, hy₁d⟩ := h2_ν z₁ hz₁_cb (by
        dsimp only [z₁]; rw [add_sub_cancel_left, real_inner_smul_left, he_orth, mul_zero])
      have hε₂_r : ε₂ * (10 * r) ≤ r := by nlinarith
      have hy₀_cb : y₀ ∈ E ∩ Metric.closedBall q (81 * r) :=
        ⟨hy₀E, Metric.mem_closedBall.mpr (by linarith [dist_triangle y₀ p₀ q, hy₀d, hε₂_r])⟩
      have hy₁_cb : y₁ ∈ E ∩ Metric.closedBall q (81 * r) :=
        ⟨hy₁E, Metric.mem_closedBall.mpr (by
          linarith [dist_triangle y₁ z₁ q, Metric.mem_closedBall.mp hz₁_cb, hy₁d, hε₂_r])⟩
      have h5u : 5 * r * ‖u‖ = |⟪z₁ - p₀, ν_q⟫| := by
        dsimp only [z₁]
        rw [add_sub_cancel_left, real_inner_smul_left, he_ip, abs_of_nonneg (by positivity)]
      have hdecomp : ⟪z₁ - p₀, ν_q⟫ =
          ⟪z₁ - y₁, ν_q⟫ + (⟪y₁ - q, ν_q⟫ - ⟪y₀ - q, ν_q⟫) + ⟪y₀ - p₀, ν_q⟫ := by
        rw [← inner_sub_left, ← inner_add_left, ← inner_add_left]; congr 1; abel
      have ht1 : |⟪z₁ - y₁, ν_q⟫| ≤ ε₂ * (10 * r) := by
        calc |⟪z₁ - y₁, ν_q⟫| ≤ ‖z₁ - y₁‖ * ‖ν_q‖ := abs_real_inner_le_norm _ _
          _ = dist y₁ z₁ := by rw [hν_q, mul_one, dist_comm, dist_eq_norm]
          _ ≤ ε₂ * (10 * r) := hy₁d
      have ht2 : |⟪y₀ - p₀, ν_q⟫| ≤ ε₂ * (10 * r) := by
        calc |⟪y₀ - p₀, ν_q⟫| ≤ ‖y₀ - p₀‖ * ‖ν_q‖ := abs_real_inner_le_norm _ _
          _ = dist y₀ p₀ := by rw [hν_q, mul_one, dist_eq_norm]
          _ ≤ ε₂ * (10 * r) := hy₀d
      have hu_le : 5 * r * ‖u‖ ≤ 21 * ε_slab * r := by
        rw [h5u, hdecomp]
        have htri1 := abs_add_le (⟪z₁ - y₁, ν_q⟫ + (⟪y₁ - q, ν_q⟫ - ⟪y₀ - q, ν_q⟫)) ⟪y₀ - p₀, ν_q⟫
        have htri2 := abs_add_le ⟪z₁ - y₁, ν_q⟫ (⟪y₁ - q, ν_q⟫ - ⟪y₀ - q, ν_q⟫)
        have htri3 := abs_sub ⟪y₁ - q, ν_q⟫ ⟪y₀ - q, ν_q⟫
        have hε_prod : 20 * ε₂ * r ≤ ε_slab * r :=
          mul_le_mul_of_nonneg_right hε₂_slab hr.le
        linarith [hslab y₁ hy₁_cb, hslab y₀ hy₀_cb]
      have hu_bd : ‖u‖ ≤ (21 / 5 : ℝ) * ε_slab := by
        have h5r : 0 < 5 * r := by positivity
        have hmul : 5 * r * ‖u‖ ≤ 5 * r * ((21 / 5 : ℝ) * ε_slab) := by linarith
        exact le_of_mul_le_mul_left hmul h5r
      have hinner_le1 : ⟪ν, ν_q⟫ ≤ 1 := by
        have h := abs_real_inner_le_norm ν ν_q
        rw [hν, hν_q, mul_one] at h
        exact (le_abs_self _).trans h
      have hsq_le : ‖ν - ν_q‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
        rw [hdiff_sq, hu_sq]
        have hfac : 1 - ⟪ν, ν_q⟫ ^ 2 = (1 - ⟪ν, ν_q⟫) * (1 + ⟪ν, ν_q⟫) := by ring
        rw [hfac]
        have h1 : 1 - ⟪ν, ν_q⟫ ≤ (1 - ⟪ν, ν_q⟫) * (1 + ⟪ν, ν_q⟫) := by nlinarith
        linarith
      have hsq_ub : 2 * ‖u‖ ^ 2 ≤ (8 * ε_slab) ^ 2 := by
        have h1 : ‖u‖ ^ 2 ≤ ((21 / 5 : ℝ) * ε_slab) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg u) hu_bd 2
        have h2 : 2 * ((21 / 5 : ℝ) * ε_slab) ^ 2 ≤ (8 * ε_slab) ^ 2 := by
          have : 0 ≤ ε_slab ^ 2 := sq_nonneg ε_slab
          nlinarith
        linarith
      have hsq_final : ‖ν - ν_q‖ ^ 2 ≤ (8 * ε_slab) ^ 2 := hsq_le.trans hsq_ub
      have hε_nn : 0 ≤ 8 * ε_slab := by linarith
      exact le_of_sq_le_sq hsq_final hε_nn
  exact ⟨p₀, ν, hν, hangle, h1_ν⟩

/-- A child `(k, q)` of a flat parent `(k - 1, p)` inherits the slab condition at BOTH `r_k` and
`(20 / 19) * r_k` with a normal `ν` satisfying `‖ν - ν_p‖ ≤ 8 * ε_slab`. -/
lemma slab_child_of_parent_flat {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {p q ν_p : EuclideanSpace ℝ (Fin (n + 1))} {r ε₂ ε_slab : ℝ}
    (hr : 0 < r) (hqE : q ∈ E) (hdist : dist q p < 10 * r)
    (hε₂_nn : 0 ≤ ε₂) (hε₂_slab : 20 * ε₂ ≤ ε_slab) (hε_slab_le : ε_slab ≤ 1)
    (hν_p : ‖ν_p‖ = 1)
    (hslab_p : ∀ y ∈ E ∩ Metric.closedBall p (81 * (10 * r)),
      |⟪y - p, ν_p⟫| ≤ 10 * ε_slab * (10 * r))
    (hflat_p : IsBilateralFlatWith E p (10 * (10 * r)) ε₂) :
    ∃ ν : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ν‖ = 1 ∧ ‖ν - ν_p‖ ≤ 8 * ε_slab ∧
      (∀ y ∈ E ∩ Metric.closedBall q (81 * ((20 / 19 : ℝ) * r)),
        |⟪y - q, ν⟫| ≤ 10 * ε_slab * r) ∧
      (∀ y ∈ E ∩ Metric.closedBall q (81 * r),
        |⟪y - q, ν⟫| ≤ 10 * ε_slab * r) := by
  obtain ⟨p₀, ν, hν, hangle, h1_ν⟩ :=
    flat_normal_close_of_slab (by positivity : 0 < 10 * r) hε₂_nn hε₂_slab hε_slab_le
      hν_p hslab_p hflat_p
  have hslab_s : ∀ y ∈ E ∩ Metric.closedBall q (81 * ((20 / 19 : ℝ) * r)),
      |⟪y - q, ν⟫| ≤ 10 * ε_slab * r := by
    intro y ⟨hyE, hyB⟩
    have hy_p : y ∈ E ∩ Metric.closedBall p (10 * (10 * r)) :=
      ⟨hyE, Metric.mem_closedBall.mpr
        (by linarith [Metric.mem_closedBall.mp hyB, dist_triangle y q p])⟩
    have hq_p : q ∈ E ∩ Metric.closedBall p (10 * (10 * r)) :=
      ⟨hqE, Metric.mem_closedBall.mpr (by linarith)⟩
    have heq : ⟪y - q, ν⟫ = ⟪y - p₀, ν⟫ - ⟪q - p₀, ν⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [heq]
    have habs := abs_sub ⟪y - p₀, ν⟫ ⟪q - p₀, ν⟫
    nlinarith [h1_ν y hy_p, h1_ν q hq_p]
  exact ⟨ν, hν, hangle, hslab_s, fun y ⟨hyE, hyB⟩ ↦
    hslab_s y ⟨hyE, Metric.closedBall_subset_closedBall (by linarith) hyB⟩⟩

/-- Scale-only Riesz jump amplitude `Φ_k(z)` truncated at `U₀`. -/
noncomputable def scaleJumpAmp (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (ρ₁ U₀ : ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  sSup ({0} ∪ {t : ℝ | ∃ p₁ ∈ Metric.closedBall z (2 * tenScale k),
    ρ₁ * tenScale k ≤ Metric.infDist p₁ E ∧
    ∃ p₂ ∈ Metric.closedBall z (2 * tenScale k),
    ρ₁ * tenScale k ≤ Metric.infDist p₂ E ∧
    t = min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖})

lemma scaleJumpAmp_nonneg (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {ρ₁ U₀ : ℝ} (hU₀ : 0 ≤ U₀) (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ scaleJumpAmp n E ρ₁ U₀ k z := by
  unfold scaleJumpAmp
  refine le_csSup ?_ (Or.inl rfl)
  refine ⟨U₀, fun t ht ↦ ?_⟩
  rcases ht with rfl | ⟨_, _, _, _, _, _, rfl⟩
  · exact hU₀
  · exact min_le_left _ _

lemma scaleJumpAmp_le_top (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {ρ₁ U₀ : ℝ} (hU₀ : 0 ≤ U₀) (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    scaleJumpAmp n E ρ₁ U₀ k z ≤ U₀ := by
  unfold scaleJumpAmp
  refine csSup_le ⟨0, Or.inl rfl⟩ fun t ht ↦ ?_
  rcases ht with rfl | ⟨_, _, _, _, _, _, rfl⟩
  · exact hU₀
  · exact min_le_left _ _

lemma le_scaleJumpAmp {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ₁ U₀ : ℝ} (hU₀ : 0 ≤ U₀) {k : ℕ} {z p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hp₁B : p₁ ∈ Metric.closedBall z (2 * tenScale k))
    (hp₁_inf : ρ₁ * tenScale k ≤ Metric.infDist p₁ E)
    (hp₂B : p₂ ∈ Metric.closedBall z (2 * tenScale k))
    (hp₂_inf : ρ₁ * tenScale k ≤ Metric.infDist p₂ E) :
    min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤ scaleJumpAmp n E ρ₁ U₀ k z := by
  unfold scaleJumpAmp
  refine le_csSup ?_ (Or.inr ⟨p₁, hp₁B, hp₁_inf, p₂, hp₂B, hp₂_inf, rfl⟩)
  refine ⟨U₀, fun t ht ↦ ?_⟩
  rcases ht with rfl | ⟨_, _, _, _, _, _, rfl⟩
  · exact hU₀
  · exact min_le_left _ _

lemma scaleJumpAmp_le {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ₁ U₀ M : ℝ} (hM : 0 ≤ M) {k : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ p₁ ∈ Metric.closedBall z (2 * tenScale k),
      ρ₁ * tenScale k ≤ Metric.infDist p₁ E →
      ∀ p₂ ∈ Metric.closedBall z (2 * tenScale k),
        ρ₁ * tenScale k ≤ Metric.infDist p₂ E →
        min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤ M) :
    scaleJumpAmp n E ρ₁ U₀ k z ≤ M := by
  unfold scaleJumpAmp
  refine csSup_le ⟨0, Or.inl rfl⟩ fun t ht ↦ ?_
  rcases ht with rfl | ⟨p₁, hp₁B, hp₁_inf, p₂, hp₂B, hp₂_inf, rfl⟩
  · exact hM
  · exact h p₁ hp₁B hp₁_inf p₂ hp₂B hp₂_inf

/-- Joint continuity of `rieszDiff` on `Eᶜ × Eᶜ` for any `(n, C)`-ADR set `E`. -/
lemma continuousOn_rieszDiff_prod {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      rieszDiff n (μH[n].restrict E) p.1 p.2) (Eᶜ ×ˢ Eᶜ) := by
  set μ := μH[n].restrict E
  have hμ := hE.hasUpperGrowth_restrict hn
  have hball_null : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0 := fun x hx ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE.isClosed.isOpen_compl x hx
    refine ⟨δ, hδ, ?_⟩
    rw [Measure.restrict_apply measurableSet_ball]
    have hempty : Metric.ball x δ ∩ E = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ ↦
      hsub hy1 hy2
    rw [hempty, measure_empty]
  have hcont_left : ∀ w₀ ∈ Eᶜ, ContinuousOn (fun x ↦ rieszDiff n μ x w₀) Eᶜ :=
    fun w₀ hw₀ x hx ↦ by
      obtain ⟨δ₁, hδ₁, h1⟩ := hball_null x hx
      obtain ⟨δ₂, hδ₂, h2⟩ := hball_null w₀ hw₀
      set δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have h1' : μ (Metric.ball x δ) = 0 :=
        measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) h1
      have h2' : μ (Metric.ball w₀ δ) = 0 :=
        measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) h2
      exact (hasFDerivAt_rieszDiff hμ hδ h1' h2').continuousAt.continuousWithinAt
  intro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have heq : ∀ p ∈ Eᶜ ×ˢ Eᶜ,
      rieszDiff n μ p.1 p.2 = rieszDiff n μ p.1 x₁ - rieszDiff n μ p.2 x₁ := by
    intro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := hball_null a ha
    obtain ⟨δ₂, hδ₂, h2⟩ := hball_null b hb
    obtain ⟨δ₃, hδ₃, h3⟩ := hball_null x₁ hx₁
    set δ := min (min δ₁ δ₂) δ₃
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    have ha' : μ (Metric.ball a δ) = 0 :=
      measure_mono_null (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) h1
    have hb' : μ (Metric.ball b δ) = 0 :=
      measure_mono_null (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))) h2
    have hx' : μ (Metric.ball x₁ δ) = 0 :=
      measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) h3
    have hcoc := rieszDiff_add_rieszDiff hμ hδ ha' hb' hx'
    exact eq_sub_of_add_eq hcoc
  have hcl₁ : ContinuousWithinAt (fun y ↦ rieszDiff n μ y x₁) Eᶜ x₁ :=
    hcont_left x₁ hx₁ x₁ hx₁
  have hcl₂ : ContinuousWithinAt (fun y ↦ rieszDiff n μ y x₁) Eᶜ x₂ :=
    hcont_left x₁ hx₁ x₂ hx₂
  have hfst : ContinuousWithinAt
      (Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → _)
      (Eᶜ ×ˢ Eᶜ) (x₁, x₂) := continuous_fst.continuousWithinAt
  have hsnd : ContinuousWithinAt
      (Prod.snd : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → _)
      (Eᶜ ×ˢ Eᶜ) (x₁, x₂) := continuous_snd.continuousWithinAt
  have hc1 : ContinuousWithinAt ((fun y ↦ rieszDiff n μ y x₁) ∘ Prod.fst)
      (Eᶜ ×ˢ Eᶜ) (x₁, x₂) :=
    hcl₁.comp hfst fun _ hp ↦ hp.1
  have hc2 : ContinuousWithinAt ((fun y ↦ rieszDiff n μ y x₁) ∘ Prod.snd)
      (Eᶜ ×ˢ Eᶜ) (x₁, x₂) :=
    hcl₂.comp hsnd fun _ hp ↦ hp.2
  exact (hc1.sub hc2).congr heq (heq (x₁, x₂) ⟨hx₁, hx₂⟩)

/-- Upper semicontinuity (hence Borel measurability) of `scaleJumpAmp`. -/
lemma measurable_scaleJumpAmp {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {ρ₁ U₀ : ℝ} (hρ₁ : 0 < ρ₁) (hU₀ : 0 ≤ U₀) (k : ℕ) :
    Measurable (scaleJumpAmp n E ρ₁ U₀ k) := by
  refine measurable_of_Ici fun t ↦ IsClosed.measurableSet ?_
  rw [← isSeqClosed_iff_isClosed]
  intro z z₀ hz_mem hz_lim
  by_cases ht0 : t ≤ 0
  · exact ht0.trans (scaleJumpAmp_nonneg E hU₀ k z₀)
  · push Not at ht0
    have hex' : ∀ m : ℕ, ∃ p₁ ∈ Metric.closedBall (z m) (2 * tenScale k),
        ρ₁ * tenScale k ≤ Metric.infDist p₁ E ∧
        ∃ p₂ ∈ Metric.closedBall (z m) (2 * tenScale k),
        ρ₁ * tenScale k ≤ Metric.infDist p₂ E ∧
        t - min (t / 2) (1 / ((m : ℝ) + 1)) ≤
          min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ := by
      intro m
      have hpos : 0 < min (t / 2) (1 / ((m : ℝ) + 1)) := lt_min (by linarith) (by positivity)
      have hlt : t - min (t / 2) (1 / ((m : ℝ) + 1)) < scaleJumpAmp n E ρ₁ U₀ k (z m) := by
        have hzm : t ≤ scaleJumpAmp n E ρ₁ U₀ k (z m) := hz_mem m
        linarith
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, Or.inl rfl⟩ hlt
      rcases hs_mem with rfl | ⟨p₁, hp₁B, hp₁i, p₂, hp₂B, hp₂i, rfl⟩
      · exfalso; linarith [min_le_left (t / 2) (1 / ((m : ℝ) + 1))]
      · exact ⟨p₁, hp₁B, hp₁i, p₂, hp₂B, hp₂i, hs_gt.le⟩
    choose p₁ hp₁B hp₁i p₂ hp₂B hp₂i hval using hex'
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hz_lim 1 one_pos
    let R := 2 * tenScale k + 1
    have hcomp : IsCompact (Metric.closedBall z₀ R ×ˢ Metric.closedBall z₀ R) :=
      (isCompact_closedBall z₀ R).prod (isCompact_closedBall z₀ R)
    have hmem : ∀ m : ℕ, (p₁ (m + M₀), p₂ (m + M₀)) ∈
        Metric.closedBall z₀ R ×ˢ Metric.closedBall z₀ R := fun m ↦ by
      have hz1 : dist (z (m + M₀)) z₀ < 1 := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
      have ht1 := dist_triangle (p₁ (m + M₀)) (z (m + M₀)) z₀
      have ht2 := dist_triangle (p₂ (m + M₀)) (z (m + M₀)) z₀
      exact ⟨Metric.mem_closedBall.mpr
          (by linarith [Metric.mem_closedBall.mp (hp₁B (m + M₀))]),
        Metric.mem_closedBall.mpr
          (by linarith [Metric.mem_closedBall.mp (hp₂B (m + M₀))])⟩
    obtain ⟨⟨q₁, q₂⟩, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
    let ψ : ℕ → ℕ := fun m ↦ φ m + M₀
    have hψ_atTop : Tendsto ψ atTop atTop :=
      (tendsto_add_atTop_nat M₀).comp hφ_mono.tendsto_atTop
    have hq₁_lim : Tendsto (fun m ↦ p₁ (ψ m)) atTop (𝓝 q₁) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hq₂_lim : Tendsto (fun m ↦ p₂ (ψ m)) atTop (𝓝 q₂) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hz_sub : Tendsto (fun m ↦ z (ψ m)) atTop (𝓝 z₀) := hz_lim.comp hψ_atTop
    have hq₁B : q₁ ∈ Metric.closedBall z₀ (2 * tenScale k) := by
      rw [Metric.mem_closedBall]
      exact le_of_tendsto (hq₁_lim.dist hz_sub)
        (Eventually.of_forall fun m ↦ Metric.mem_closedBall.mp (hp₁B (ψ m)))
    have hq₂B : q₂ ∈ Metric.closedBall z₀ (2 * tenScale k) := by
      rw [Metric.mem_closedBall]
      exact le_of_tendsto (hq₂_lim.dist hz_sub)
        (Eventually.of_forall fun m ↦ Metric.mem_closedBall.mp (hp₂B (ψ m)))
    have hq₁i : ρ₁ * tenScale k ≤ Metric.infDist q₁ E :=
      ge_of_tendsto ((Metric.continuous_infDist_pt E).tendsto q₁ |>.comp hq₁_lim)
        (Eventually.of_forall fun m ↦ hp₁i (ψ m))
    have hq₂i : ρ₁ * tenScale k ≤ Metric.infDist q₂ E :=
      ge_of_tendsto ((Metric.continuous_infDist_pt E).tendsto q₂ |>.comp hq₂_lim)
        (Eventually.of_forall fun m ↦ hp₂i (ψ m))
    have hq₁Ec : q₁ ∈ Eᶜ := fun hmemE ↦
      by linarith [Metric.infDist_zero_of_mem hmemE, mul_pos hρ₁ (tenScale_pos k)]
    have hq₂Ec : q₂ ∈ Eᶜ := fun hmemE ↦
      by linarith [Metric.infDist_zero_of_mem hmemE, mul_pos hρ₁ (tenScale_pos k)]
    have hmem_prod : ((q₁, q₂) : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) ∈ Eᶜ ×ˢ Eᶜ := ⟨hq₁Ec, hq₂Ec⟩
    have hopen : IsOpen (Eᶜ ×ˢ Eᶜ) :=
      hE.isClosed.isOpen_compl.prod hE.isClosed.isOpen_compl
    let F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun p ↦ ‖rieszDiff n (μH[n].restrict E) p.1 p.2‖
    have hc_F : ContinuousAt F (q₁, q₂) :=
      ((continuousOn_rieszDiff_prod hn hE).continuousAt (hopen.mem_nhds hmem_prod)).norm
    have hpair_lim : Tendsto (fun m ↦ (p₁ (ψ m), p₂ (ψ m))) atTop (𝓝 (q₁, q₂)) :=
      hq₁_lim.prodMk_nhds hq₂_lim
    have hnorm_lim :
        Tendsto (F ∘ fun m ↦ (p₁ (ψ m), p₂ (ψ m))) atTop (𝓝 (F (q₁, q₂))) :=
      hc_F.tendsto.comp hpair_lim
    have hval_lim : Tendsto
        (fun m ↦ min U₀ ‖rieszDiff n (μH[n].restrict E) (p₁ (ψ m)) (p₂ (ψ m))‖)
        atTop (𝓝 (min U₀ ‖rieszDiff n (μH[n].restrict E) q₁ q₂‖)) :=
      tendsto_const_nhds.min hnorm_lim
    have hleft_lim :
        Tendsto (fun m ↦ t - min (t / 2) (1 / ((ψ m : ℝ) + 1))) atTop (𝓝 t) := by
      have h1 : Tendsto (fun m ↦ 1 / ((ψ m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
        have hnat : Tendsto (fun m ↦ ((ψ m : ℝ) + 1)) atTop atTop :=
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hψ_atTop
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
      have h2 : Tendsto (fun m ↦ min (t / 2) (1 / ((ψ m : ℝ) + 1)))
          atTop (𝓝 (min (t / 2) 0)) := tendsto_const_nhds.min h1
      rw [min_eq_right (by linarith)] at h2
      simpa [sub_zero] using tendsto_const_nhds.sub h2
    have ht_le : t ≤ min U₀ ‖rieszDiff n (μH[n].restrict E) q₁ q₂‖ :=
      le_of_tendsto_of_tendsto hleft_lim hval_lim (Eventually.of_forall fun m ↦ hval (ψ m))
    exact ht_le.trans (le_scaleJumpAmp hU₀ hq₁B hq₁i hq₂B hq₂i)

/-- Elementary unit-vector normalization Lipschitz bound:
`‖‖a‖⁻¹ a - ‖b‖⁻¹ b‖ ≤ 2 ‖a - b‖ / c`. -/
lemma unit_vec_sub_le_of_vec_sub {a b : EuclideanSpace ℝ (Fin (n + 1))} {c : ℝ}
    (hc : 0 < c) (ha : c ≤ ‖a‖) (hb : c ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / c := by
  have ha_pos : 0 < ‖a‖ := hc.trans_le ha
  have hb_pos : 0 < ‖b‖ := hc.trans_le hb
  have hdecomp : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_eq_div]
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    have hrev : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
    calc |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖
        = |‖b‖ - ‖a‖| / ‖a‖ := by field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ ‖a - b‖ / ‖a‖ := div_le_div_of_nonneg_right hrev ha_pos.le
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ +
          ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by linarith
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring
    _ ≤ 2 * ‖a - b‖ / c := div_le_div_of_nonneg_left (by positivity) hc ha

/-- Cocycle triangle inequality for `rieszDiff` at three points outside a closed ADR set `E`. -/
lemma norm_rieszDiff_sub_rieszDiff_le {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hp₁ : 0 < Metric.infDist p₁ E) (hp₂ : 0 < Metric.infDist p₂ E)
    (hq₁ : 0 < Metric.infDist q₁ E) (hq₂ : 0 < Metric.infDist q₂ E) :
    ‖rieszDiff n (μH[n].restrict E) p₁ p₂ - rieszDiff n (μH[n].restrict E) q₁ q₂‖ ≤
      ‖rieszDiff n (μH[n].restrict E) p₁ q₁‖ +
        ‖rieszDiff n (μH[n].restrict E) p₂ q₂‖ := by
  set μ := μH[n].restrict E
  have hμ := hE.hasUpperGrowth_restrict hn
  set δ := min (min (Metric.infDist p₁ E) (Metric.infDist p₂ E))
    (min (Metric.infDist q₁ E) (Metric.infDist q₂ E))
  have hδ : 0 < δ := lt_min (lt_min hp₁ hp₂) (lt_min hq₁ hq₂)
  have hnull : ∀ x, δ ≤ Metric.infDist x E → μ (Metric.ball x δ) = 0 := fun x hx ↦ by
    rw [Measure.restrict_apply measurableSet_ball]
    have hempty : Metric.ball x δ ∩ E = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y ⟨hyB, hyE⟩ ↦ by
        have h1 : Metric.infDist x E ≤ dist x y := Metric.infDist_le_dist_of_mem hyE
        have h2 : dist y x < δ := Metric.mem_ball.mp hyB
        rw [dist_comm] at h2; linarith
    rw [hempty, measure_empty]
  have hn_p₁ := hnull p₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hn_p₂ := hnull p₂ ((min_le_left _ _).trans (min_le_right _ _))
  have hn_q₁ := hnull q₁ ((min_le_right _ _).trans (min_le_left _ _))
  have hn_q₂ := hnull q₂ ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := rieszDiff_add_rieszDiff hμ hδ hn_p₁ hn_q₁ hn_q₂
  have h2 := rieszDiff_add_rieszDiff hμ hδ hn_p₁ hn_p₂ hn_q₂
  have hdiff : rieszDiff n μ p₁ p₂ - rieszDiff n μ q₁ q₂ =
      rieszDiff n μ p₁ q₁ - rieszDiff n μ p₂ q₂ := by
    have hsum : rieszDiff n μ p₁ p₂ + rieszDiff n μ p₂ q₂ =
        rieszDiff n μ p₁ q₁ + rieszDiff n μ q₁ q₂ := h2.trans h1.symm
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← hsum])
  rw [hdiff]
  exact norm_sub_le _ _

/-- Lower and upper comparison between `scaleJumpAmp` and the slab jump vector `w`. -/
lemma scaleJumpAmp_ge_of_slab {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {x ν z : EuclideanSpace ℝ (Fin (n + 1))} {k : ℕ} {r ρ₁ ρ₂ U₀ ε_slab δ_err : ℝ}
    (hr_ge : tenScale k ≤ r) (hr_le : r ≤ (20 / 19 : ℝ) * tenScale k)
    (hν : ‖ν‖ = 1) (hzE : z ∈ E) (hzx : dist z x ≤ 14 * r)
    (hρ₁ : ρ₁ ≤ 1 / 2) (hε_nn : 0 ≤ ε_slab) (hρ₂_nn : 0 ≤ ρ₂)
    (hε_small : 25 * ε_slab + ρ₂ ≤ 1 / 2) (hδ_nn : 0 ≤ δ_err)
    (hslab : ∀ y ∈ E ∩ Metric.closedBall x (81 * r), |⟪y - x, ν⟫| ≤ 10 * ε_slab * r)
    (hconst_pos : ∀ w ∈ Metric.closedBall x (79 * r), (10 * ε_slab + ρ₂) * r ≤ ⟪w - x, ν⟫ →
      ‖rieszDiff n (μH[n].restrict E) w (x + (50 * r) • ν)‖ ≤ δ_err)
    (hconst_neg : ∀ w ∈ Metric.closedBall x (79 * r), ⟪w - x, ν⟫ ≤ -((10 * ε_slab + ρ₂) * r) →
      ‖rieszDiff n (μH[n].restrict E) w (x + (-(50 * r)) • ν)‖ ≤ δ_err)
    (hU₀_ge : ‖rieszDiff n (μH[n].restrict E) (x + (50 * r) • ν) (x + (-(50 * r)) • ν)‖ +
      2 * δ_err ≤ U₀) :
    ‖rieszDiff n (μH[n].restrict E) (x + (50 * r) • ν) (x + (-(50 * r)) • ν)‖ - 2 * δ_err ≤
      scaleJumpAmp n E ρ₁ U₀ k z := by
  have hrk : 0 < tenScale k := tenScale_pos k
  have hr : 0 < r := hrk.trans_le hr_ge
  have hU₀ : 0 ≤ U₀ := by linarith [norm_nonneg (rieszDiff n (μH[n].restrict E)
    (x + (50 * r) • ν) (x + (-(50 * r)) • ν))]
  set p₁ : EuclideanSpace ℝ (Fin (n + 1)) := z + (tenScale k) • ν
  set p₂ : EuclideanSpace ℝ (Fin (n + 1)) := z + (-(tenScale k)) • ν
  have hp₁_cb : p₁ ∈ Metric.closedBall z (2 * tenScale k) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show p₁ - z = (tenScale k) • ν by
      dsimp only [p₁]; abel, norm_smul, Real.norm_of_nonneg hrk.le, hν, mul_one]; linarith
  have hp₂_cb : p₂ ∈ Metric.closedBall z (2 * tenScale k) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show p₂ - z = (-(tenScale k)) • ν by
      dsimp only [p₂]; abel, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hrk, hν, mul_one]
    linarith
  have hp₁_x : p₁ ∈ Metric.closedBall x (79 * r) := by
    rw [Metric.mem_closedBall]
    have hd : dist p₁ z = tenScale k := by
      rw [dist_eq_norm, show p₁ - z = (tenScale k) • ν by dsimp only [p₁]; abel,
        norm_smul, Real.norm_of_nonneg hrk.le, hν, mul_one]
    linarith [dist_triangle p₁ z x]
  have hp₂_x : p₂ ∈ Metric.closedBall x (79 * r) := by
    rw [Metric.mem_closedBall]
    have hd : dist p₂ z = tenScale k := by
      rw [dist_eq_norm, show p₂ - z = (-(tenScale k)) • ν by dsimp only [p₂]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hrk, hν, mul_one]
    linarith [dist_triangle p₂ z x]
  have hz_slab : |⟪z - x, ν⟫| ≤ 10 * ε_slab * r :=
    hslab z ⟨hzE, Metric.mem_closedBall.mpr (by linarith)⟩
  have hz_lo : -(10 * ε_slab * r) ≤ ⟪z - x, ν⟫ := (abs_le.mp hz_slab).1
  have hz_hi : ⟪z - x, ν⟫ ≤ 10 * ε_slab * r := (abs_le.mp hz_slab).2
  have hp₁_ip : ⟪p₁ - x, ν⟫ = ⟪z - x, ν⟫ + tenScale k := by
    rw [show p₁ - x = (z - x) + (tenScale k) • ν by dsimp only [p₁]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  have hp₂_ip : ⟪p₂ - x, ν⟫ = ⟪z - x, ν⟫ - tenScale k := by
    rw [show p₂ - x = (z - x) + (-(tenScale k)) • ν by dsimp only [p₂]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  have hinf_slab : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      dist w x ≤ 60 * r → (10 * ε_slab) * r + (1 / 2 : ℝ) * tenScale k ≤ |⟪w - x, ν⟫| →
      (1 / 2 : ℝ) * tenScale k ≤ Metric.infDist w E := by
    intro w hwx hwa
    refine (Metric.le_infDist ⟨z, hzE⟩).mpr fun y hyE ↦ ?_
    by_cases hy81 : y ∈ Metric.closedBall x (81 * r)
    · have hy_s : |⟪y - x, ν⟫| ≤ 10 * ε_slab * r := hslab y ⟨hyE, hy81⟩
      have hlip : |⟪w - x, ν⟫ - ⟪y - x, ν⟫| ≤ dist w y := by
        rw [← inner_sub_left, show (w - x) - (y - x) = w - y by abel]
        simpa [hν, dist_eq_norm] using abs_real_inner_le_norm (w - y) ν
      have hrev : |⟪w - x, ν⟫| - |⟪y - x, ν⟫| ≤ |⟪w - x, ν⟫ - ⟪y - x, ν⟫| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    · rw [Metric.mem_closedBall, not_le] at hy81
      linarith [dist_triangle y w x, dist_comm w y]
  have h20r : 20 * ε_slab * r ≤ (1 / 2 : ℝ) * tenScale k := by
    have h1 : 20 * ε_slab * r ≤ 20 * ε_slab * ((20 / 19 : ℝ) * tenScale k) :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    nlinarith
  have h20ρ : (20 * ε_slab + ρ₂) * r ≤ tenScale k := by
    have h1 : (20 * ε_slab + ρ₂) * r ≤ (20 * ε_slab + ρ₂) * ((20 / 19 : ℝ) * tenScale k) :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    nlinarith
  have hp₁_inf_half : (1 / 2 : ℝ) * tenScale k ≤ Metric.infDist p₁ E := by
    refine hinf_slab p₁ ?_ ?_
    · have hd : dist p₁ z = tenScale k := by
        rw [dist_eq_norm, show p₁ - z = (tenScale k) • ν by dsimp only [p₁]; abel,
          norm_smul, Real.norm_of_nonneg hrk.le, hν, mul_one]
      linarith [dist_triangle p₁ z x]
    · have h1 : (10 * ε_slab) * r + (1 / 2 : ℝ) * tenScale k ≤ ⟪p₁ - x, ν⟫ := by
        rw [hp₁_ip]; linarith
      exact h1.trans (le_abs_self _)
  have hp₂_inf_half : (1 / 2 : ℝ) * tenScale k ≤ Metric.infDist p₂ E := by
    refine hinf_slab p₂ ?_ ?_
    · have hd : dist p₂ z = tenScale k := by
        rw [dist_eq_norm, show p₂ - z = (-(tenScale k)) • ν by dsimp only [p₂]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hrk, hν, mul_one]
      linarith [dist_triangle p₂ z x]
    · have h1 : ⟪p₂ - x, ν⟫ ≤ -((10 * ε_slab) * r + (1 / 2 : ℝ) * tenScale k) := by
        rw [hp₂_ip]; linarith
      have h2 : (10 * ε_slab) * r + (1 / 2 : ℝ) * tenScale k ≤ -⟪p₂ - x, ν⟫ := by linarith
      exact h2.trans (neg_le_abs _)
  have hzpos_inf : (1 / 2 : ℝ) * tenScale k ≤ Metric.infDist (x + (50 * r) • ν) E := by
    refine hinf_slab (x + (50 * r) • ν) ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hν, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one, abs_of_pos (by positivity)]; nlinarith
  have hzneg_inf : (1 / 2 : ℝ) * tenScale k ≤ Metric.infDist (x + (-(50 * r)) • ν) E := by
    refine hinf_slab (x + (-(50 * r)) • ν) ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity), hν, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one, abs_neg, abs_of_pos (by positivity)]; nlinarith
  have hc1 := hconst_pos p₁ hp₁_x (by rw [hp₁_ip]; linarith)
  have hc2 := hconst_neg p₂ hp₂_x (by rw [hp₂_ip]; linarith)
  have htri := norm_rieszDiff_sub_rieszDiff_le hn hE
    (lt_of_lt_of_le (by positivity) hp₁_inf_half) (lt_of_lt_of_le (by positivity) hp₂_inf_half)
    (lt_of_lt_of_le (by positivity) hzpos_inf) (lt_of_lt_of_le (by positivity) hzneg_inf)
  have hnorm_diff : |‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ -
      ‖rieszDiff n (μH[n].restrict E) (x + (50 * r) • ν) (x + (-(50 * r)) • ν)‖| ≤ 2 * δ_err :=
    (abs_norm_sub_norm_le _ _).trans (htri.trans (by linarith))
  have hmin_eq : min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ =
      ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ :=
    min_eq_right (by linarith [(abs_le.mp hnorm_diff).2])
  have hle_amp := le_scaleJumpAmp hU₀ hp₁_cb
    ((mul_le_mul_of_nonneg_right hρ₁ hrk.le).trans hp₁_inf_half) hp₂_cb
    ((mul_le_mul_of_nonneg_right hρ₁ hrk.le).trans hp₂_inf_half)
  rw [hmin_eq] at hle_amp
  linarith [(abs_le.mp hnorm_diff).1]

lemma scaleJumpAmp_le_of_slab {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x ν z : EuclideanSpace ℝ (Fin (n + 1))} {k : ℕ} {ρ₁ ρ₂ U₀ δ_err : ℝ}
    (hzx : dist z x ≤ 16 * tenScale k) (hρ : ρ₂ ≤ ρ₁) (hδ_nn : 0 ≤ δ_err)
    (hmono : ∀ p₁ ∈ Metric.closedBall x (19 * tenScale k),
      ρ₂ * tenScale k ≤ Metric.infDist p₁ E →
      ∀ p₂ ∈ Metric.closedBall x (19 * tenScale k),
        ρ₂ * tenScale k ≤ Metric.infDist p₂ E →
        ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤
          ‖rieszDiff n (μH[n].restrict E) (x + (50 * tenScale k) • ν)
            (x + (-(50 * tenScale k)) • ν)‖ + δ_err) :
    scaleJumpAmp n E ρ₁ U₀ k z ≤
      ‖rieszDiff n (μH[n].restrict E) (x + (50 * tenScale k) • ν)
        (x + (-(50 * tenScale k)) • ν)‖ + δ_err := by
  have hrk : 0 < tenScale k := tenScale_pos k
  refine scaleJumpAmp_le (by positivity) fun p₁ hp₁B hp₁i p₂ hp₂B hp₂i ↦ ?_
  have hp₁x : p₁ ∈ Metric.closedBall x (19 * tenScale k) :=
    Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hp₁B, dist_triangle p₁ z x])
  have hp₂x : p₂ ∈ Metric.closedBall x (19 * tenScale k) :=
    Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hp₂B, dist_triangle p₂ z x])
  have hp₁i' : ρ₂ * tenScale k ≤ Metric.infDist p₁ E :=
    (mul_le_mul_of_nonneg_right hρ hrk.le).trans hp₁i
  have hp₂i' : ρ₂ * tenScale k ≤ Metric.infDist p₂ E :=
    (mul_le_mul_of_nonneg_right hρ hrk.le).trans hp₂i
  exact (min_le_right _ _).trans (hmono p₁ hp₁x hp₁i' p₂ hp₂x hp₂i')

end SlabAndScaleJump

section FlatTreeAndDrop

/-- Single-node predicate for a Corona tree rooted at `(k₀, x₀)` with normal `ν₀`. -/
def GoodTreeNode {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (k₀ : ℕ) (x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (L_big M_big : ℕ) (η_small ε₂ δ_V : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  k₀ ≤ k ∧ q ∈ H.net k ∧ H.ancUp k₀ k q = x₀ ∧
    wideShellEnergy n E q (tenScale k) L_big M_big ≤ η_small ∧
    IsBilateralFlatWith E q (10 * tenScale k) ε₂ ∧
    ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
      (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ δ_V ∧
    ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
      (x₀ + (-(50 * tenScale k₀)) • ν₀)‖ ≤ δ_V

/-- Ancestor-closed tree membership predicate generated by `GoodTreeNode`. -/
def CoronaTreeMem {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (k₀ : ℕ) (x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (L_big M_big : ℕ) (η_small ε₂ δ_V : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  k₀ ≤ k ∧ q ∈ H.net k ∧ H.ancUp k₀ k q = x₀ ∧
    ∀ j : ℕ, k₀ ≤ j → j ≤ k →
      GoodTreeNode H E k₀ x₀ ν₀ L_big M_big η_small ε₂ δ_V j (H.ancUp j k q)

/-- Inductive normal snap-back on `CoronaTreeMem`: every tree node `(k, q)` carries a slab normal
`ν_q` with `‖ν_q - ν₀‖ ≤ α / 2`. -/
lemma coronaTreeMem_slab_and_angle {C : ℝ} (hn : 1 ≤ n)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {H : NetHierarchy K}
    (hE : IsADRegularSetWith n C E) (hKE : K ⊆ E)
    {k₀ L_big M_big : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {η_small ε₂ α ε_slab δ_V δ_err ρ₂ L₀ : ℝ}
    (hν₀ : ‖ν₀‖ = 1) (hε₂_nn : 0 ≤ ε₂) (hε₂_slab : 20 * ε₂ ≤ ε_slab)
    (hα_pos : 0 < α) (hα_small : 100 * α ≤ 1) (hε_slab_α : 2000 * ε_slab ≤ α)
    (hρ₂_le : ρ₂ ≤ α) (hL₀_pos : 0 < L₀) (_hδ_err_nn : 0 ≤ δ_err) (hδ_err_L₀ : 2 * δ_err ≤ L₀)
    (hsnap : (8 / 5 : ℝ) * ε_slab + 2 * δ_err + 8 * (δ_V + δ_err) / L₀ ≤ α / 2)
    (hroot_slab : ∀ y ∈ E ∩ Metric.closedBall x₀ (81 * tenScale k₀),
      |⟪y - x₀, ν₀⟫| ≤ 10 * ε_slab * tenScale k₀)
    (hthm1 : ∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))),
      k₀ ≤ k → q ∈ H.net k →
      wideShellEnergy n E q (tenScale k) L_big M_big ≤ η_small →
      ∀ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 →
        (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν⟫| ≤ 10 * ε_slab * tenScale k) →
        let μ := μH[n].restrict E
        let r := tenScale k
        let w := rieszDiff n μ (q + (50 * r) • ν) (q + (-(50 * r)) • ν)
        (∀ z ∈ Metric.closedBall q (79 * r), (10 * ε_slab + ρ₂) * r ≤ ⟪z - q, ν⟫ →
          ‖rieszDiff n μ z (q + (50 * r) • ν)‖ ≤ δ_err) ∧
        (∀ z ∈ Metric.closedBall q (79 * r), ⟪z - q, ν⟫ ≤ -((10 * ε_slab + ρ₂) * r) →
          ‖rieszDiff n μ z (q + (-(50 * r)) • ν)‖ ≤ δ_err) ∧
        L₀ - δ_err ≤ ⟪w, ν⟫ ∧
        ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5 : ℝ) * ε_slab + δ_err) :
    ∀ k q, CoronaTreeMem H E k₀ x₀ ν₀ L_big M_big η_small ε₂ δ_V k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)),
        ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α / 2 ∧
        ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * ε_slab * tenScale k := by
  intro k q hmem
  have hk_ge : k₀ ≤ k := hmem.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
  clear hk_ge
  induction m generalizing q with
  | zero =>
    have hq_eq : q = x₀ := by
      have h1 := hmem.2.2.1
      rwa [add_zero, H.ancUp_self] at h1
    subst hq_eq
    refine ⟨ν₀, hν₀, by rw [sub_self, norm_zero]; positivity, hroot_slab⟩
  | succ m ih =>
    set k := k₀ + m
    set p := H.parent k q
    have hq_net : q ∈ H.net (k + 1) := hmem.2.1
    have hp_anc : H.ancUp k (k + 1) q = p := by
      change H.ancestor k (k + 1 - k) q = H.parent k q
      rw [Nat.add_sub_cancel_left, H.ancestor_one]
    have hp_mem : CoronaTreeMem H E k₀ x₀ ν₀ L_big M_big η_small ε₂ δ_V k p := by
      refine ⟨Nat.le_add_right k₀ m, H.parent_mem k q hq_net, ?_, fun j hj1 hj2 ↦ ?_⟩
      · rw [← hp_anc, H.ancUp_trans (Nat.le_add_right k₀ m) (Nat.le_succ k) q]
        exact hmem.2.2.1
      · rw [← hp_anc, H.ancUp_trans hj2 (Nat.le_succ k) q]
        exact hmem.2.2.2 j hj1 (hj2.trans (Nat.le_succ k))
    obtain ⟨ν_p, hν_p, hν_p_ang, hν_p_slab⟩ := ih p hp_mem
    have hp_good := hp_mem.2.2.2 k (Nat.le_add_right k₀ m) le_rfl
    rw [H.ancUp_self] at hp_good
    have hq_good := hmem.2.2.2 (k₀ + (m + 1)) (Nat.le_add_right k₀ (m + 1)) le_rfl
    rw [H.ancUp_self] at hq_good
    have hrk : 0 < tenScale (k + 1) := tenScale_pos (k + 1)
    have h10r : tenScale k = 10 * tenScale (k + 1) := by rw [tenScale_succ]; ring
    have hdist_qp : dist q p < 10 * tenScale (k + 1) := by
      rw [← h10r]; exact H.parent_dist_lt k q hq_net
    have hflat_p : IsBilateralFlatWith E p (10 * (10 * tenScale (k + 1))) ε₂ := by
      rw [← h10r]; exact hp_good.2.2.2.2.1
    have hslab_p' : ∀ y ∈ E ∩ Metric.closedBall p (81 * (10 * tenScale (k + 1))),
        |⟪y - p, ν_p⟫| ≤ 10 * ε_slab * (10 * tenScale (k + 1)) := by
      rw [← h10r]; exact hν_p_slab
    obtain ⟨ν_q, hν_q, hν_q_p, _, hν_q_slab⟩ :=
      slab_child_of_parent_flat hrk (hKE (H.subset (k + 1) hq_net)) hdist_qp
        hε₂_nn hε₂_slab (by linarith) hν_p hslab_p' hflat_p
    -- Snap-back `‖ν_q - ν₀‖ ≤ α / 2` via Theorem 1 at `(k + 1, q, ν_q)` and `(k₀, x₀, ν₀)`
    have hν_q_rough : ‖ν_q - ν₀‖ ≤ α / 2 + 8 * ε_slab := by
      have htri : ‖ν_q - ν₀‖ ≤ ‖ν_q - ν_p‖ + ‖ν_p - ν₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ν_q - ν_p) (ν_p - ν₀)
      linarith
    have hip_q0 : (1 / 2 : ℝ) ≤ ⟪ν₀, ν_q⟫ := by
      have hsq : ‖ν_q - ν₀‖ ^ 2 = 2 - 2 * ⟪ν₀, ν_q⟫ := by
        rw [norm_sub_sq_real, hν_q, hν₀, real_inner_comm]; ring
      nlinarith [hν_q_rough, norm_nonneg (ν_q - ν₀)]
    have hroot_good := hmem.2.2.2 k₀ le_rfl (Nat.le_add_right k₀ (m + 1))
    rw [hmem.2.2.1] at hroot_good
    obtain ⟨_, _, hL₀_root, hdir_root⟩ :=
      hthm1 k₀ x₀ le_rfl hroot_good.2.1 hroot_good.2.2.2.1 ν₀ hν₀ hroot_slab
    obtain ⟨hc_pos_q, hc_neg_q, hL₀_q, hdir_q⟩ :=
      hthm1 (k + 1) q (Nat.le_add_right k₀ (m + 1)) hq_net hq_good.2.2.2.1 ν_q hν_q hν_q_slab
    set μ := μH[n].restrict E
    set r_q := tenScale (k + 1)
    set r₀ := tenScale k₀
    have hr₀ : 0 < r₀ := tenScale_pos k₀
    set w_q := rieszDiff n μ (q + (50 * r_q) • ν_q) (q + (-(50 * r_q)) • ν_q)
    set w₀ := rieszDiff n μ (x₀ + (50 * r₀) • ν₀) (x₀ + (-(50 * r₀)) • ν₀)
    have hz_pos_in : q + (50 * r_q) • ν₀ ∈ Metric.closedBall q (79 * r_q) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hν₀, mul_one]; linarith
    have hz_neg_in : q + (-(50 * r_q)) • ν₀ ∈ Metric.closedBall q (79 * r_q) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hν₀, mul_one]; linarith
    have hc1 := hc_pos_q (q + (50 * r_q) • ν₀) hz_pos_in (by
      rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith)
    have hc2 := hc_neg_q (q + (-(50 * r_q)) • ν₀) hz_neg_in (by
      rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith)
    -- InfDist positivity for the six points used in the cocycle
    have hinf_of_slab : ∀ {c u : EuclideanSpace ℝ (Fin (n + 1))} {rad : ℝ}, 0 < rad → ‖u‖ = 1 →
        (∀ y ∈ E ∩ Metric.closedBall c (81 * rad), |⟪y - c, u⟫| ≤ 10 * ε_slab * rad) →
        ∀ w, dist w c ≤ 60 * rad → 10 * rad ≤ |⟪w - c, u⟫| →
        0 < Metric.infDist w E := by
      intro c u rad hrad hu hsl w hwc hwa
      refine lt_of_lt_of_le (show 0 < rad by exact hrad)
        ((Metric.le_infDist ⟨q, hKE (H.subset (k + 1) hq_net)⟩).mpr fun y hyE ↦ ?_)
      by_cases hy81 : y ∈ Metric.closedBall c (81 * rad)
      · have hy_s := hsl y ⟨hyE, hy81⟩
        have hlip : |⟪w - c, u⟫ - ⟪y - c, u⟫| ≤ dist w y := by
          rw [← inner_sub_left, show (w - c) - (y - c) = w - y by abel]
          simpa [hu, dist_eq_norm] using abs_real_inner_le_norm (w - y) u
        nlinarith [abs_sub_abs_le_abs_sub ⟪w - c, u⟫ ⟪y - c, u⟫]
      · rw [Metric.mem_closedBall, not_le] at hy81
        linarith [dist_triangle y w c, dist_comm w y]
    have hinf_q0_pos : 0 < Metric.infDist (q + (50 * r_q) • ν₀) E :=
      hinf_of_slab hrk hν_q hν_q_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          hν₀, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left]
        exact le_trans (by nlinarith) (le_abs_self _))
    have hinf_q0_neg : 0 < Metric.infDist (q + (-(50 * r_q)) • ν₀) E :=
      hinf_of_slab hrk hν_q hν_q_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity), hν₀, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left]
        exact (by nlinarith : 10 * r_q ≤ -(-(50 * r_q) * ⟪ν₀, ν_q⟫)).trans (neg_le_abs _))
    have hinf_qq_pos : 0 < Metric.infDist (q + (50 * r_q) • ν_q) E :=
      hinf_of_slab hrk hν_q hν_q_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          hν_q, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
          mul_one, abs_of_pos (by positivity)]; linarith)
    have hinf_qq_neg : 0 < Metric.infDist (q + (-(50 * r_q)) • ν_q) E :=
      hinf_of_slab hrk hν_q hν_q_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity), hν_q, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
          mul_one, abs_neg, abs_of_pos (by positivity)]; linarith)
    have hinf_0_pos : 0 < Metric.infDist (x₀ + (50 * r₀) • ν₀) E :=
      hinf_of_slab hr₀ hν₀ hroot_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          hν₀, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀, one_pow,
          mul_one, abs_of_pos (by positivity)]; linarith)
    have hinf_0_neg : 0 < Metric.infDist (x₀ + (-(50 * r₀)) • ν₀) E :=
      hinf_of_slab hr₀ hν₀ hroot_slab _ (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity), hν₀, mul_one]; linarith) (by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀, one_pow,
          mul_one, abs_neg, abs_of_pos (by positivity)]; linarith)
    have hw_q_mid := norm_rieszDiff_sub_rieszDiff_le hn hE
      hinf_q0_pos hinf_q0_neg hinf_qq_pos hinf_qq_neg
    have hmid_0 := norm_rieszDiff_sub_rieszDiff_le hn hE
      hinf_q0_pos hinf_q0_neg hinf_0_pos hinf_0_neg
    have hq_v1 : ‖rieszDiff n μ (q + (50 * r_q) • ν₀) (x₀ + (50 * r₀) • ν₀)‖ ≤ δ_V :=
      hq_good.2.2.2.2.2.1
    have hq_v2 : ‖rieszDiff n μ (q + (-(50 * r_q)) • ν₀) (x₀ + (-(50 * r₀)) • ν₀)‖ ≤ δ_V :=
      hq_good.2.2.2.2.2.2
    have hw_diff : ‖w_q - w₀‖ ≤ 2 * δ_V + 2 * δ_err := by
      have h1 : ‖w_q - rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀)‖ ≤
          2 * δ_err := by
        rw [norm_sub_rev]; exact hw_q_mid.trans (by linarith)
      have h2 : ‖rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀) - w₀‖ ≤ 2 * δ_V :=
        hmid_0.trans (by linarith)
      have htri : ‖w_q - w₀‖ ≤
          ‖w_q - rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀)‖ +
          ‖rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀) - w₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (w_q - rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀))
          (rieszDiff n μ (q + (50 * r_q) • ν₀) (q + (-(50 * r_q)) • ν₀) - w₀)
      linarith
    have hw_q_ge : L₀ / 2 ≤ ‖w_q‖ := by
      have hip : ⟪w_q, ν_q⟫ ≤ ‖w_q‖ := by
        simpa [hν_q, mul_one] using (le_abs_self _).trans (abs_real_inner_le_norm w_q ν_q)
      linarith
    have hw₀_ge : L₀ / 2 ≤ ‖w₀‖ := by
      have hip : ⟪w₀, ν₀⟫ ≤ ‖w₀‖ := by
        simpa [hν₀, mul_one] using (le_abs_self _).trans (abs_real_inner_le_norm w₀ ν₀)
      linarith
    have hunit_diff : ‖‖w_q‖⁻¹ • w_q - ‖w₀‖⁻¹ • w₀‖ ≤ 8 * (δ_V + δ_err) / L₀ := by
      have h1 := unit_vec_sub_le_of_vec_sub (half_pos hL₀_pos) hw_q_ge hw₀_ge
      calc ‖‖w_q‖⁻¹ • w_q - ‖w₀‖⁻¹ • w₀‖
          ≤ 2 * ‖w_q - w₀‖ / (L₀ / 2) := h1
        _ ≤ 2 * (2 * δ_V + 2 * δ_err) / (L₀ / 2) :=
            div_le_div_of_nonneg_right (by linarith) (half_pos hL₀_pos).le
        _ = 8 * (δ_V + δ_err) / L₀ := by ring
    have hν_snap : ‖ν_q - ν₀‖ ≤ α / 2 := by
      have htri1 : ‖ν_q - ν₀‖ ≤
          ‖ν_q - ‖w_q‖⁻¹ • w_q‖ + ‖‖w_q‖⁻¹ • w_q - ‖w₀‖⁻¹ • w₀‖ + ‖‖w₀‖⁻¹ • w₀ - ν₀‖ := by
        have ha := norm_add_le (ν_q - ‖w_q‖⁻¹ • w_q) (‖w_q‖⁻¹ • w_q - ‖w₀‖⁻¹ • w₀)
        have hb := norm_add_le (ν_q - ‖w₀‖⁻¹ • w₀) (‖w₀‖⁻¹ • w₀ - ν₀)
        rw [sub_add_sub_cancel] at ha hb
        linarith
      rw [norm_sub_rev ν_q (‖w_q‖⁻¹ • w_q)] at htri1
      linarith
    exact ⟨ν_q, hν_q, hν_snap, hν_q_slab⟩

/-- Fixed-scale bounded overlap of drop balls `ball (c q) rad` around Christ cube centers
`q ∈ S ⊆ H.net k` when `dist (c q) q ≤ 14 * 10^{-k}` and `rad ≤ 10^{-k}`: overlap is at most
`33 ^ (n + 1)`. -/
lemma sum_indicator_dropBall_le {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hS : S ⊆ H.net k)
    (c : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hc : ∀ q ∈ S, dist (c q) q ≤ 14 * tenScale k)
    {rad : ℝ} (hrad : rad ≤ tenScale k) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ q ∈ S, (Metric.ball (c q) rad).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      ENNReal.ofReal ((33 : ℝ) ^ (n + 1)) := by
  let near := S.filter fun q ↦
    @Decidable.decide (z ∈ Metric.ball (c q) rad) (Classical.propDecidable _)
  have hsum_eq : ∑ q ∈ S, (Metric.ball (c q) rad).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      (near.card : ℝ≥0∞) := by
    have h1 : ∑ q ∈ S, (Metric.ball (c q) rad).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
        ∑ q ∈ S, if @Decidable.decide (z ∈ Metric.ball (c q) rad) (Classical.propDecidable _)
          then (1 : ℝ≥0∞) else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hz : z ∈ Metric.ball (c q) rad
      · simp [hz]
      · simp [hz]
    rw [h1, ← Finset.sum_filter]
    simp [near]
  rw [hsum_eq]
  have hδ : 0 < tenScale k := tenScale_pos k
  have hR : 0 < 16 * tenScale k := by positivity
  have hsub : (↑near : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.closedBall z (16 * tenScale k) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    have hz : dist z (c q) < rad := Metric.mem_ball.mp (by simpa using hq.2)
    have hcq : dist (c q) q ≤ 14 * tenScale k := hc q hq.1
    rw [Metric.mem_closedBall, dist_comm]
    linarith [dist_triangle z (c q) q]
  have hsep : ∀ a ∈ near, ∀ b ∈ near, a ≠ b → tenScale k ≤ dist a b := fun a ha b hb hab ↦
    H.separated k a (hS (Finset.mem_filter.mp ha).1) b (hS (Finset.mem_filter.mp hb).1) hab
  have hcard := card_le_of_separated_subset_closedBall hR hδ hsub hsep
  have hrat : (2 * (16 * tenScale k) + tenScale k) / tenScale k = (33 : ℝ) := by
    field_simp [hδ.ne']; ring
  rw [hrat] at hcard
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

end FlatTreeAndDrop

section EscapePartition

/-- Combinatorial recursive depth-`d` stopping partition of a cube `(k, x)` for an arbitrary
stopping predicate `StopCond`: descends to children until `StopCond` holds or depth `d` is
reached. -/
noncomputable def escapeFinset {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (StopCond : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1)))
  | 0, k, x => {(k, x)}
  | d + 1, k, x =>
    (H.children k x).biUnion fun y ↦
      if @Decidable.decide (StopCond (k + 1) y) (Classical.propDecidable _) then
        {(k + 1, y)}
      else
        escapeFinset H StopCond d (k + 1) y

@[simp] lemma escapeFinset_zero {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (StopCond : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    escapeFinset H StopCond 0 k x = {(k, x)} := rfl

lemma card_escapeFinset_le {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (StopCond : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) :
    ∀ (d k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))),
      (escapeFinset H StopCond d k x).card ≤ (21 ^ (n + 1)) ^ d
  | 0, k, x => by simp
  | d + 1, k, x => by
    unfold escapeFinset
    calc ((H.children k x).biUnion _).card
        ≤ ∑ y ∈ H.children k x,
            (if @Decidable.decide (StopCond (k + 1) y) (Classical.propDecidable _) then
              ({(k + 1, y)} : Finset _)
            else escapeFinset H StopCond d (k + 1) y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ H.children k x, (21 ^ (n + 1)) ^ d := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs
          · simpa using Nat.one_le_pow d (21 ^ (n + 1)) (by positivity)
          · exact card_escapeFinset_le H StopCond d (k + 1) y
      _ = (H.children k x).card * (21 ^ (n + 1)) ^ d := by simp
      _ ≤ 21 ^ (n + 1) * (21 ^ (n + 1)) ^ d :=
          Nat.mul_le_mul_right _ (card_rieszChildren_le H k x)
      _ = (21 ^ (n + 1)) ^ (d + 1) := by rw [← pow_succ']

lemma escapeFinset_spec {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (StopCond : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) :
    ∀ (d k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))), x ∈ H.net k →
      (∀ p ∈ escapeFinset H StopCond d k x,
        k ≤ p.1 ∧ p.1 ≤ k + d ∧ p.2 ∈ H.net p.1 ∧ H.ancUp k p.1 p.2 = x ∧
        H.cube p.1 p.2 ⊆ H.cube k x ∧
        (1 ≤ d → k < p.1) ∧
        (∀ j, k < j → j < p.1 → ¬ StopCond j (H.ancUp j p.1 p.2)) ∧
        (¬ StopCond p.1 p.2 → p.1 = k + d)) ∧
      (H.cube k x = ⋃ p ∈ escapeFinset H StopCond d k x, H.cube p.1 p.2) ∧
      ((↑(escapeFinset H StopCond d k x) :
          Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        fun p ↦ H.cube p.1 p.2)
  | 0, k, x, hx => by
    refine ⟨fun p hp ↦ ?_, by simp, by simp⟩
    rw [escapeFinset_zero, Finset.mem_singleton] at hp; subst hp
    refine ⟨le_rfl, le_rfl, hx, H.ancUp_self k x, Subset.rfl, fun h ↦ by omega,
      fun j h1 h2 ↦ by omega, fun _ ↦ rfl⟩
  | d + 1, k, x, hx => by
    have hch_mem : ∀ y ∈ H.children k x, y ∈ H.net (k + 1) ∧ H.parent k y = x := fun y hy ↦
      H.mem_children_iff.mp hy
    have hch_anc : ∀ y ∈ H.children k x, H.ancUp k (k + 1) y = x := fun y hy ↦ by
      change H.ancestor k (k + 1 - k) y = x
      rw [Nat.add_sub_cancel_left, H.ancestor_one]; exact (hch_mem y hy).2
    have hch_sub : ∀ y ∈ H.children k x, H.cube (k + 1) y ⊆ H.cube k x := fun y hy ↦ by
      rw [H.cube_eq_biUnion_children k hx]; exact subset_biUnion_of_mem hy
    have hmem_prop : ∀ p ∈ escapeFinset H StopCond (d + 1) k x,
        k ≤ p.1 ∧ p.1 ≤ k + (d + 1) ∧ p.2 ∈ H.net p.1 ∧ H.ancUp k p.1 p.2 = x ∧
        H.cube p.1 p.2 ⊆ H.cube k x ∧ (1 ≤ d + 1 → k < p.1) ∧
        (∀ j, k < j → j < p.1 → ¬ StopCond j (H.ancUp j p.1 p.2)) ∧
        (¬ StopCond p.1 p.2 → p.1 = k + (d + 1)) := by
      intro p hp
      unfold escapeFinset at hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨y, hy_ch, hp_y⟩ := hp
      by_cases hst : StopCond (k + 1) y
      · simp only [hst, decide_true, ↓reduceIte, Finset.mem_singleton] at hp_y
        subst hp_y
        refine ⟨Nat.le_succ k, by omega, (hch_mem y hy_ch).1, hch_anc y hy_ch, hch_sub y hy_ch,
          fun _ ↦ Nat.lt_succ_self k, fun j hj1 hj2 ↦ by omega, fun hns ↦ (hns hst).elim⟩
      · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hp_y
        have ih := (escapeFinset_spec H StopCond d (k + 1) y (hch_mem y hy_ch).1).1 p hp_y
        obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := ih
        have hanc_kx : H.ancUp k p.1 p.2 = x := by
          rw [← H.ancUp_trans (Nat.le_succ k) h1 p.2, h4, hch_anc y hy_ch]
        refine ⟨by omega, by omega, h3, hanc_kx, h5.trans (hch_sub y hy_ch),
          fun _ ↦ by omega, fun j hj1 hj2 ↦ ?_, fun hns ↦ by have := h8 hns; omega⟩
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj1) with rfl | hjgt
        · rwa [h4]
        · exact h7 j hjgt hj2
    have hcov : H.cube k x = ⋃ p ∈ escapeFinset H StopCond (d + 1) k x, H.cube p.1 p.2 := by
      apply Subset.antisymm
      · rw [H.cube_eq_biUnion_children k hx]
        refine iUnion₂_subset fun y hy_ch ↦ ?_
        by_cases hst : StopCond (k + 1) y
        · refine subset_biUnion_of_mem
            (u := fun p : ℕ × EuclideanSpace ℝ (Fin (n + 1)) ↦ H.cube p.1 p.2)
            (x := (k + 1, y)) ?_
          rw [Finset.mem_coe]
          unfold escapeFinset
          rw [Finset.mem_biUnion]
          exact ⟨y, hy_ch, by simp [hst]⟩
        · rw [(escapeFinset_spec H StopCond d (k + 1) y (hch_mem y hy_ch).1).2.1]
          refine iUnion₂_subset fun p hp ↦
            subset_biUnion_of_mem
              (u := fun q : ℕ × EuclideanSpace ℝ (Fin (n + 1)) ↦ H.cube q.1 q.2) ?_
          rw [Finset.mem_coe]
          unfold escapeFinset
          rw [Finset.mem_biUnion]
          exact ⟨y, hy_ch, by simp [hst, hp]⟩
      · exact iUnion₂_subset fun p hp ↦ (hmem_prop p hp).2.2.2.2.1
    have hdisj :
        (↑(escapeFinset H StopCond (d + 1) k x) :
          Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        fun p ↦ H.cube p.1 p.2 := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.mem_coe] at hp₁ hp₂
      unfold escapeFinset at hp₁ hp₂
      rw [Finset.mem_biUnion] at hp₁ hp₂
      obtain ⟨y₁, hy₁, hp₁'⟩ := hp₁
      obtain ⟨y₂, hy₂, hp₂'⟩ := hp₂
      by_cases hy_eq : y₁ = y₂
      · subst hy_eq
        by_cases hst : StopCond (k + 1) y₁
        · simp only [hst, decide_true, ↓reduceIte, Finset.mem_singleton] at hp₁' hp₂'
          exact (hne (hp₁'.trans hp₂'.symm)).elim
        · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hp₁' hp₂'
          exact (escapeFinset_spec H StopCond d (k + 1) y₁ (hch_mem y₁ hy₁).1).2.2 hp₁' hp₂' hne
      · have hsub1 : H.cube p₁.1 p₁.2 ⊆ H.cube (k + 1) y₁ := by
          by_cases hst : StopCond (k + 1) y₁
          · simp only [hst, decide_true, ↓reduceIte, Finset.mem_singleton] at hp₁'
            subst hp₁'; exact Subset.rfl
          · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hp₁'
            exact ((escapeFinset_spec H StopCond d (k + 1) y₁
              (hch_mem y₁ hy₁).1).1 p₁ hp₁').2.2.2.2.1
        have hsub2 : H.cube p₂.1 p₂.2 ⊆ H.cube (k + 1) y₂ := by
          by_cases hst : StopCond (k + 1) y₂
          · simp only [hst, decide_true, ↓reduceIte, Finset.mem_singleton] at hp₂'
            subst hp₂'; exact Subset.rfl
          · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hp₂'
            exact ((escapeFinset_spec H StopCond d (k + 1) y₂
              (hch_mem y₂ hy₂).1).1 p₂ hp₂').2.2.2.2.1
        exact (H.pairwiseDisjoint_cube (k + 1) (hch_mem y₁ hy₁).1 (hch_mem y₂ hy₂).1 hy_eq).mono
          hsub1 hsub2
    exact ⟨hmem_prop, hcov, hdisj⟩

end EscapePartition

end
end MeasureTheory

