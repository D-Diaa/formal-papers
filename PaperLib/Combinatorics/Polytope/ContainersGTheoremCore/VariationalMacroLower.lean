module

public import PaperLib.Combinatorics.Tiling.Lozenge.KasteleynCorrelation
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalBoxLower
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalPatchBounds
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUniqueness
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUpperLLN
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macroscopic Variational Lower Bound and Collar-Fiber Gluing for Lozenge Tilings

Proves the macroscopic variational entropy lower bound on arbitrary (possibly non-convex) bounded
open preconnected planar regions `R ⊆ ℝ × ℝ` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. `exists_disjoint_liquid_boxes_entropy_ge`: Vitali packing of pairwise disjoint liquid squares
   around Lebesgue/differentiability points with explicit linear strict slack and affine error
   bounds capturing `lozengeEntropy R H_star - η`.
2. `exists_fiber_partition_exp_lower_bound`: embeds independent local liquid box ensembles into the
   fixed-collar dimer-covering fiber via first-hit/last-hit domain-graph walk splitting, annulus
   strict slack, near-boundary height control, interior connectedness, and Thurston reconstruction.
3. `exists_disjoint_liquid_boxes_continuumUnitHexagon`: concrete positive-entropy witness on
   `continuumUnitHexagon` at its unique variational maximizer.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Strict Liquid Slack, Square Volume, and Vitali Liquid-Box Packing -/

private noncomputable def liquidSlack (p : ℝ × ℝ) : ℝ :=
  min (1 - p.1) (min (-p.2) (p.1 + p.2)) / 2

private lemma liquidSlack_pos {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    0 < liquidSlack p := by
  rw [mem_liquidSlopeTriangle] at hp; rw [liquidSlack]
  have : 0 < 1 - p.1 := by linarith
  have : 0 < -p.2 := by linarith
  have := hp.2.2.2.2; positivity

private lemma inner_add_liquidSlack_le_asymmetricSlopeGauge {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) (d : ℝ × ℝ) :
    p.1 * d.1 + p.2 * d.2 + liquidSlack p * ‖d‖ ≤ asymmetricSlopeGauge d := by
  rw [mem_liquidSlopeTriangle] at hp
  set c := liquidSlack p
  have hc0 : 0 ≤ c := (liquidSlack_pos hp).le
  have hc1 : c ≤ (1 - p.1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hc2 : c ≤ (-p.2) / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hc3 : c ≤ (p.1 + p.2) / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hsign : ∀ t : ℝ, ∃ s : ℝ, s * t = c * |t| ∧ -c ≤ s ∧ s ≤ c := fun t ↦
    if ht : 0 ≤ t then ⟨c, by rw [abs_of_nonneg ht], by linarith, le_rfl⟩
    else ⟨-c, by rw [abs_of_neg (lt_of_not_ge ht)]; ring, le_rfl, by linarith⟩
  obtain ⟨s₁, hs₁_abs, hs₁_lo, hs₁_hi⟩ := hsign d.1
  obtain ⟨s₂, hs₂_abs, hs₂_lo, hs₂_hi⟩ := hsign d.2
  have hq : (p.1 + s₁, p.2 + s₂) ∈ closedSlopeTriangle :=
    mem_closedSlopeTriangle.mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hinner := inner_le_asymmetricSlopeGauge hq d
  have hnorm : ‖d‖ ≤ |d.1| + |d.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hmul := (mul_le_mul_of_nonneg_left hnorm hc0).trans_eq (mul_add c _ _)
  dsimp only at hinner; linarith

private lemma closedBall_eq_Icc_prod (z : ℝ × ℝ) (r : ℝ) :
    Metric.closedBall z r = Icc (z.1 - r) (z.1 + r) ×ˢ Icc (z.2 - r) (z.2 + r) := by
  ext ⟨x, y⟩
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_sub_le_iff,
    mem_prod, mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma volume_closedBall_prod (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [closedBall_eq_Icc_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, show z.1 + r - (z.1 - r) = 2 * r by ring,
    show z.2 + r - (z.2 - r) = 2 * r by ring, ← ENNReal.ofReal_mul (by linarith), sq]

private lemma volume_real_closedBall_prod (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall z r) = (2 * r) ^ 2 := by
  rw [Measure.real, volume_closedBall_prod z hr, ENNReal.toReal_ofReal (by positivity)]

private lemma fderiv_apply_eq_gradientPair {H : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ} (v : ℝ × ℝ) :
    fderiv ℝ H z v = (gradientPair H z).1 * v.1 + (gradientPair H z).2 * v.2 := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, gradientPair_fst, gradientPair_snd]
  ring

private lemma exists_radius_linear_approx {H : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hdiff : DifferentiableAt ℝ H z) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ Metric.closedBall z r₀,
      |H x - (H z + (gradientPair H z).1 * (x.1 - z.1) +
        (gradientPair H z).2 * (x.2 - z.2))| ≤ ε * ‖x - z‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.hasFDerivAt.isLittleO.bound hε)
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  have hb := hball ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hδ))
  rw [fderiv_apply_eq_gradientPair (x - z), Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hb
  simpa [sub_sub, add_assoc] using hb

/-- **Vitali liquid-box packing lemma**: given a bounded open region `R ⊆ ℝ × ℝ`, an admissible
height function `H_star` on `R`, `η > 0`, and `α > 0`, there exist finitely many pairwise disjoint
closed squares `Metric.closedBall (z i) (r i) ⊆ R` centered at differentiability points `z i ∈ R`
with liquid slope `p i := gradientPair H_star (z i) ∈ liquidSlopeTriangle`, strict slack `c i > 0`,
affine approximation error at most `(c i * α / 40) * r i` on each square, and total weighted
surface tension at least `lozengeEntropy R H_star - η`. -/
theorem exists_disjoint_liquid_boxes_entropy_ge
    {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R)
    (hH : IsAdmissibleHeight R H_star)
    {η α : ℝ} (hη : 0 < η) (hα0 : 0 < α) :
    ∃ (m : ℕ) (z : Fin m → ℝ × ℝ) (r c : Fin m → ℝ),
      Pairwise (fun i j ↦ Disjoint (Metric.closedBall (z i) (r i))
        (Metric.closedBall (z j) (r j))) ∧
      (∀ i : Fin m, 0 < r i) ∧
      (∀ i : Fin m, 0 < c i) ∧
      (∀ i : Fin m, z i ∈ R) ∧
      (∀ i : Fin m, Metric.closedBall (z i) (r i) ⊆ R) ∧
      (∀ i : Fin m, DifferentiableAt ℝ H_star (z i)) ∧
      (∀ i : Fin m, gradientPair H_star (z i) ∈ liquidSlopeTriangle) ∧
      (∀ i : Fin m, ∀ d : ℝ × ℝ,
        (gradientPair H_star (z i)).1 * d.1 + (gradientPair H_star (z i)).2 * d.2 +
          c i * ‖d‖ ≤ asymmetricSlopeGauge d) ∧
      (∀ i : Fin m, ∀ x ∈ Metric.closedBall (z i) (r i),
        |H_star x - (H_star (z i) + (gradientPair H_star (z i)).1 * (x.1 - (z i).1) +
          (gradientPair H_star (z i)).2 * (x.2 - (z i).2))| ≤ (c i * α / 40) * r i) ∧
      lozengeEntropy R H_star - η ≤
        ∑ i : Fin m, (2 * r i) ^ 2 *
          lozengeSurfaceTension (gradientPair H_star (z i)) := by
  classical
  by_cases hvol0 : volume.real R ≤ 0
  · have hvol_eq : volume R = 0 :=
      (ENNReal.toReal_eq_zero_iff (volume R)).mp (le_antisymm hvol0 ENNReal.toReal_nonneg)
        |>.resolve_right hbdd.measure_lt_top.ne
    have hent0 : lozengeEntropy R H_star = 0 := by
      rw [lozengeEntropy_def, Measure.restrict_eq_zero.mpr hvol_eq, integral_zero_measure]
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hent0, hη.le]⟩
  have hvol_pos : 0 < volume.real R := lt_of_not_ge hvol0
  let g : (ℝ × ℝ) → ℝ := fun z ↦ lozengeSurfaceTension (gradientPair H_star z)
  let f : (ℝ × ℝ) → ℝ := R.indicator g
  have hg_int : IntegrableOn g R volume :=
    integrableOn_lozengeSurfaceTension_gradientPair hbdd H_star
  have hf_int : Integrable f volume := (integrable_indicator_iff hopen.measurableSet).mpr hg_int
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  let S_leb : Set (ℝ × ℝ) :=
    {z | Tendsto (fun r ↦ ⨍ y in Metric.closedBall z r, f y ∂volume) (𝓝[>] 0) (𝓝 (f z))}
  have hS_leb_ae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ S_leb := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (ℝ × ℝ)))
      hf_int.locallyIntegrable 1] with z hz
    exact hz (fun _ ↦ z) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact Metric.mem_closedBall_self (by simpa using hr.le))
  let L : Set (ℝ × ℝ) :=
    {z ∈ R | DifferentiableAt ℝ H_star z ∧ gradientPair H_star z ∈ liquidSlopeTriangle ∧ z ∈ S_leb}
  set η₁ : ℝ := η / (4 * volume.real R)
  have hη₁ : 0 < η₁ := by positivity
  let t : Set ((ℝ × ℝ) × ℝ) :=
    {a | a.1 ∈ L ∧ 0 < a.2 ∧ Metric.closedBall a.1 a.2 ⊆ R ∧
      (∀ x ∈ Metric.closedBall a.1 a.2,
        |H_star x - (H_star a.1 + (gradientPair H_star a.1).1 * (x.1 - a.1.1) +
          (gradientPair H_star a.1).2 * (x.2 - a.1.2))| ≤
          (liquidSlack (gradientPair H_star a.1) * α / 40) * a.2) ∧
      ∫ y in Metric.closedBall a.1 a.2, g y ≤ (2 * a.2) ^ 2 * (g a.1 + η₁)}
  have hfine : ∀ x ∈ L, ∀ ε > (0 : ℝ), ∃ a ∈ t, a.2 ≤ ε ∧ a.1 = x := by
    intro x ⟨hxR, hxdiff, hxliq, hxleb⟩ ε hε
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hopen x hxR
    have hcl₁ : Metric.closedBall x (r₁ / 2) ⊆ R :=
      (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball₁
    have hslack_pos : 0 < liquidSlack (gradientPair H_star x) * α / 40 := by
      have := liquidSlack_pos hxliq; positivity
    obtain ⟨r₂, hr₂, hlin⟩ := exists_radius_linear_approx hxdiff hslack_pos
    obtain ⟨r₃, hr₃, hr₃_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (hxleb.eventually (gt_mem_nhds (by linarith : f x < f x + η₁)))
    let r₀ : ℝ := min ε (min (r₁ / 2) (min r₂ r₃))
    have hr₀_pos : 0 < r₀ := lt_min hε (lt_min (half_pos hr₁) (lt_min hr₂ hr₃))
    have hsubR : Metric.closedBall x r₀ ⊆ R :=
      (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))).trans hcl₁
    have havg_lt : ⨍ y in Metric.closedBall x r₀, f y ∂volume < g x + η₁ := by
      simpa [f, Set.indicator_of_mem hxR] using
        hr₃_sub ⟨hr₀_pos, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hint_eq : ∫ y in Metric.closedBall x r₀, f y = ∫ y in Metric.closedBall x r₀, g y :=
      setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ Set.indicator_of_mem (hsubR hy) g
    have hint_le : ∫ y in Metric.closedBall x r₀, g y ≤ (2 * r₀) ^ 2 * (g x + η₁) := by
      have hpos2 : 0 < (2 * r₀) ^ 2 := by positivity
      rw [setAverage_eq, hint_eq, volume_real_closedBall_prod x hr₀_pos.le, smul_eq_mul] at havg_lt
      have := (mul_lt_mul_iff_right₀ hpos2).mpr havg_lt
      rw [← mul_assoc, mul_inv_cancel₀ hpos2.ne', one_mul] at this; linarith
    refine ⟨(x, r₀), ⟨⟨hxR, hxdiff, hxliq, hxleb⟩, hr₀_pos, hsubR, fun y hy ↦ ?_, hint_le⟩,
      min_le_left _ _, rfl⟩
    have h1 := hlin y (Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hy)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) hslack_pos.le)
  obtain ⟨u, hu_sub, hu_cnt, hu_disj, hu_ae⟩ :=
    Vitali.exists_disjoint_covering_ae (volume : Measure (ℝ × ℝ)) L t 9 Prod.snd Prod.fst
      (fun a ↦ Metric.closedBall a.1 a.2) (fun _ _ ↦ Subset.rfl)
      (fun a ha ↦ by
        rw [volume_closedBall_prod a.1 (by linarith [ha.2.1]), volume_closedBall_prod a.1 ha.2.1.le,
          show (2 * (3 * a.2)) ^ 2 = 9 * (2 * a.2) ^ 2 by ring,
          ENNReal.ofReal_mul (by norm_num)]
        simp)
      (fun a ha ↦ ⟨a.1, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self ha.2.1)⟩)
      (fun _ _ ↦ Metric.isClosed_closedBall) hfine
  let U : Set (ℝ × ℝ) := ⋃ a ∈ u, Metric.closedBall a.1 a.2
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion hu_cnt fun _ _ ↦ measurableSet_closedBall
  have hU_sub : U ⊆ R := iUnion₂_subset fun a ha ↦ (hu_sub ha).2.2.1
  have hent_eq_U : lozengeEntropy R H_star = ∫ y in U, g y := by
    rw [lozengeEntropy_def]
    have hdiff_zero : ∫ y in R \ U, g y = 0 := by
      refine integral_eq_zero_of_ae ?_
      have h3 : ∀ᵐ y ∂(volume.restrict (R \ U)), y ∉ L \ U := by
        rw [ae_iff]; push Not
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans hu_ae.le) bot_le
      filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
          (hH.ae_differentiableAt hopen),
        ae_mono (Measure.restrict_mono sdiff_subset le_rfl) (ae_restrict_of_ae hS_leb_ae),
        ae_restrict_mem (hopen.measurableSet.diff hU_meas), h3] with y hydiff hyleb hyRU hyLU
      exact lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle fun hliq ↦
        hyLU ⟨⟨hyRU.1, hydiff, hliq, hyleb⟩, hyRU.2⟩
    have hsplit := setIntegral_union disjoint_sdiff_self_right
      (hopen.measurableSet.diff hU_meas) (hg_int.mono_set hU_sub) (hg_int.mono_set sdiff_subset)
    rwa [union_sdiff_cancel hU_sub, hdiff_zero, add_zero] at hsplit
  have hhasSum : HasSum (fun a : u ↦ ∫ y in Metric.closedBall a.1.1 a.1.2, g y)
      (lozengeEntropy R H_star) := by
    rw [hent_eq_U]
    have hU_eq : U = ⋃ a : u, Metric.closedBall a.1.1 a.1.2 := by ext y; simp [U]
    rw [hU_eq]
    have : Countable u := hu_cnt.to_subtype
    exact hasSum_integral_iUnion (fun _ ↦ measurableSet_closedBall)
      (fun a b hab ↦ hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
      (hg_int.mono_set (hU_eq ▸ hU_sub))
  obtain ⟨F, hF⟩ := (hhasSum.eventually (lt_mem_nhds (by linarith :
    lozengeEntropy R H_star - η / 2 < lozengeEntropy R H_star))).exists
  have hsum_le : ∑ a ∈ F, ∫ y in Metric.closedBall a.1.1 a.1.2, g y ≤
      (∑ a ∈ F, (2 * a.1.2) ^ 2 * g a.1.1) + η₁ * ∑ a ∈ F, (2 * a.1.2) ^ 2 := by
    calc ∑ a ∈ F, ∫ y in Metric.closedBall a.1.1 a.1.2, g y
        ≤ ∑ a ∈ F, (2 * a.1.2) ^ 2 * (g a.1.1 + η₁) :=
          Finset.sum_le_sum fun a _ ↦ (hu_sub a.2).2.2.2.2
      _ = (∑ a ∈ F, (2 * a.1.2) ^ 2 * g a.1.1) + η₁ * ∑ a ∈ F, (2 * a.1.2) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvol_sum_le : ∑ a ∈ F, (2 * a.1.2) ^ 2 ≤ volume.real R := by
    have hmeas_eq := measure_biUnion_finset (μ := (volume : Measure (ℝ × ℝ)))
      (fun a (_ : a ∈ (F : Set u)) b (_ : b ∈ (F : Set u)) hab ↦
        hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
      (fun _ _ ↦ measurableSet_closedBall)
    have hle_enn : ∑ a ∈ F, volume (Metric.closedBall a.1.1 a.1.2) ≤ volume R :=
      hmeas_eq ▸ measure_mono (iUnion₂_subset fun a _ ↦ (hu_sub a.2).2.2.1)
    have hfin : ∀ a ∈ F, volume (Metric.closedBall a.1.1 a.1.2) ≠ ⊤ := fun a _ ↦ by
      rw [volume_closedBall_prod a.1.1 (hu_sub a.2).2.1.le]; exact ENNReal.ofReal_ne_top
    calc ∑ a ∈ F, (2 * a.1.2) ^ 2
        = ∑ a ∈ F, (volume (Metric.closedBall a.1.1 a.1.2)).toReal :=
          Finset.sum_congr rfl fun a _ ↦
            (volume_real_closedBall_prod a.1.1 (hu_sub a.2).2.1.le).symm
      _ = (∑ a ∈ F, volume (Metric.closedBall a.1.1 a.1.2)).toReal := (ENNReal.toReal_sum hfin).symm
      _ ≤ volume.real R := ENNReal.toReal_mono hbdd.measure_lt_top.ne hle_enn
  have hη₁_mul : η₁ * ∑ a ∈ F, (2 * a.1.2) ^ 2 ≤ η / 4 :=
    (mul_le_mul_of_nonneg_left hvol_sum_le hη₁.le).trans_eq (by dsimp only [η₁]; field_simp)
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ (e i).1.1.1, fun i ↦ (e i).1.1.2,
    fun i ↦ liquidSlack (gradientPair H_star (e i).1.1.1),
    fun i j hij ↦ hu_disj (e i).1.2 (e j).1.2 fun h ↦
      hij (e.injective (Subtype.ext (Subtype.ext h))),
    fun i ↦ (hu_sub (e i).1.2).2.1, fun i ↦ liquidSlack_pos (hu_sub (e i).1.2).1.2.2.1,
    fun i ↦ (hu_sub (e i).1.2).1.1, fun i ↦ (hu_sub (e i).1.2).2.2.1,
    fun i ↦ (hu_sub (e i).1.2).1.2.1, fun i ↦ (hu_sub (e i).1.2).1.2.2.1,
    fun i d ↦ inner_add_liquidSlack_le_asymmetricSlopeGauge (hu_sub (e i).1.2).1.2.2.1 d,
    fun i x hx ↦ (hu_sub (e i).1.2).2.2.2.1 x hx, ?_⟩
  rw [show ∑ i : Fin F.card, (2 * (e i).1.1.2) ^ 2 *
      lozengeSurfaceTension (gradientPair H_star (e i).1.1.1) =
      ∑ a ∈ F, (2 * a.1.2) ^ 2 * g a.1.1 by
    rw [← Finset.sum_attach F]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl]
  linarith

/-! ### 2. Local Domain-Graph Walk-Cost Extension and Walk Splitting Lemmas -/

private def LocalDomainAdj (D : LozengeDomain) (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧
    ((∃ w ∈ D.whiteTriangles, u ∈ whiteTriangleVertices w ∧ v ∈ whiteTriangleVertices w) ∨
      (∃ b ∈ D.blueTriangles, u ∈ blueTriangleVertices b ∧ v ∈ blueTriangleVertices b))

private lemma localDomainAdj_symm {D : LozengeDomain} {u v : ℤ × ℤ}
    (h : LocalDomainAdj D u v) : LocalDomainAdj D v u :=
  ⟨h.1.symm, h.2.imp (fun ⟨w, hw, hu, hv⟩ ↦ ⟨w, hw, hv, hu⟩)
    (fun ⟨b, hb, hu, hv⟩ ↦ ⟨b, hb, hv, hu⟩)⟩

private lemma localDomainAdj_mem_vertices {D : LozengeDomain} {u v : ℤ × ℤ}
    (h : LocalDomainAdj D u v) : u ∈ D.vertices ∧ v ∈ D.vertices :=
  h.2.elim (fun ⟨_, hw, hu, hv⟩ ↦ ⟨D.subset_vertices_of_mem_white hw hu,
      D.subset_vertices_of_mem_white hw hv⟩)
    (fun ⟨_, hb, hu, hv⟩ ↦ ⟨D.subset_vertices_of_mem_blue hb hu,
      D.subset_vertices_of_mem_blue hb hv⟩)

private lemma localDomainAdj_triangularAdj {D : LozengeDomain} {u v : ℤ × ℤ}
    (h : LocalDomainAdj D u v) : triangularLatticeGraph.Adj u v :=
  h.2.elim (fun ⟨_, _, hu, hv⟩ ↦ whiteTriangleVertices_pairwise_adj hu hv h.1)
    (fun ⟨_, _, hu, hv⟩ ↦ blueTriangleVertices_pairwise_adj hu hv h.1)

private def localDomainGraph (D : LozengeDomain) : SimpleGraph (ℤ × ℤ) where
  Adj := LocalDomainAdj D
  symm := ⟨fun _ _ h ↦ localDomainAdj_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma isDiscreteHeightOn_of_adj_local {V : Set (ℤ × ℤ)} {H : (ℤ × ℤ) → ℤ}
    (hb : ∀ u ∈ V, ∀ v ∈ V, triangularLatticeGraph.Adj u v →
      H u - H v ≤ discreteAsymGauge (u - v)) : IsDiscreteHeightOn V H := by
  rw [isDiscreteHeightOn_iff]
  intro v hv
  have step : ∀ d : ℤ × ℤ, triangularNorm d = 1 →
      discreteAsymGauge d = 1 → discreteAsymGauge (-d) = 0 →
      v + d ∈ V → H (v + d) - H v = 0 ∨ H (v + d) - H v = 1 := fun d hn hd1 hd0 hvd ↦ by
    have hadj : triangularLatticeGraph.Adj (v + d) v := by
      rw [triangularLatticeGraph_adj, triangularDist_def, add_sub_cancel_left]; exact hn
    have h1 := hb (v + d) hvd v hv hadj; have h2 := hb v hv (v + d) hvd hadj.symm
    rw [add_sub_cancel_left, hd1] at h1; rw [sub_add_cancel_left, hd0] at h2; omega
  exact ⟨step (1, 0) (by decide) discreteAsymGauge_one_zero discreteAsymGauge_neg_one_zero,
    step (0, -1) (by decide) discreteAsymGauge_zero_neg_one discreteAsymGauge_zero_one,
    step (1, 1) (by decide) discreteAsymGauge_one_one discreteAsymGauge_neg_one_neg_one⟩

private lemma isDomainHeight_iff_localDomainAdj {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ} :
    IsDomainHeight D H ↔
      ∀ u v : ℤ × ℤ, LocalDomainAdj D u v → H u - H v ≤ discreteAsymGauge (u - v) := by
  rw [isDomainHeight_iff]
  refine ⟨fun hH u v hadj ↦ ?_, fun hb ↦
    ⟨fun w hw ↦ isDiscreteHeightOn_of_adj_local fun u hu v hv hadj ↦
        hb u v ⟨hadj.ne, Or.inl ⟨w, hw, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩⟩,
      fun b hb' ↦ isDiscreteHeightOn_of_adj_local fun u hu v hv hadj ↦
        hb u v ⟨hadj.ne, Or.inr ⟨b, hb', Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩⟩⟩⟩
  rcases hadj.2 with ⟨w, hw, hu, hv⟩ | ⟨b, hb, hu, hv⟩
  · have hr := (hH.1 w hw).sub_le_asymmetricSlopeGauge_of_adj (Finset.mem_coe.mpr hu)
      (Finset.mem_coe.mpr hv) (localDomainAdj_triangularAdj hadj)
    rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge] at hr; exact_mod_cast hr
  · have hr := (hH.2 b hb).sub_le_asymmetricSlopeGauge_of_adj (Finset.mem_coe.mpr hu)
      (Finset.mem_coe.mpr hv) (localDomainAdj_triangularAdj hadj)
    rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge] at hr; exact_mod_cast hr

private def walkAsymCost {D : LozengeDomain} :
    ∀ {v u : ℤ × ℤ}, (localDomainGraph D).Walk v u → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q => (discreteAsymGauge (y - x)).toNat + walkAsymCost q

private lemma walkAsymCost_append {D : LozengeDomain} {v w u : ℤ × ℤ}
    (p : (localDomainGraph D).Walk v w) (q : (localDomainGraph D).Walk w u) :
    walkAsymCost (p.append q) = walkAsymCost p + walkAsymCost q := by
  induction p with
  | nil => simp [walkAsymCost]
  | cons _ _ ih => simp [walkAsymCost, ih, add_assoc]

private lemma discreteAsymGauge_le_walkAsymCost {D : LozengeDomain} {v u : ℤ × ℤ}
    (p : (localDomainGraph D).Walk v u) :
    discreteAsymGauge (u - v) ≤ (walkAsymCost p : ℤ) := by
  induction p with
  | nil => simp [walkAsymCost]
  | @cons x y z _ _ ih =>
    have htri := discreteAsymGauge_add_le (z - y) (y - x)
    rw [show (z - y) + (y - x) = z - x by abel] at htri
    simp only [walkAsymCost, Nat.cast_add, Int.toNat_of_nonneg (discreteAsymGauge_nonneg (y - x))]
    omega

private lemma isDomainHeight_sub_le_walkAsymCost {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDomainHeight D H) {v u : ℤ × ℤ} (p : (localDomainGraph D).Walk v u) :
    H u - H v ≤ (walkAsymCost p : ℤ) := by
  induction p with
  | nil => simp [walkAsymCost]
  | @cons x y z hxy _ ih =>
    have hstep := (isDomainHeight_iff_localDomainAdj.mp hH) y x (localDomainAdj_symm hxy)
    simp only [walkAsymCost, Nat.cast_add, Int.toNat_of_nonneg (discreteAsymGauge_nonneg (y - x))]
    omega

private lemma exists_boundary_reachable_local (D : LozengeDomain) {x : ℤ × ℤ}
    (hx : x ∈ D.vertices) : ∃ v ∈ D.boundaryVertices, (localDomainGraph D).Reachable v x := by
  classical
  by_contra hnone; push Not at hnone
  let S : Finset (ℤ × ℤ) :=
    D.vertices.filter fun u ↦ ∀ v ∈ D.boundaryVertices, ¬ (localDomainGraph D).Reachable v u
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S Prod.fst ⟨x, Finset.mem_filter.mpr ⟨hx, hnone⟩⟩
  obtain ⟨hmV, hmNo⟩ := Finset.mem_filter.mp hmS
  have hint : D.IsInteriorVertex m := by_contra fun hnot ↦
    hmNo m (LozengeDomain.mem_boundaryVertices.mpr ⟨hmV, hnot⟩) (SimpleGraph.Reachable.refl m)
  have hm1_in_w : (m.1 + 1, m.2) ∈ whiteTriangleVertices m :=
    mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))
  have hadj : LocalDomainAdj D m (m.1 + 1, m.2) :=
    ⟨by intro h; have := congrArg Prod.fst h; simp at this,
      Or.inl ⟨m, hint.1, mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)), hm1_in_w⟩⟩
  have hle := hmax (m.1 + 1, m.2) (Finset.mem_filter.mpr
    ⟨D.subset_vertices_of_mem_white hint.1 hm1_in_w,
      fun v hv hr ↦ hmNo v hv (hr.trans (SimpleGraph.Adj.reachable (localDomainAdj_symm hadj)))⟩)
  simp at hle

private noncomputable def walkDist (D : LozengeDomain) (u v : ℤ × ℤ) : ℕ∞ :=
  ⨅ (p : (localDomainGraph D).Walk v u), (walkAsymCost p : ℕ∞)

private lemma exists_isDomainHeight_extending_of_walkCost
    (D : LozengeDomain) {S : Finset (ℤ × ℤ)} {g : (ℤ × ℤ) → ℤ}
    (hbd : D.boundaryVertices ⊆ S)
    (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ (p : (localDomainGraph D).Walk v u),
      g u - g v ≤ (walkAsymCost p : ℤ)) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDomainHeight D H ∧ ∀ u ∈ S, H u = g u := by
  classical
  let Rset : (ℤ × ℤ) → Finset (ℤ × ℤ) :=
    fun x ↦ S.filter fun v ↦ (localDomainGraph D).Reachable v x
  let H : (ℤ × ℤ) → ℤ := fun x ↦
    if h : (Rset x).Nonempty then
      (Rset x).inf' h fun v ↦ g v + ((walkDist D x v).toNat : ℤ)
    else g x
  have hR_ne : ∀ {x}, x ∈ D.vertices → (Rset x).Nonempty := fun hx ↦
    let ⟨v, hv, hr⟩ := exists_boundary_reachable_local D hx
    ⟨v, Finset.mem_filter.mpr ⟨hbd hv, hr⟩⟩
  refine ⟨H, isDomainHeight_iff_localDomainAdj.mpr fun x y hadj ↦ ?_, fun u hu ↦ ?_⟩
  · have ⟨hxV, hyV⟩ := localDomainAdj_mem_vertices hadj
    have hRx := hR_ne hxV; have hRy := hR_ne hyV
    obtain ⟨v, hvRy, hHy⟩ :=
      Finset.exists_mem_eq_inf' hRy (fun v ↦ g v + ((walkDist D y v).toNat : ℤ))
    obtain ⟨hvS, hvy⟩ := Finset.mem_filter.mp hvRy
    have hvRx : v ∈ Rset x := Finset.mem_filter.mpr
      ⟨hvS, hvy.trans (SimpleGraph.Adj.reachable (localDomainAdj_symm hadj))⟩
    have hHx_le : H x ≤ g v + ((walkDist D x v).toNat : ℤ) := by
      simp only [H, hRx, ↓reduceDIte]
      exact Finset.inf'_le (fun w ↦ g w + ((walkDist D x w).toNat : ℤ)) hvRx
    have hHy_eq : H y = g v + ((walkDist D y v).toNat : ℤ) := by
      simp only [H, hRy, ↓reduceDIte]; exact hHy
    have htri : walkDist D x v ≤ walkDist D x y + walkDist D y v := by
      simp only [walkDist, ENat.iInf_add]
      refine le_iInf fun q ↦ ?_; rw [ENat.add_iInf]
      exact le_iInf fun p ↦ (iInf_le _ (p.append q)).trans
        (by rw [walkAsymCost_append, Nat.cast_add, add_comm])
    have hxy_le : walkDist D x y ≤ ((discreteAsymGauge (x - y)).toNat : ℕ∞) :=
      (iInf_le (fun r : (localDomainGraph D).Walk y x ↦ (walkAsymCost r : ℕ∞))
        (SimpleGraph.Walk.cons (localDomainAdj_symm hadj) .nil)).trans (by simp [walkAsymCost])
    have hyv_ne : walkDist D y v ≠ ⊤ :=
      let ⟨p⟩ := hvy; ne_top_of_le_ne_top (ENat.natCast_ne_top _) (iInf_le _ p)
    have hnat : (walkDist D x v).toNat ≤
        (discreteAsymGauge (x - y)).toNat + (walkDist D y v).toNat :=
      ENat.toNat_le_of_le_natCast (htri.trans ((add_le_add_left hxy_le _).trans_eq
        (by rw [Nat.cast_add, ENat.natCast_toNat hyv_ne])))
    have hnn := discreteAsymGauge_nonneg (x - y); omega
  · have huR : u ∈ Rset u := Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
    have hRu : (Rset u).Nonempty := ⟨u, huR⟩
    have hself : walkDist D u u = 0 :=
      le_antisymm ((iInf_le (fun p : (localDomainGraph D).Walk u u ↦
        (walkAsymCost p : ℕ∞)) .nil).trans (by simp [walkAsymCost])) bot_le
    simp only [H, hRu, ↓reduceDIte]
    refine le_antisymm
      ((Finset.inf'_le (fun v ↦ g v + ((walkDist D u v).toNat : ℤ)) huR).trans (by simp [hself]))
      (Finset.le_inf' hRu _ fun v hv ↦ ?_)
    obtain ⟨hvS, hvu⟩ := Finset.mem_filter.mp hv
    have : Nonempty ((localDomainGraph D).Walk v u) := ⟨hvu.some⟩
    obtain ⟨p, hp⟩ := ENat.exists_eq_iInf
      (f := fun p : (localDomainGraph D).Walk v u ↦ (walkAsymCost p : ℕ∞))
    have hto : (walkDist D u v).toNat = walkAsymCost p := by
      change (⨅ q : (localDomainGraph D).Walk v u, (walkAsymCost q : ℕ∞)).toNat = walkAsymCost p
      rw [← hp, ENat.toNat_natCast]
    have hgp := hg u hu v hvS p; omega

private def WalkEdgeMiss {D : LozengeDomain} (P : (ℤ × ℤ) → Prop) :
    ∀ {a b : ℤ × ℤ}, (localDomainGraph D).Walk a b → Prop
  | _, _, .nil => True
  | x, _, .cons (v := y) _ q => (¬ P x ∨ ¬ P y) ∧ WalkEdgeMiss P q

private lemma walkEdgeMiss_of_forall_support {D : LozengeDomain} {P : (ℤ × ℤ) → Prop}
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) (h : ∀ x ∈ p.support, ¬ P x) :
    WalkEdgeMiss P p := by
  induction p with
  | nil => trivial
  | @cons x y z _ q ih =>
    have hq : ∀ w ∈ q.support, ¬ P w := fun w hw ↦ h w (List.mem_cons_of_mem x hw)
    exact ⟨Or.inr (hq y q.start_mem_support), ih hq⟩

private lemma exists_first_hit_split {D : LozengeDomain} (P : (ℤ × ℤ) → Prop)
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) (hex : ∃ x ∈ p.support, P x) :
    ∃ (w : ℤ × ℤ) (p₁ : (localDomainGraph D).Walk a w) (p₂ : (localDomainGraph D).Walk w b),
      P w ∧ WalkEdgeMiss P p₁ ∧ walkAsymCost p = walkAsymCost p₁ + walkAsymCost p₂ := by
  classical
  induction p with
  | nil =>
    rcases hex with ⟨x, hx, hPx⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rw [hx] at hPx
    exact ⟨_, .nil, .nil, hPx, trivial, by simp [walkAsymCost]⟩
  | @cons x y z hxy q ih =>
    by_cases hPx : P x
    · exact ⟨x, .nil, .cons hxy q, hPx, trivial, by simp [walkAsymCost]⟩
    · obtain ⟨w, q₁, q₂, hPw, hno, hcost⟩ := ih (by
        rcases hex with ⟨w, hw, hPw⟩
        rcases List.mem_cons.mp hw with rfl | hwq
        · exact (hPx hPw).elim
        · exact ⟨w, hwq, hPw⟩)
      exact ⟨w, .cons hxy q₁, q₂, hPw, ⟨Or.inl hPx, hno⟩,
        by simp only [walkAsymCost, hcost, add_assoc]⟩

private lemma exists_last_hit_split {D : LozengeDomain} (P : (ℤ × ℤ) → Prop)
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) (hex : ∃ x ∈ p.support, P x) :
    ∃ (w : ℤ × ℤ) (p₁ : (localDomainGraph D).Walk a w) (p₂ : (localDomainGraph D).Walk w b),
      P w ∧ WalkEdgeMiss P p₂ ∧ walkAsymCost p = walkAsymCost p₁ + walkAsymCost p₂ := by
  classical
  induction p with
  | nil =>
    rcases hex with ⟨x, hx, hPx⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rw [hx] at hPx
    exact ⟨_, .nil, .nil, hPx, trivial, by simp [walkAsymCost]⟩
  | @cons x y z hxy q ih =>
    by_cases hex_q : ∃ w ∈ q.support, P w
    · obtain ⟨w, q₁, q₂, hPw, hno, hcost⟩ := ih hex_q
      exact ⟨w, .cons hxy q₁, q₂, hPw, hno, by simp only [walkAsymCost, hcost, add_assoc]⟩
    · have hPx : P x := by
        rcases hex with ⟨w, hw, hPw⟩
        rcases List.mem_cons.mp hw with rfl | hwq
        · exact hPw
        · exact (hex_q ⟨w, hwq, hPw⟩).elim
      have hq_no : ∀ w ∈ q.support, ¬ P w := fun w hw hPw ↦ hex_q ⟨w, hw, hPw⟩
      exact ⟨x, .nil, .cons hxy q, hPx, ⟨Or.inr (hq_no y q.start_mem_support),
        walkEdgeMiss_of_forall_support q hq_no⟩, by simp [walkAsymCost]⟩

private lemma exists_first_exit_split {D : LozengeDomain} (Q : (ℤ × ℤ) → Prop)
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) (ha : Q a) (hb : ¬ Q b) :
    ∃ (w w' : ℤ × ℤ) (p₁ : (localDomainGraph D).Walk a w) (hww' : (localDomainGraph D).Adj w w')
      (p₂ : (localDomainGraph D).Walk w' b),
      Q w ∧ ¬ Q w' ∧
      walkAsymCost p = walkAsymCost p₁ + walkAsymCost (SimpleGraph.Walk.cons hww' p₂) := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : Q y
    · obtain ⟨w, w', q₁, hww', q₂, hQw, hQw', hcost⟩ := ih hy hb
      exact ⟨w, w', .cons hxy q₁, hww', q₂, hQw, hQw',
        by simp only [walkAsymCost, hcost, add_assoc]⟩
    · exact ⟨x, y, .nil, hxy, q, ha, hy, by simp [walkAsymCost]⟩

private lemma exists_first_entry_split {D : LozengeDomain} (Q : (ℤ × ℤ) → Prop)
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) (ha : ¬ Q a) (hb : Q b) :
    ∃ (w w' : ℤ × ℤ) (p₁ : (localDomainGraph D).Walk a w) (hww' : (localDomainGraph D).Adj w w')
      (p₂ : (localDomainGraph D).Walk w' b),
      ¬ Q w ∧ Q w' ∧
      walkAsymCost p =
        walkAsymCost (p₁.append (SimpleGraph.Walk.cons hww' .nil)) + walkAsymCost p₂ := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons x y z hxy q ih =>
    by_cases hy : Q y
    · exact ⟨x, y, .nil, hxy, q, ha, hy, by simp [walkAsymCost]⟩
    · obtain ⟨w, w', q₁, hww', q₂, hQw, hQw', hcost⟩ := ih hy hb
      exact ⟨w, w', .cons hxy q₁, hww', q₂, hQw, hQw',
        by simp only [SimpleGraph.Walk.cons_append, walkAsymCost, hcost, add_assoc]⟩

/-! ### 3. Geometric Helpers, Collar Closeness, and Modular Gluing Lemmas -/

private lemma rescaled_sub (n : ℕ) (u v : ℤ × ℤ) :
    (n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v =
      (n : ℝ)⁻¹ • (toShiftedReal u - toShiftedReal v) :=
  (smul_sub (n : ℝ)⁻¹ (toShiftedReal u) (toShiftedReal v)).symm

private lemma rescaled_asymmetricSlopeGauge {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (u v : ℤ × ℤ) :
    (n : ℝ) * asymmetricSlopeGauge ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) =
      (discreteAsymGauge (u - v) : ℝ) := by
  rw [rescaled_sub, asymmetricSlopeGauge_smul_of_nonneg (inv_pos.mpr hn).le, ← mul_assoc,
    mul_inv_cancel₀ hn.ne', one_mul, discreteAsymGauge_cast_eq_asymmetricSlopeGauge]

private lemma nonempty_frontier_of_open_bounded {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclopen : IsClopen R :=
    ⟨by rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset R, hopen⟩
  have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne_R.ne_empty
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hmem := hC (huniv.symm ▸ mem_univ ((max C 0 + 1, 0) : ℝ × ℝ))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  simp only [Real.norm_eq_abs, abs_zero] at hmem
  linarith [le_max_left C 0, (le_abs_self (max C 0 + 1)).trans (le_max_left _ (0 : ℝ))]

private lemma isCompact_and_subset_of_infDist_ge {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) {r_K : ℝ} (hr_K : 0 < r_K) :
    let K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
    IsCompact K ∧ K ⊆ R := by
  intro K
  refine ⟨hbdd.isCompact_closure.inter_right
      (isClosed_Ici.preimage (Metric.continuous_infDist_pt (frontier R))),
    fun x ⟨hxcl, hxdist⟩ ↦ ?_⟩
  have hnotfr : x ∉ frontier R := fun hfr ↦ by
    have h0 := Metric.infDist_zero_of_mem hfr; linarith
  have hxint : x ∈ interior R := by_contra fun hni ↦ hnotfr ⟨hxcl, hni⟩
  rwa [hopen.interior_eq] at hxint

private lemma ball_subset_open_of_infDist_ge {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {x : ℝ × ℝ} {r : ℝ} (hx : x ∈ R) (hinf : r ≤ Metric.infDist x (frontier R)) :
    Metric.ball x r ⊆ R := fun y hy ↦ by
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  have hmiss : ∀ z ∈ Metric.ball x r, z ∉ frontier R := fun z hz hfr ↦ by
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hfr
    have h2 : dist z x < r := Metric.mem_ball.mp hz
    rw [_root_.dist_comm] at h2; linarith
  have hcov : Metric.ball x r ⊆ R ∪ (closure R)ᶜ := fun z hz ↦ by
    by_cases hzR : z ∈ R
    · exact Or.inl hzR
    · exact Or.inr fun hzcl ↦ hmiss z hz ⟨hzcl, by rwa [hopen.interior_eq]⟩
  exact (convex_ball x r).isPreconnected.subset_left_of_subset_union hopen
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun z hzR hzcl ↦ hzcl (subset_closure hzR)) hcov
    ⟨x, Metric.mem_ball_self hr_pos, hx⟩ hy

private lemma rescaled_dist_adj_le {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) {x y : ℤ × ℤ}
    (hadj : triangularLatticeGraph.Adj x y) :
    Dist.dist ((n : ℝ)⁻¹ • toShiftedReal x) ((n : ℝ)⁻¹ • toShiftedReal y) ≤ (n : ℝ)⁻¹ := by
  have htri : triangularRealNorm (toShiftedReal x - toShiftedReal y) = 1 :=
    (triangularLatticeGraph_adj_iff_toShiftedReal x y).mp hadj
  rw [dist_eq_norm, rescaled_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  have hle : ‖toShiftedReal x - toShiftedReal y‖ ≤
      triangularRealNorm (toShiftedReal x - toShiftedReal y) := by
    rw [Prod.norm_def, triangularRealNorm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _
  exact (mul_le_mul_of_nonneg_left (hle.trans_eq htri) (inv_pos.mpr hn).le).trans_eq (mul_one _)

private lemma step_hstar_le_of_endpoint_mem_K {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hH : IsAdmissibleHeight R H_star)
    {r_K : ℝ} {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hn_inv : (n : ℝ)⁻¹ < r_K)
    {D : LozengeDomain} {x y : ℤ × ℤ} (hxy : LocalDomainAdj D x y)
    (hmem : ((n : ℝ)⁻¹ • toShiftedReal x ∈ R ∧
        r_K ≤ Metric.infDist ((n : ℝ)⁻¹ • toShiftedReal x) (frontier R)) ∨
      ((n : ℝ)⁻¹ • toShiftedReal y ∈ R ∧
        r_K ≤ Metric.infDist ((n : ℝ)⁻¹ • toShiftedReal y) (frontier R))) :
    (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal y) -
      (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal x) ≤
      (discreteAsymGauge (y - x) : ℝ) := by
  set φ : (ℤ × ℤ) → ℝ × ℝ := fun v ↦ (n : ℝ)⁻¹ • toShiftedReal v
  have hdist := rescaled_dist_adj_le hn (localDomainAdj_triangularAdj hxy)
  have hnyx : ‖φ y - φ x‖ ≤ (n : ℝ)⁻¹ := by
    rw [← dist_eq_norm, _root_.dist_comm]; exact hdist
  have hnxy : ‖φ x - φ y‖ ≤ (n : ℝ)⁻¹ := by rw [← dist_eq_norm]; exact hdist
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, φ x + t • (φ y - φ x) ∈ R := fun t ht ↦ by
    rcases hmem with ⟨hxR, hxinf⟩ | ⟨hyR, hyinf⟩
    · apply ball_subset_open_of_infDist_ge hopen hxR hxinf
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 hnyx (norm_nonneg _) zero_le_one).trans_lt (by simpa using hn_inv)
    · apply ball_subset_open_of_infDist_ge hopen hyR hyinf
      rw [Metric.mem_ball, dist_eq_norm,
        show φ x + t • (φ y - φ x) - φ y = (1 - t) • (φ x - φ y) by ext <;> simp <;> ring,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact (mul_le_mul (by linarith [ht.1]) hnxy (norm_nonneg _) zero_le_one).trans_lt
        (by simpa using hn_inv)
  have hmul := mul_le_mul_of_nonneg_left
    (hH.sub_le_asymmetricSlopeGauge_of_segment hopen hseg) hn.le
  rwa [mul_sub, rescaled_asymmetricSlopeGauge hn] at hmul

private lemma walk_hstar_le_general {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hH : IsAdmissibleHeight R H_star)
    {r_K M_C : ℝ} (hr_K : 0 < r_K) (hMC : 0 ≤ M_C) (hbdd : Bornology.IsBounded R)
    {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hn_inv : (n : ℝ)⁻¹ < r_K)
    {D : LozengeDomain} {H₀ : (ℤ × ℤ) → ℤ} (hH₀ : IsDomainHeight D H₀)
    (hcollar : ∀ w ∈ D.vertices,
      (n : ℝ)⁻¹ • toShiftedReal w ∉ {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)} →
        |(H₀ w : ℝ) - (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal w)| ≤ M_C * (n : ℝ))
    {a b : ℤ × ℤ} (p : (localDomainGraph D).Walk a b) :
    (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal b) -
      (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal a) ≤
      (walkAsymCost p : ℝ) + 2 * M_C * (n : ℝ) := by
  classical
  let K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
  have hKR : K ⊆ R := (isCompact_and_subset_of_infDist_ge hopen hbdd hr_K).2
  let P : (ℤ × ℤ) → Prop := fun v ↦ v ∈ D.vertices ∧ (n : ℝ)⁻¹ • toShiftedReal v ∉ K
  have hM : ∀ {u v : ℤ × ℤ} (q : (localDomainGraph D).Walk u v), WalkEdgeMiss P q →
      (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal v) -
        (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal u) ≤ (walkAsymCost q : ℝ) := by
    intro u v q; induction q with
    | nil => intro _; simp [walkAsymCost]
    | @cons x y z hxy q ih =>
      intro hno
      have hend : ((n : ℝ)⁻¹ • toShiftedReal x ∈ R ∧
          r_K ≤ Metric.infDist ((n : ℝ)⁻¹ • toShiftedReal x) (frontier R)) ∨
        ((n : ℝ)⁻¹ • toShiftedReal y ∈ R ∧
          r_K ≤ Metric.infDist ((n : ℝ)⁻¹ • toShiftedReal y) (frontier R)) :=
        hno.1.elim
          (fun hx ↦ let hxK : (n : ℝ)⁻¹ • toShiftedReal x ∈ K :=
              by_contra fun hnot ↦ hx ⟨(localDomainAdj_mem_vertices hxy).1, hnot⟩
            Or.inl ⟨hKR hxK, hxK.2⟩)
          (fun hy ↦ let hyK : (n : ℝ)⁻¹ • toShiftedReal y ∈ K :=
              by_contra fun hnot ↦ hy ⟨(localDomainAdj_mem_vertices hxy).2, hnot⟩
            Or.inr ⟨hKR hyK, hyK.2⟩)
      have hstep := step_hstar_le_of_endpoint_mem_K hopen hH hn hn_inv hxy hend
      have hih := ih hno.2
      have hto : (((discreteAsymGauge (y - x)).toNat : ℕ) : ℝ) =
        (discreteAsymGauge (y - x) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (discreteAsymGauge_nonneg (y - x))
      simp only [walkAsymCost, Nat.cast_add]; linarith
  by_cases hex : ∃ w ∈ p.support, P w
  · obtain ⟨w₁, p₁, p_rest, hPw₁, hno₁, hcost₁⟩ := exists_first_hit_split P p hex
    obtain ⟨w₂, p₂, p₃, hPw₂, hno₃, hcost₂⟩ :=
      exists_last_hit_split P p_rest ⟨w₁, p_rest.start_mem_support, hPw₁⟩
    have h1 := hM p₁ hno₁; have h3 := hM p₃ hno₃
    have h2 : (H₀ w₂ : ℝ) - (H₀ w₁ : ℝ) ≤ (walkAsymCost p₂ : ℝ) := by
      exact_mod_cast isDomainHeight_sub_le_walkAsymCost hH₀ p₂
    have hc1 := abs_le.mp (hcollar w₁ hPw₁.1 hPw₁.2)
    have hc2 := abs_le.mp (hcollar w₂ hPw₂.1 hPw₂.2)
    have htot : (walkAsymCost p : ℝ) =
        (walkAsymCost p₁ : ℝ) + (walkAsymCost p₂ : ℝ) + (walkAsymCost p₃ : ℝ) := by
      exact_mod_cast (by rw [hcost₁, hcost₂, add_assoc] :
        walkAsymCost p = walkAsymCost p₁ + walkAsymCost p₂ + walkAsymCost p₃)
    linarith
  · have h0 := hM p (walkEdgeMiss_of_forall_support p fun w hw hPw ↦ hex ⟨w, hw, hPw⟩)
    linarith [show 0 ≤ 2 * M_C * (n : ℝ) by positivity]

private lemma collar_height_close_to_hstar {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hH : IsAdmissibleHeight R H_star)
    {r_K r_bd η_bd : ℝ} {n : ℕ} (hn : (0 : ℝ) < (n : ℝ))
    {D : LozengeDomain} {h_disc H₀ : (ℤ × ℤ) → ℤ}
    (hH₀ : IsDomainHeight D H₀)
    (hbd₀ : ∀ b ∈ D.boundaryVertices, H₀ b = h_disc b)
    (hD_cl : ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R)
    (hfront_near : ∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd)
    (hdisc_close : ∀ b ∈ D.boundaryVertices,
      |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd)
    {w : ℤ × ℤ} (hw : w ∈ D.vertices)
    (hw_notK : (n : ℝ)⁻¹ • toShiftedReal w ∉
      {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}) :
    |(H₀ w : ℝ) - (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal w)| ≤
      (4 * r_K + 4 * r_bd + η_bd) * (n : ℝ) := by
  set φ : (ℤ × ℤ) → ℝ × ℝ := fun v ↦ (n : ℝ)⁻¹ • toShiftedReal v
  have hfr_ne := nonempty_frontier_of_open_bounded hopen hbdd hne_R
  have hw_cl : φ w ∈ closure R := hD_cl w hw
  have hinf_lt : Metric.infDist (φ w) (frontier R) < r_K :=
    by_contra fun hge ↦ hw_notK ⟨hw_cl, le_of_not_gt hge⟩
  obtain ⟨w', hw'_fr, hdw'⟩ := (Metric.infDist_lt_iff hfr_ne).mp hinf_lt
  obtain ⟨b₀, hb₀, hdb₀⟩ := hfront_near w' hw'_fr
  have hdist_wb₀ : Dist.dist (φ w) (φ b₀) < r_K + r_bd := by
    have htri := dist_triangle (φ w) w' (φ b₀)
    rw [_root_.dist_comm w' (φ b₀)] at htri; linarith
  have htd_le : (triangularDist w b₀ : ℝ) ≤ 2 * (r_K + r_bd) * (n : ℝ) := by
    rw [triangularDist_cast_eq_triangularRealNorm]
    have h1 := triangularRealNorm_le_two_mul_norm (toShiftedReal w - toShiftedReal b₀)
    have h2 : ‖toShiftedReal w - toShiftedReal b₀‖ = (n : ℝ) * Dist.dist (φ w) (φ b₀) := by
      rw [dist_eq_norm, rescaled_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    nlinarith
  obtain ⟨b, hb, hHb_int, htd_b⟩ := exists_near_boundary_height_bound hH₀ hbd₀ hb₀ hw
  have hHb : |(H₀ w : ℝ) - (h_disc b : ℝ)| ≤ 2 * (r_K + r_bd) * (n : ℝ) :=
    (show |(H₀ w : ℝ) - (h_disc b : ℝ)| ≤ (triangularDist w b₀ : ℝ) by exact_mod_cast hHb_int).trans
      htd_le
  have hHstar_diff : |H_star (φ w) - H_star (φ b)| ≤ 2 * (r_K + r_bd) := by
    have h1 := hH.1 (φ w) hw_cl (φ b) (hD_cl b (LozengeDomain.mem_boundaryVertices.mp hb).1)
    have h2 : triangularRealNorm (φ w - φ b) = (n : ℝ)⁻¹ * (triangularDist w b : ℝ) := by
      rw [triangularDist_cast_eq_triangularRealNorm, rescaled_sub,
        triangularRealNorm_def, triangularRealNorm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hn), mul_max_of_nonneg _ _ (inv_pos.mpr hn).le]
    have h4 : (n : ℝ)⁻¹ * (triangularDist w b : ℝ) ≤ 2 * (r_K + r_bd) :=
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr htd_b).trans htd_le)
        (inv_pos.mpr hn).le).trans_eq (by field_simp)
    linarith
  have hbd_mul : |(h_disc b : ℝ) - (n : ℝ) * H_star (φ b)| ≤ η_bd * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hdisc_close b hb) hn.le
    have hrew : |(n : ℝ)| * |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star (φ b)| =
        |(h_disc b : ℝ) - (n : ℝ) * H_star (φ b)| := by
      rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [abs_of_pos hn] at hrew; linarith
  have hHstar_mul : |(n : ℝ) * H_star (φ b) - (n : ℝ) * H_star (φ w)| ≤
      2 * (r_K + r_bd) * (n : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hn, abs_sub_comm]; nlinarith
  have h1 := abs_add_le ((H₀ w : ℝ) - (h_disc b : ℝ)) ((h_disc b : ℝ) - (n : ℝ) * H_star (φ b))
  have h2 := abs_add_le (((H₀ w : ℝ) - (h_disc b : ℝ)) + ((h_disc b : ℝ) - (n : ℝ) * H_star (φ b)))
    ((n : ℝ) * H_star (φ b) - (n : ℝ) * H_star (φ w))
  have h3 : (H₀ w : ℝ) - (n : ℝ) * H_star (φ w) =
      (((H₀ w : ℝ) - (h_disc b : ℝ)) + ((h_disc b : ℝ) - (n : ℝ) * H_star (φ b))) +
        ((n : ℝ) * H_star (φ b) - (n : ℝ) * H_star (φ w)) := by ring
  rw [← h3] at h2; linarith

private abbrev BoxNearAffine (p : ℝ × ℝ) (a b : ℤ) (L : ℕ) (c M : ℝ) : Type :=
  {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox a b L,
        |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤ M}

private lemma finite_boxHeight_subtype {p : ℝ × ℝ} {a b : ℤ} {L : ℕ} {c M : ℝ} :
    Finite (BoxNearAffine p a b L c M) := by
  let t : latticeBox a b L → ℝ :=
    fun u ↦ p.1 * ((u.1.1 - a : ℤ) : ℝ) + p.2 * ((u.1.2 - b : ℤ) : ℝ) + c
  have hfin : (Set.univ.pi fun u ↦ Icc ⌊t u - M⌋ ⌈t u + M⌉).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hsub : {g : latticeBox a b L → ℤ | ∃ H : (ℤ × ℤ) → ℤ,
      (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧ ∀ u ∈ latticeBox a b L,
      |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤ M}.Finite :=
    hfin.subset fun g ⟨H, hHg, _, hclose⟩ u _ ↦ by
      have h1 := abs_le.mp (hclose u.1 u.2); rw [hHg u] at h1
      exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  exact hsub.to_subtype

private lemma box_slack_both {H_star : (ℝ × ℝ) → ℝ} {z p : ℝ × ℝ} {r c α s_min : ℝ}
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hc_pos : 0 < c)
    (hs_le : s_min ≤ (c * α / 10) * r) (hn_inv_αr : (n : ℝ)⁻¹ ≤ (α / 2) * r)
    (hslack : ∀ d : ℝ × ℝ, p.1 * d.1 + p.2 * d.2 + c * ‖d‖ ≤ asymmetricSlopeGauge d)
    (hlin : ∀ x ∈ Metric.closedBall z r,
      |H_star x - (H_star z + p.1 * (x.1 - z.1) + p.2 * (x.2 - z.2))| ≤ (c * α / 40) * r)
    {D : LozengeDomain} {u w : ℤ × ℤ} {val : ℤ}
    (hu_d : Dist.dist ((n : ℝ)⁻¹ • toShiftedReal u) z ≤ (1 - α) * r)
    (hwQ : (n : ℝ)⁻¹ • toShiftedReal w ∈ Metric.closedBall z r)
    (hw_bd : r - (n : ℝ)⁻¹ ≤ Dist.dist ((n : ℝ)⁻¹ • toShiftedReal w) z)
    (hval_close : |(val : ℝ) - (n : ℝ) * (H_star z +
      p.1 * (((n : ℝ)⁻¹ • toShiftedReal u).1 - z.1) +
      p.2 * (((n : ℝ)⁻¹ • toShiftedReal u).2 - z.2))| ≤ (s_min / 100) * (n : ℝ)) :
    (∀ q : (localDomainGraph D).Walk w u,
      (val : ℝ) - (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal w) ≤
        (walkAsymCost q : ℝ) - 2 * s_min * (n : ℝ)) ∧
    (∀ q : (localDomainGraph D).Walk u w,
      (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal w) - (val : ℝ) ≤
        (walkAsymCost q : ℝ) - 2 * s_min * (n : ℝ)) := by
  set φu : ℝ × ℝ := (n : ℝ)⁻¹ • toShiftedReal u
  set φw : ℝ × ℝ := (n : ℝ)⁻¹ • toShiftedReal w
  have hdist_wv : (α / 2) * r ≤ ‖φw - φu‖ := by
    rw [← dist_eq_norm]; have htri := dist_triangle φw φu z; linarith
  have hdist_uw : (α / 2) * r ≤ ‖φu - φw‖ := by rwa [norm_sub_rev]
  have hlin_w' := abs_le.mp (hlin φw hwQ); have hval' := abs_le.mp hval_close
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · have hsl := hslack (φu - φw)
    have hgauge_q : (n : ℝ) * asymmetricSlopeGauge (φu - φw) ≤ (walkAsymCost q : ℝ) := by
      rw [rescaled_asymmetricSlopeGauge hn_pos u w]
      exact_mod_cast discreteAsymGauge_le_walkAsymCost q
    have hinner_id : p.1 * (φu - φw).1 + p.2 * (φu - φw).2 =
        (H_star z + p.1 * (φu.1 - z.1) + p.2 * (φu.2 - z.2)) -
        (H_star z + p.1 * (φw.1 - z.1) + p.2 * (φw.2 - z.2)) := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hc_mul := mul_le_mul_of_nonneg_left hdist_uw hc_pos.le; nlinarith
  · have hsl := hslack (φw - φu)
    have hgauge_q : (n : ℝ) * asymmetricSlopeGauge (φw - φu) ≤ (walkAsymCost q : ℝ) := by
      rw [rescaled_asymmetricSlopeGauge hn_pos w u]
      exact_mod_cast discreteAsymGauge_le_walkAsymCost q
    have hinner_id : p.1 * (φw - φu).1 + p.2 * (φw - φu).2 =
        (H_star z + p.1 * (φw.1 - z.1) + p.2 * (φw.2 - z.2)) -
        (H_star z + p.1 * (φu.1 - z.1) + p.2 * (φu.2 - z.2)) := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hc_mul := mul_le_mul_of_nonneg_left hdist_wv hc_pos.le; nlinarith

private lemma collar_gluing_fiber_card_ge
    {R : Set (ℝ × ℝ)} {H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hH : IsAdmissibleHeight R H_star)
    {m : ℕ} {z : Fin m → ℝ × ℝ} {r c : Fin m → ℝ} {α s_min r_K M_C : ℝ}
    (hr_K_pos : 0 < r_K) (hMC_nn : 0 ≤ M_C) (hMC_le : M_C ≤ 7 * s_min / 100)
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.closedBall (z i) (r i))
      (Metric.closedBall (z j) (r j)))
    (hc_pos : ∀ i : Fin m, 0 < c i) (hs_min_le : ∀ i : Fin m, s_min ≤ (c i * α / 10) * r i)
    (hQK : ∀ i : Fin m, Metric.closedBall (z i) (r i) ⊆
      {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)})
    (hslack : ∀ i : Fin m, ∀ d : ℝ × ℝ,
      (gradientPair H_star (z i)).1 * d.1 + (gradientPair H_star (z i)).2 * d.2 +
        c i * ‖d‖ ≤ asymmetricSlopeGauge d)
    (hlin : ∀ i : Fin m, ∀ x ∈ Metric.closedBall (z i) (r i),
      |H_star x - (H_star (z i) + (gradientPair H_star (z i)).1 * (x.1 - (z i).1) +
        (gradientPair H_star (z i)).2 * (x.2 - (z i).2))| ≤ (c i * α / 40) * r i)
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_inv_rK : (n : ℝ)⁻¹ < r_K)
    (hn_inv_αr : ∀ i : Fin m, (n : ℝ)⁻¹ ≤ (α / 2) * r i)
    {D : LozengeDomain} {h_disc : (ℤ × ℤ) → ℤ} {M₀ : DimerCovering D} {H₀ : (ℤ × ℤ) → ℤ}
    (hM₀ : D.IsHeightCompatible M₀ H₀) (hbd₀ : ∀ b ∈ D.boundaryVertices, H₀ b = h_disc b)
    (hbd_notK : ∀ b ∈ D.boundaryVertices,
      (n : ℝ)⁻¹ • toShiftedReal b ∉ {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)})
    (hcollar_bound : ∀ w ∈ D.vertices,
      (n : ℝ)⁻¹ • toShiftedReal w ∉ {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)} →
        |(H₀ w : ℝ) - (n : ℝ) * H_star ((n : ℝ)⁻¹ • toShiftedReal w)| ≤ M_C * (n : ℝ))
    {a_box b_box : Fin m → ℤ} {L_box : Fin m → ℕ} {δ_box : Fin m → ℝ}
    (hδL_le : ∀ i : Fin m, δ_box i * (L_box i : ℝ) ≤ (s_min / 100) * (n : ℝ))
    (hB_in_shrunk : ∀ i : Fin m, ∀ u ∈ latticeBox (a_box i) (b_box i) (L_box i),
      (n : ℝ)⁻¹ • toShiftedReal u ∈ Metric.closedBall (z i) ((1 - α) * r i))
    (hB_in_Q : ∀ i : Fin m, ∀ u ∈ latticeBox (a_box i) (b_box i) (L_box i),
      (n : ℝ)⁻¹ • toShiftedReal u ∈ Metric.closedBall (z i) (r i))
    (hB_sub_V : ∀ i : Fin m, latticeBox (a_box i) (b_box i) (L_box i) ⊆ D.vertices) :
    let K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
    let p : Fin m → ℝ × ℝ := fun i ↦ gradientPair H_star (z i)
    let c_box : Fin m → ℝ := fun i ↦
      (n : ℝ) * H_star (z i) +
        (p i).1 * ((a_box i : ℝ) - 1 / 2 - (n : ℝ) * (z i).1) +
        (p i).2 * ((b_box i : ℝ) - (n : ℝ) * (z i).2)
    (∏ i : Fin m,
        (Nat.card (BoxNearAffine (p i) (a_box i) (b_box i) (L_box i) (c_box i)
          (δ_box i * (L_box i : ℝ))) : ℝ)) ≤
      (Nat.card {M : DimerCovering D //
        ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
          (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
          ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v} : ℝ) := by
  classical
  intro K p c_box
  set φ : (ℤ × ℤ) → ℝ × ℝ := fun v ↦ (n : ℝ)⁻¹ • toShiftedReal v
  let B : Fin m → Finset (ℤ × ℤ) := fun i ↦ latticeBox (a_box i) (b_box i) (L_box i)
  let C_n : Finset (ℤ × ℤ) := D.vertices.filter fun v ↦ φ v ∉ K
  let S : Finset (ℤ × ℤ) := C_n ∪ Finset.univ.biUnion B
  have hbd_sub_C : D.boundaryVertices ⊆ C_n := fun b hb ↦
    Finset.mem_filter.mpr ⟨(LozengeDomain.mem_boundaryVertices.mp hb).1, hbd_notK b hb⟩
  have hC_disj_B : ∀ i : Fin m, Disjoint C_n (B i) := fun i ↦
    Finset.disjoint_left.mpr fun u huC huB ↦ (Finset.mem_filter.mp huC).2 (hQK i (hB_in_Q i u huB))
  have hB_disj : Pairwise fun i j : Fin m ↦ Disjoint (B i) (B j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun u hui huj ↦
      (Set.disjoint_left.mp (hdisj hij)) (hB_in_Q i u hui) (hB_in_Q j u huj)
  have hH₀_dom : IsDomainHeight D H₀ := isDomainHeight_of_isHeightCompatible hM₀
  have haffine_eq : ∀ i : Fin m, ∀ u : ℤ × ℤ,
      (p i).1 * ((u.1 - a_box i : ℤ) : ℝ) + (p i).2 * ((u.2 - b_box i : ℤ) : ℝ) + c_box i =
        (n : ℝ) * (H_star (z i) + (p i).1 * ((φ u).1 - (z i).1) +
          (p i).2 * ((φ u).2 - (z i).2)) := fun i u ↦ by
    simp only [φ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd,
      c_box]
    push_cast; field_simp; ring
  let BoxSet : Fin m → Type := fun i ↦
    BoxNearAffine (p i) (a_box i) (b_box i) (L_box i) (c_box i) (δ_box i * (L_box i : ℝ))
  have : ∀ i : Fin m, Finite (BoxSet i) := fun _ ↦ finite_boxHeight_subtype
  have hval_close : ∀ (i : Fin m) (F : BoxSet i) {u : ℤ × ℤ} (hu : u ∈ B i),
      |((F.1 ⟨u, hu⟩ : ℤ) : ℝ) - (n : ℝ) * (H_star (z i) +
        (p i).1 * ((φ u).1 - (z i).1) + (p i).2 * ((φ u).2 - (z i).2))| ≤
        (s_min / 100) * (n : ℝ) := fun i F u hu ↦ by
    rcases F.2 with ⟨Hf, hHf_eq, _, hHf_close⟩
    have h1 := hHf_close u hu; rw [hHf_eq ⟨u, hu⟩, haffine_eq i u] at h1
    exact h1.trans (hδL_le i)
  have hbd_step : ∀ (k : Fin m) {x y : ℤ × ℤ}, LocalDomainAdj D x y →
      φ y ∉ Metric.closedBall (z k) (r k) → r k - (n : ℝ)⁻¹ ≤ Dist.dist (φ x) (z k) := by
    intro k x y hxy hynQ
    have h1 : r k < Dist.dist (φ y) (z k) :=
      lt_of_not_ge (by simpa [Metric.mem_closedBall] using hynQ)
    have h2 := rescaled_dist_adj_le hn_pos (localDomainAdj_triangularAdj hxy)
    have htri := dist_triangle (φ y) (φ x) (z k); rw [_root_.dist_comm (φ y) (φ x)] at htri
    linarith
  have hwalk : ∀ {a b : ℤ × ℤ} (q : (localDomainGraph D).Walk a b),
      (n : ℝ) * H_star (φ b) - (n : ℝ) * H_star (φ a) ≤
        (walkAsymCost q : ℝ) + 2 * M_C * (n : ℝ) := fun q ↦
    walk_hstar_le_general hopen hH hr_K_pos hMC_nn hbdd hn_pos hn_inv_rK hH₀_dom hcollar_bound q
  let Fiber := {M : DimerCovering D //
    ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
      (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
      ∀ v ∈ D.vertices, φ v ∉ K → H v = H₀ v}
  have hglue : ∀ F : (i : Fin m) → BoxSet i,
      ∃ M : DimerCovering D, ∃ H : (ℤ × ℤ) → ℤ,
        D.IsHeightCompatible M H ∧ (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
        (∀ v ∈ D.vertices, φ v ∉ K → H v = H₀ v) ∧
        (∀ i : Fin m, ∀ u : B i, H u.1 = (F i).1 u) := by
    intro F
    let g : (ℤ × ℤ) → ℤ := fun v ↦
      if v ∈ C_n then H₀ v
      else if h : ∃ i : Fin m, v ∈ B i then (F h.choose).1 ⟨v, h.choose_spec⟩ else 0
    have hg_C : ∀ v ∈ C_n, g v = H₀ v := fun v hv ↦ by simp only [g, hv, ↓reduceIte]
    have hg_B : ∀ i : Fin m, ∀ v : B i, g v.1 = (F i).1 v := fun i v ↦ by
      have hnotC : v.1 ∉ C_n := Finset.disjoint_right.mp (hC_disj_B i) v.2
      have hex : ∃ j : Fin m, v.1 ∈ B j := ⟨i, v.2⟩
      have hch : hex.choose = i := by_contra fun hne ↦
        (Finset.disjoint_left.mp (hB_disj hne)) hex.choose_spec v.2
      simp only [g, hnotC, ↓reduceIte, hex, ↓reduceDIte]
      have hcast : ∀ (j : Fin m) (hj : v.1 ∈ B j), j = i → (F j).1 ⟨v.1, hj⟩ = (F i).1 v := by
        rintro j hj rfl; rfl
      exact hcast hex.choose hex.choose_spec hch
    have hg_walk : ∀ u ∈ S, ∀ v ∈ S, ∀ q : (localDomainGraph D).Walk v u,
        g u - g v ≤ (walkAsymCost q : ℤ) := by
      intro u hu v hv q
      rcases Finset.mem_union.mp hu with huC | huB <;>
        rcases Finset.mem_union.mp hv with hvC | hvB
      · rw [hg_C u huC, hg_C v hvC]; exact isDomainHeight_sub_le_walkAsymCost hH₀_dom q
      · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvB
        rw [hg_C u huC, hg_B j ⟨v, hvj⟩]
        obtain ⟨w, w', q₁, hww', q₂, hwQ, hw'nQ, hcost⟩ :=
          exists_first_exit_split (fun x ↦ φ x ∈ Metric.closedBall (z j) (r j)) q
            (hB_in_Q j v hvj) (fun huQ ↦ (Finset.mem_filter.mp huC).2 (hQK j huQ))
        have hexit := (box_slack_both hn_pos (hc_pos j) (hs_min_le j) (hn_inv_αr j) (hslack j)
          (hlin j) (Metric.mem_closedBall.mp (hB_in_shrunk j v hvj)) hwQ (hbd_step j hww' hw'nQ)
          (hval_close j (F j) hvj)).2 q₁
        have hmid := hwalk (SimpleGraph.Walk.cons hww' q₂)
        have hu_cl := abs_le.mp (hcollar_bound u (Finset.mem_filter.mp huC).1
          (Finset.mem_filter.mp huC).2)
        have htot : (walkAsymCost q : ℝ) =
            (walkAsymCost q₁ : ℝ) + (walkAsymCost (SimpleGraph.Walk.cons hww' q₂) : ℝ) := by
          exact_mod_cast hcost
        exact_mod_cast (by nlinarith : (H₀ u : ℝ) - ((F j).1 ⟨v, hvj⟩ : ℝ) ≤ (walkAsymCost q : ℝ))
      · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huB
        rw [hg_B i ⟨u, hui⟩, hg_C v hvC]
        obtain ⟨w, w', q₁, hww', q₂, hwnQ, hw'Q, hcost⟩ :=
          exists_first_entry_split (fun x ↦ φ x ∈ Metric.closedBall (z i) (r i)) q
            (fun hvQ ↦ (Finset.mem_filter.mp hvC).2 (hQK i hvQ)) (hB_in_Q i u hui)
        have hentry := (box_slack_both hn_pos (hc_pos i) (hs_min_le i) (hn_inv_αr i) (hslack i)
          (hlin i) (Metric.mem_closedBall.mp (hB_in_shrunk i u hui)) hw'Q
          (hbd_step i (localDomainAdj_symm hww') hwnQ) (hval_close i (F i) hui)).1 q₂
        have hmid := hwalk (q₁.append (SimpleGraph.Walk.cons hww' .nil))
        have hv_cl := abs_le.mp (hcollar_bound v (Finset.mem_filter.mp hvC).1
          (Finset.mem_filter.mp hvC).2)
        have htot : (walkAsymCost q : ℝ) =
            (walkAsymCost (q₁.append (SimpleGraph.Walk.cons hww' .nil)) : ℝ) +
            (walkAsymCost q₂ : ℝ) := by exact_mod_cast hcost
        exact_mod_cast (by nlinarith : ((F i).1 ⟨u, hui⟩ : ℝ) - (H₀ v : ℝ) ≤ (walkAsymCost q : ℝ))
      · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huB
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvB
        rw [hg_B i ⟨u, hui⟩, hg_B j ⟨v, hvj⟩]
        by_cases hij : i = j
        · subst hij
          rcases (F i).2 with ⟨Hf, hHf_eq, hHf_disc, _⟩
          rw [← hHf_eq ⟨u, hui⟩, ← hHf_eq ⟨v, hvj⟩]; rw [coe_latticeBox] at hHf_disc
          exact (isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge.mp hHf_disc
            u (coe_latticeBox _ _ _ ▸ Finset.mem_coe.mpr hui)
            v (coe_latticeBox _ _ _ ▸ Finset.mem_coe.mpr hvj)).trans
            (discreteAsymGauge_le_walkAsymCost q)
        · obtain ⟨w₁, w₁', q₁, hww₁', q_rest, hw₁Q, hw₁'nQ, hcost₁⟩ :=
            exists_first_exit_split (fun x ↦ φ x ∈ Metric.closedBall (z j) (r j)) q
              (hB_in_Q j v hvj) (Set.disjoint_left.mp (hdisj hij) (hB_in_Q i u hui))
          obtain ⟨w₂, w₂', q₂, hww₂', q₃, hw₂nQ, hw₂'Q, hcost₂⟩ :=
            exists_first_entry_split (fun x ↦ φ x ∈ Metric.closedBall (z i) (r i))
              (SimpleGraph.Walk.cons hww₁' q_rest) (Set.disjoint_right.mp (hdisj hij) hw₁Q)
              (hB_in_Q i u hui)
          have hexit := (box_slack_both hn_pos (hc_pos j) (hs_min_le j) (hn_inv_αr j) (hslack j)
            (hlin j) (Metric.mem_closedBall.mp (hB_in_shrunk j v hvj)) hw₁Q
            (hbd_step j hww₁' hw₁'nQ) (hval_close j (F j) hvj)).2 q₁
          have hmid := hwalk (q₂.append (SimpleGraph.Walk.cons hww₂' .nil))
          have hentry := (box_slack_both hn_pos (hc_pos i) (hs_min_le i) (hn_inv_αr i) (hslack i)
            (hlin i) (Metric.mem_closedBall.mp (hB_in_shrunk i u hui)) hw₂'Q
            (hbd_step i (localDomainAdj_symm hww₂') hw₂nQ) (hval_close i (F i) hui)).1 q₃
          have htot : (walkAsymCost q : ℝ) = (walkAsymCost q₁ : ℝ) +
              (walkAsymCost (q₂.append (SimpleGraph.Walk.cons hww₂' .nil)) : ℝ) +
              (walkAsymCost q₃ : ℝ) := by
            exact_mod_cast (by rw [hcost₁, hcost₂, add_assoc] : walkAsymCost q =
              walkAsymCost q₁ + walkAsymCost (q₂.append (SimpleGraph.Walk.cons hww₂' .nil)) +
                walkAsymCost q₃)
          exact_mod_cast (by nlinarith :
            ((F i).1 ⟨u, hui⟩ : ℝ) - ((F j).1 ⟨v, hvj⟩ : ℝ) ≤ (walkAsymCost q : ℝ))
    obtain ⟨H, hH_dom, hH_eq⟩ := exists_isDomainHeight_extending_of_walkCost D
      (hbd_sub_C.trans Finset.subset_union_left) hg_walk
    have hH_bd₀ : ∀ b ∈ D.boundaryVertices, H b = H₀ b := fun b hb ↦
      (hH_eq b ((hbd_sub_C.trans Finset.subset_union_left) hb)).trans (hg_C b (hbd_sub_C hb))
    obtain ⟨M, hMH, _⟩ := existsUnique_dimerCovering_of_isDomainHeight hM₀ hH_dom hH_bd₀
    exact ⟨M, H, hMH, fun b hb ↦ (hH_bd₀ b hb).trans (hbd₀ b hb),
      fun v hv hvK ↦ (hH_eq v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvK⟩))).trans
        (hg_C v (Finset.mem_filter.mpr ⟨hv, hvK⟩)),
      fun i u ↦ (hH_eq u.1 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, u.2⟩))).trans (hg_B i u)⟩
  let Φ : ((i : Fin m) → BoxSet i) → Fiber := fun F ↦
    ⟨(hglue F).choose, (hglue F).choose_spec.choose, (hglue F).choose_spec.choose_spec.1,
      (hglue F).choose_spec.choose_spec.2.1, (hglue F).choose_spec.choose_spec.2.2.1⟩
  have hΦ_inj : Function.Injective Φ := fun F₁ F₂ hEq ↦ by
    have hM_eq : (hglue F₁).choose = (hglue F₂).choose := congrArg Subtype.val hEq
    have h1 := (hglue F₁).choose_spec.choose_spec
    have h2 := (hglue F₂).choose_spec.choose_spec
    have h2' : D.IsHeightCompatible (hglue F₁).choose (hglue F₂).choose_spec.choose := by
      rw [hM_eq]; exact h2.1
    have heqV := eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary h1.1 h2'
      (fun b hb ↦ (h1.2.1 b hb).trans (h2.2.1 b hb).symm)
    funext i; apply Subtype.ext; funext u
    rw [← h1.2.2.2 i u, ← h2.2.2.2 i u]; exact heqV u.1 (hB_sub_V i u.2)
  have h1 := Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_pi] at h1; exact_mod_cast h1

private lemma exp_sum_box_ge {m : ℕ} {A σ : Fin m → ℝ} {L_box : Fin m → ℕ}
    {S_ent η ε_box : ℝ} {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hA_pos : ∀ i : Fin m, 0 < A i)
    (hsum_shrunk : S_ent - η / 4 ≤ ∑ i : Fin m, (A i) ^ 2 * σ i)
    (hεV : ε_box * (∑ i : Fin m, (A i) ^ 2) = η / 4)
    (hCerr_le : (∑ i : Fin m, 6 * A i * |σ i - ε_box|) * (n : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2)
    (hL_bounds : ∀ i : Fin m,
      A i * (n : ℝ) - 3 ≤ (L_box i : ℝ) ∧ (L_box i : ℝ) ≤ A i * (n : ℝ) - 2) :
    Real.exp (((n : ℝ) ^ 2) * (S_ent - η)) ≤
      ∏ i : Fin m, Real.exp (((L_box i : ℝ) ^ 2) * (σ i - ε_box)) := by
  have hterm_ge : ∀ i : Fin m,
      ((A i * (n : ℝ)) ^ 2) * (σ i - ε_box) - 6 * A i * |σ i - ε_box| * (n : ℝ) ≤
        ((L_box i : ℝ) ^ 2) * (σ i - ε_box) := fun i ↦ by
    have ⟨hlo, hhi⟩ := hL_bounds i
    have hdiff_abs : |(L_box i : ℝ) ^ 2 - (A i * (n : ℝ)) ^ 2| ≤ 6 * A i * (n : ℝ) := by
      rw [show (L_box i : ℝ) ^ 2 - (A i * (n : ℝ)) ^ 2 =
          ((L_box i : ℝ) - A i * (n : ℝ)) * ((L_box i : ℝ) + A i * (n : ℝ)) by ring, abs_mul]
      have h1 : |(L_box i : ℝ) - A i * (n : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(L_box i : ℝ) + A i * (n : ℝ)| ≤ 2 * A i * (n : ℝ) := by
        have := hA_pos i; rw [abs_of_nonneg (by positivity)]; linarith
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_right hdiff_abs (abs_nonneg (σ i - ε_box))
    rw [← abs_mul] at hmul; have hle := (abs_le.mp hmul).1; nlinarith
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i
  have h2 : ∑ i : Fin m, (((A i * (n : ℝ)) ^ 2) * (σ i - ε_box) -
      6 * A i * |σ i - ε_box| * (n : ℝ)) =
      ((n : ℝ) ^ 2) * ((∑ i : Fin m, (A i) ^ 2 * σ i) -
        ε_box * (∑ i : Fin m, (A i) ^ 2)) -
        (∑ i : Fin m, 6 * A i * |σ i - ε_box|) * (n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, Finset.mul_sum]
    congr 1
    have h3 : (n : ℝ) ^ 2 * (ε_box * ∑ i : Fin m, (A i) ^ 2) =
        ∑ i : Fin m, (A i * (n : ℝ)) ^ 2 * ε_box := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h3, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2, hεV] at h1
  rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (by nlinarith)

/-! ### 4. Macroscopic Collar-Fiber Exponential Lower Bound -/

/-- **Macroscopic collar-fiber exponential lower bound**: for any bounded open preconnected region
`R ⊆ ℝ × ℝ`, admissible extension `H_star ∈ admissibleExtensions R h`, and tolerances `η > 0`,
`r_max > 0`, there exist a compact core `K = {x ∈ closure R | r_K ≤ infDist x (frontier R)} ⊆ R`
with `0 < r_K ≤ r_max`, a base point `x₀ ∈ K`, boundary tolerances `r_bd, η_bd > 0`, and a
threshold `N₀ : ℕ` such that for all `n ≥ N₀` and every `LozengeDomain` `D` whose boundary stays
within Hausdorff distance `r_bd` of `frontier R` and whose boundary heights stay within `η_bd` of
`H_star`, the number of dimer coverings of `D` whose height functions agree with any given
compatible `H₀` outside `K` is at least `exp (n² * (lozengeEntropy R H_star - η))`. -/
theorem exists_fiber_partition_exp_lower_bound
    {R : Set (ℝ × ℝ)} {h H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hstar_mem : H_star ∈ admissibleExtensions R h)
    {η r_max : ℝ} (hη : 0 < η) (hr_max : 0 < r_max) :
    ∃ (r_K : ℝ) (x₀ : ℝ × ℝ) (r_bd η_bd : ℝ) (N₀ : ℕ),
      0 < r_K ∧ r_K ≤ r_max ∧ x₀ ∈ R ∧
      let K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
      x₀ ∈ K ∧ IsCompact K ∧ K ⊆ R ∧
      0 < r_bd ∧ 0 < η_bd ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (D : LozengeDomain) (h_disc : (ℤ × ℤ) → ℤ)
          (M₀ : DimerCovering D) (H₀ : (ℤ × ℤ) → ℤ),
          D.IsHeightCompatible M₀ H₀ →
          (∀ b ∈ D.boundaryVertices, H₀ b = h_disc b) →
          (∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∈ closure R) →
          (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
            Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_bd) →
          (∀ b ∈ D.boundaryVertices,
            |(n : ℝ)⁻¹ * (h_disc b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd) →
          (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋) ∈ D.vertices →
          Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - η)) ≤
            (Nat.card {M : DimerCovering D //
              ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
                (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
                ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v} : ℝ) := by
  classical
  have hfr_ne := nonempty_frontier_of_open_bounded hopen hbdd hne_R
  set S_ent : ℝ := lozengeEntropy R H_star
  by_cases hS_le : S_ent ≤ η
  · obtain ⟨x₀, hx₀⟩ := hne_R
    have hinf_pos : 0 < Metric.infDist x₀ (frontier R) :=
      (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
        fun hfr ↦ hfr.2 (hopen.interior_eq.symm ▸ hx₀)
    let r_K : ℝ := min r_max (Metric.infDist x₀ (frontier R) / 2)
    have hr_K_pos : 0 < r_K := lt_min hr_max (half_pos hinf_pos)
    have ⟨hK_comp, hKR⟩ := isCompact_and_subset_of_infDist_ge hopen hbdd hr_K_pos
    refine ⟨r_K, x₀, 1, 1, 1, hr_K_pos, min_le_left _ _, hx₀,
      ⟨subset_closure hx₀, (min_le_right _ _).trans (half_le_self hinf_pos.le)⟩,
      hK_comp, hKR, zero_lt_one, zero_lt_one,
      fun n _ D h_disc M₀ H₀ hM₀ hbd₀ _ _ _ _ _ ↦ ?_⟩
    have : Nonempty {M : DimerCovering D //
        ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
          (∀ b ∈ D.boundaryVertices, H b = h_disc b) ∧
          ∀ v ∈ D.vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉
            {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)} → H v = H₀ v} :=
      ⟨⟨M₀, ⟨H₀, hM₀, hbd₀, fun _ _ _ ↦ rfl⟩⟩⟩
    exact (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))).trans
      (by exact_mod_cast Nat.card_pos)
  have hS_pos : 0 < S_ent := hη.trans (lt_of_not_ge hS_le)
  let α : ℝ := min (1 / 8) (η / (16 * S_ent))
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_8 : α ≤ 1 / 8 := min_le_left _ _
  have h2αS : 2 * α * S_ent ≤ η / 8 :=
    (mul_le_mul_of_nonneg_right (min_le_right (1 / 8 : ℝ) (η / (16 * S_ent)))
      (show 0 ≤ 2 * S_ent by positivity)).trans_eq' (by ring) |>.trans_eq (by field_simp; ring)
  obtain ⟨m, z, r, c, hdisj, hr_pos, hc_pos, hzR, hQR, _, hpliq, hslack, hlin, hsum_raw⟩ :=
    exists_disjoint_liquid_boxes_entropy_ge hopen hbdd hstar_mem.1 (by positivity : 0 < η / 8) hα0
  have hm_pos : 0 < m := by_contra fun hm0 ↦ by
    have hm_eq := Nat.eq_zero_of_not_pos hm0; subst hm_eq; simp at hsum_raw; linarith
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let p : Fin m → ℝ × ℝ := fun i ↦ gradientPair H_star (z i)
  let A : Fin m → ℝ := fun i ↦ 2 * (1 - α) * r i
  have hA_pos : ∀ i : Fin m, 0 < A i := fun i ↦
    mul_pos (show 0 < 2 * (1 - α) by linarith) (hr_pos i)
  have hsum_shrunk : S_ent - η / 4 ≤ ∑ i : Fin m, (A i) ^ 2 * lozengeSurfaceTension (p i) := by
    rw [show ∑ i : Fin m, (A i) ^ 2 * lozengeSurfaceTension (p i) =
        (1 - α) ^ 2 * ∑ i : Fin m, (2 * r i) ^ 2 * lozengeSurfaceTension (p i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [A]; ring]
    calc S_ent - η / 4 ≤ (1 - 2 * α) * (S_ent - η / 8) := by nlinarith
      _ ≤ (1 - α) ^ 2 * (S_ent - η / 8) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      _ ≤ (1 - α) ^ 2 * ∑ i : Fin m, (2 * r i) ^ 2 * lozengeSurfaceTension (p i) :=
        mul_le_mul_of_nonneg_left hsum_raw (sq_nonneg _)
  let s_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ (c i * α / 10) * r i)
  have hs_min_pos : 0 < s_min := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin m ↦ (c i * α / 10) * r i)
    dsimp only [s_min]; rw [hi]; have := hc_pos i; have := hr_pos i; positivity
  have hs_min_le : ∀ i : Fin m, s_min ≤ (c i * α / 10) * r i := fun i ↦
    Finset.inf'_le (fun j : Fin m ↦ (c j * α / 10) * r j) (Finset.mem_univ i)
  have hd_each : ∀ i : Fin m, ∃ d_i : ℝ, 0 < d_i ∧
      ∀ x ∈ Metric.closedBall (z i) (r i), d_i ≤ Metric.infDist x (frontier R) := fun i ↦ by
    obtain ⟨x_i, hx_i, hmin⟩ := (isCompact_closedBall (z i) (r i)).exists_isMinOn
      ⟨z i, Metric.mem_closedBall_self (hr_pos i).le⟩
      (Metric.continuous_infDist_pt (frontier R)).continuousOn
    exact ⟨Metric.infDist x_i (frontier R), (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
      fun hfr ↦ hfr.2 (hopen.interior_eq.symm ▸ hQR i hx_i), fun x hx ↦ hmin hx⟩
  choose d_box hd_pos hd_le using hd_each
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty d_box
  have hd_min_pos : 0 < d_min := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d_box
    dsimp only [d_min]; rw [hi]; exact hd_pos i
  let r_K : ℝ := min r_max (min (d_min / 4) (s_min / 100))
  have hr_K_pos : 0 < r_K := lt_min hr_max (lt_min (by positivity) (by positivity))
  have hr_K_le_d : r_K ≤ d_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_K_le_s : r_K ≤ s_min / 100 := (min_le_right _ _).trans (min_le_right _ _)
  let K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
  have ⟨hK_comp, hKR⟩ := isCompact_and_subset_of_infDist_ge hopen hbdd hr_K_pos
  have hQK : ∀ i : Fin m, Metric.closedBall (z i) (r i) ⊆ K := fun i x hx ↦
    ⟨subset_closure (hQR i hx),
      by linarith [(Finset.inf'_le d_box (Finset.mem_univ i)).trans (hd_le i x hx)]⟩
  let x₀ : ℝ × ℝ := z ⟨0, hm_pos⟩
  have hx₀K : x₀ ∈ K := hQK ⟨0, hm_pos⟩ (Metric.mem_closedBall_self (hr_pos ⟨0, hm_pos⟩).le)
  obtain ⟨U, r_U, hr_U_pos, _, _, hKU, _, _, _, hdichot⟩ :=
    exists_interior_connected_dichotomy hopen hbdd hconn (hzR ⟨0, hm_pos⟩) hK_comp hKR hx₀K
  let r_bd : ℝ := min (r_U / 2) (min (r_K / 2) (s_min / 200))
  have hr_bd_pos : 0 < r_bd :=
    lt_min (half_pos hr_U_pos) (lt_min (half_pos hr_K_pos) (by positivity))
  have hr_bd_U : r_bd ≤ r_U / 2 := min_le_left _ _
  have hr_bd_K : r_bd ≤ r_K / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_bd_s : r_bd ≤ s_min / 200 := (min_le_right _ _).trans (min_le_right _ _)
  let η_bd : ℝ := s_min / 200
  let V_tot : ℝ := ∑ i : Fin m, (A i) ^ 2
  have hV_pos : 0 < V_tot := lt_of_lt_of_le (sq_pos_of_pos (hA_pos ⟨0, hm_pos⟩))
    (Finset.single_le_sum (f := fun i : Fin m ↦ (A i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m)))
  let ε_box : ℝ := η / (4 * V_tot)
  have hε_box_pos : 0 < ε_box := by positivity
  let δ_box : Fin m → ℝ := fun i ↦ s_min / (100 * A i)
  have hδ_pos : ∀ i : Fin m, 0 < δ_box i := fun i ↦
    div_pos hs_min_pos (mul_pos (by norm_num) (hA_pos i))
  have hbox_ev : ∀ i : Fin m, ∃ L_min : ℕ, ∀ L ≥ L_min, ∀ (a b : ℤ) (c_off : ℝ),
      Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension (p i) - ε_box)) ≤
        (Nat.card (BoxNearAffine (p i) a b L c_off (δ_box i * (L : ℝ))) : ℝ) := fun i ↦
    Filter.eventually_atTop.mp
      (eventually_card_boxHeights_near_affine_ge (hpliq i) (hδ_pos i) hε_box_pos)
  choose L_min hL_min using hbox_ev
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hr_min_pos : 0 < r_min := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
    dsimp only [r_min]; rw [hi]; exact hr_pos i
  have hr_min_le : ∀ i : Fin m, r_min ≤ r i := fun i ↦ Finset.inf'_le r (Finset.mem_univ i)
  let A_min : ℝ := 2 * (1 - α) * r_min
  have hA_min_pos : 0 < A_min := mul_pos (show 0 < 2 * (1 - α) by linarith) hr_min_pos
  let L_max : ℕ := Finset.univ.sup' Finset.univ_nonempty L_min
  let C_err : ℝ := ∑ i : Fin m, 6 * A i * |lozengeSurfaceTension (p i) - ε_box|
  let N₀ : ℕ := max 4 (max (⌈4 / r_U⌉₊ + 1) (max (⌈4 / r_K⌉₊ + 1)
    (max (⌈2 / (α * r_min)⌉₊ + 1)
      (max (⌈((L_max + 4 : ℕ) : ℝ) / A_min⌉₊ + 1) (⌈2 * C_err / η⌉₊ + 1)))))
  refine ⟨r_K, x₀, r_bd, η_bd, N₀, hr_K_pos, min_le_left _ _, hzR ⟨0, hm_pos⟩, hx₀K, hK_comp, hKR,
    hr_bd_pos, by positivity, fun n hnN₀ D h_disc M₀ H₀ hM₀ hbd₀ hD_cl hbd_near hfront_near
      hdisc_close hv₀ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 4 ≤ n := (le_max_left _ _).trans hnN₀; positivity
  have hceil : ∀ x : ℝ, ⌈x⌉₊ + 1 ≤ n → x < (n : ℝ) := fun x hx ↦
    (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hx)
  have h4_rUn : 4 < r_U * (n : ℝ) := by
    have h1 := hceil _ (((le_max_left _ _).trans (le_max_right _ _)).trans hnN₀)
    linarith [(div_lt_iff₀ hr_U_pos).mp h1]
  have hn_inv_rK : (n : ℝ)⁻¹ < r_K := by
    have h1 := hceil _ (((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans hnN₀)
    rw [inv_lt_iff_one_lt_mul₀ hn_pos]; linarith [(div_lt_iff₀ hr_K_pos).mp h1]
  have hn_inv_αr : ∀ i : Fin m, (n : ℝ)⁻¹ ≤ (α / 2) * r i := fun i ↦ by
    have h3 := (div_lt_iff₀ (mul_pos hα0 hr_min_pos)).mp (hceil _ (((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hnN₀))
    have := mul_le_mul_of_nonneg_left (hr_min_le i) hα0.le
    exact (inv_le_iff_one_le_mul₀ hn_pos).mpr (by nlinarith)
  have hAn_ge : ∀ i : Fin m, ((L_max + 4 : ℕ) : ℝ) ≤ A i * (n : ℝ) := fun i ↦ by
    have h3 := (div_lt_iff₀ hA_min_pos).mp (hceil _ (((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hnN₀))
    have hA_le : A_min ≤ A i := by dsimp only [A_min, A]; nlinarith [hr_min_le i]
    exact (by linarith : ((L_max + 4 : ℕ) : ℝ) ≤ A_min * (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right hA_le hn_pos.le)
  have hCerr_le : C_err * (n : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hη).mp (hceil _ (((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hnN₀))
    nlinarith
  have hU_fill : ∀ u : ℤ × ℤ, (n : ℝ)⁻¹ • toShiftedReal u ∈ U →
      u ∈ D.vertices ∧ D.IsInteriorVertex u := by
    rcases hdichot n D h4_rUn hD_cl (fun b hb ↦ by
      obtain ⟨w, hw, hdw⟩ := hbd_near b hb; exact ⟨w, hw, hdw.trans_le hr_bd_U⟩) with
      ⟨_, hfill⟩ | ⟨hnot, _⟩
    · exact hfill
    · exact (hnot hv₀).elim
  let r' : Fin m → ℝ := fun i ↦ (1 - α) * r i
  let a_box : Fin m → ℤ := fun i ↦ ⌈(n : ℝ) * ((z i).1 - r' i) + 1 / 2⌉
  let b_box : Fin m → ℤ := fun i ↦ ⌈(n : ℝ) * ((z i).2 - r' i)⌉
  let L_box : Fin m → ℕ := fun i ↦ ⌊A i * (n : ℝ)⌋₊ - 2
  have hL_ge : ∀ i : Fin m, L_min i ≤ L_box i := fun i ↦ by
    have := Nat.le_floor (hAn_ge i); have := Finset.le_sup' L_min (Finset.mem_univ i)
    dsimp only [L_box]; omega
  have hL_bounds : ∀ i : Fin m,
      A i * (n : ℝ) - 3 ≤ (L_box i : ℝ) ∧ (L_box i : ℝ) ≤ A i * (n : ℝ) - 2 := fun i ↦ by
    have hge4 : (4 : ℝ) ≤ A i * (n : ℝ) := by
      have : (4 : ℝ) ≤ ((L_max + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 L_max
      linarith [hAn_ge i]
    have h2le : 2 ≤ ⌊A i * (n : ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith)
    dsimp only [L_box]; rw [Nat.cast_sub h2le]; norm_num
    exact ⟨by linarith [Nat.lt_floor_add_one (A i * (n : ℝ))],
      by linarith [Nat.floor_le (show 0 ≤ A i * (n : ℝ) by linarith)]⟩
  have hB_in_shrunk : ∀ i : Fin m, ∀ u ∈ latticeBox (a_box i) (b_box i) (L_box i),
      (n : ℝ)⁻¹ • toShiftedReal u ∈ Metric.closedBall (z i) (r' i) := fun i u hu ↦ by
    rw [mem_latticeBox] at hu; rw [closedBall_eq_Icc_prod, mem_prod, mem_Icc, mem_Icc]
    have h1 := Int.le_ceil ((n : ℝ) * ((z i).1 - r' i) + 1 / 2)
    have h2 := Int.ceil_lt_add_one ((n : ℝ) * ((z i).1 - r' i) + 1 / 2)
    have h3 := Int.le_ceil ((n : ℝ) * ((z i).2 - r' i))
    have h4 := Int.ceil_lt_add_one ((n : ℝ) * ((z i).2 - r' i))
    have hL2 := (hL_bounds i).2; have hA_eq : A i = 2 * r' i := by dsimp only [A, r']; ring
    have hu1 : (a_box i : ℝ) ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ (a_box i : ℝ) + (L_box i : ℝ) :=
      ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2.1⟩
    have hu2 : (b_box i : ℝ) ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ (b_box i : ℝ) + (L_box i : ℝ) :=
      ⟨by exact_mod_cast hu.2.2.1, by exact_mod_cast hu.2.2.2⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd]
    exact ⟨⟨by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith,
            by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith⟩,
           ⟨by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith,
            by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith⟩⟩
  have hB_in_Q : ∀ i : Fin m, ∀ u ∈ latticeBox (a_box i) (b_box i) (L_box i),
      (n : ℝ)⁻¹ • toShiftedReal u ∈ Metric.closedBall (z i) (r i) := fun i u hu ↦
    Metric.closedBall_subset_closedBall (by dsimp only [r']; nlinarith [hr_pos i])
      (hB_in_shrunk i u hu)
  have hbd_notK : ∀ b ∈ D.boundaryVertices, (n : ℝ)⁻¹ • toShiftedReal b ∉ K := fun b hb hbK ↦ by
    obtain ⟨w, hw, hdw⟩ := hbd_near b hb
    linarith [hbK.2, Metric.infDist_le_dist_of_mem (x := (n : ℝ)⁻¹ • toShiftedReal b) hw]
  have hδL_le : ∀ i : Fin m, δ_box i * (L_box i : ℝ) ≤ (s_min / 100) * (n : ℝ) := fun i ↦
    (mul_le_mul_of_nonneg_left (by linarith [(hL_bounds i).2] : (L_box i : ℝ) ≤ A i * (n : ℝ))
      (hδ_pos i).le).trans_eq (by have := (hA_pos i).ne'; dsimp only [δ_box]; field_simp)
  have hglued := collar_gluing_fiber_card_ge hopen hbdd hstar_mem.1 hr_K_pos
    (by positivity) (by dsimp only [η_bd]; linarith) hdisj hc_pos hs_min_le hQK hslack hlin
    hn_pos hn_inv_rK hn_inv_αr hM₀ hbd₀ hbd_notK
    (fun w hw hwK ↦ collar_height_close_to_hstar hopen hbdd hne_R hstar_mem.1 hn_pos
      (isDomainHeight_of_isHeightCompatible hM₀) hbd₀ hD_cl hfront_near hdisc_close hw hwK)
    hδL_le hB_in_shrunk hB_in_Q (fun i u hu ↦ (hU_fill u (hKU (hQK i (hB_in_Q i u hu)))).1)
  have hεV : ε_box * (∑ i : Fin m, (A i) ^ 2) = η / 4 := by
    have : ∑ i : Fin m, (A i) ^ 2 ≠ 0 := hV_pos.ne'; dsimp only [ε_box, V_tot]; field_simp
  have hexp := exp_sum_box_ge hn_pos hA_pos hsum_shrunk hεV hCerr_le hL_bounds
  exact (hexp.trans (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
    fun i _ ↦ hL_min i (L_box i) (hL_ge i) (a_box i) (b_box i) _)).trans hglued

/-! ### 5. Concrete Non-Degenerate Witness on `continuumUnitHexagon` -/

/-- Non-degenerate concrete instantiation of `exists_disjoint_liquid_boxes_entropy_ge` on
`continuumUnitHexagon` at its unique positive-entropy variational maximizer, producing a nonempty
finite family of pairwise disjoint closed liquid squares with strictly positive total entropy. -/
theorem exists_disjoint_liquid_boxes_continuumUnitHexagon :
    ∃ (H_star : (ℝ × ℝ) → ℝ) (m : ℕ) (z : Fin m → ℝ × ℝ) (r c : Fin m → ℝ),
      H_star ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      0 < m ∧
      Pairwise (fun i j ↦ Disjoint (Metric.closedBall (z i) (r i))
        (Metric.closedBall (z j) (r j))) ∧
      (∀ i : Fin m, 0 < r i) ∧
      (∀ i : Fin m, 0 < c i) ∧
      (∀ i : Fin m, Metric.closedBall (z i) (r i) ⊆ continuumUnitHexagon) ∧
      (∀ i : Fin m, DifferentiableAt ℝ H_star (z i)) ∧
      (∀ i : Fin m, gradientPair H_star (z i) ∈ liquidSlopeTriangle) ∧
      (∀ i : Fin m, ∀ d : ℝ × ℝ,
        (gradientPair H_star (z i)).1 * d.1 + (gradientPair H_star (z i)).2 * d.2 +
          c i * ‖d‖ ≤ asymmetricSlopeGauge d) ∧
      0 < ∑ i : Fin m, (2 * (1 - 1 / 8 : ℝ) * r i) ^ 2 *
        lozengeSurfaceTension (gradientPair H_star (z i)) := by
  have hopen : IsOpen continuumUnitHexagon := by
    have hcont : Continuous triangularRealNorm := by
      rw [show triangularRealNorm = fun u : ℝ × ℝ ↦ max (max |u.1| |u.2|) |u.1 - u.2| from
        funext triangularRealNorm_def]
      exact (continuous_fst.abs.max continuous_snd.abs).max (continuous_fst.sub continuous_snd).abs
    exact isOpen_Iio.preimage hcont
  have hbdd : Bornology.IsBounded continuumUnitHexagon :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨1, fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hlt : triangularRealNorm u < 1 := hu; rw [triangularRealNorm_def] at hlt
      simpa [Real.norm_eq_abs] using max_le
        (((le_max_left _ _).trans (le_max_left _ _)).trans hlt.le)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le)⟩
  obtain ⟨H_star, hstar_mem, _, _, hstar_pos⟩ :=
    exists_unique_lozengeEntropy_maximizer_continuumUnitHexagon
  obtain ⟨m, z, r, c, hdisj, hr, hc, _, hQR, hdiff, hliq, hslack, _, hsum⟩ :=
    exists_disjoint_liquid_boxes_entropy_ge hopen hbdd hstar_mem.1 (half_pos hstar_pos)
      (by norm_num : (0 : ℝ) < 1 / 8)
  have hsum_pos : 0 < ∑ i : Fin m, (2 * r i) ^ 2 *
      lozengeSurfaceTension (gradientPair H_star (z i)) := by linarith
  have hm_pos : 0 < m := by_contra fun hm0 ↦ by
    have h0 := Nat.eq_zero_of_not_pos hm0; subst h0; simp at hsum_pos
  have hshrunk_pos : 0 < ∑ i : Fin m, (2 * (1 - 1 / 8 : ℝ) * r i) ^ 2 *
      lozengeSurfaceTension (gradientPair H_star (z i)) := by
    have hfac : ∑ i : Fin m, (2 * (1 - 1 / 8 : ℝ) * r i) ^ 2 *
        lozengeSurfaceTension (gradientPair H_star (z i)) =
        (1 - 1 / 8 : ℝ) ^ 2 * ∑ i : Fin m, (2 * r i) ^ 2 *
          lozengeSurfaceTension (gradientPair H_star (z i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]; positivity
  exact ⟨H_star, m, z, r, c, hstar_mem, hm_pos, hdisj, hr, hc, hQR, hdiff, hliq, hslack,
    hshrunk_pos⟩

end PaperLib.Combinatorics.LozengeTiling
