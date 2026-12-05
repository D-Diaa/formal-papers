module

public import PaperLib.Analysis.QuantitativeRectifiability.BiLipschitzCZ
public import PaperLib.Analysis.QuantitativeRectifiability.BiLipschitzPieces
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Lift, Doubling Maximal Bound, and Auxiliary Smearing Lemmas

This module provides analytic building blocks used in the David–Semmes good-$\lambda$
inequality on uniformly rectifiable sets:
1. `MeasureTheory.liftSmoothCompactOddKernel`: lifting a smooth compactly supported odd wavelet
   kernel $\psi : \mathbb{R}^m \to \mathbb{R}$ to $\psi_{\mathrm{ext}} : \mathbb{R}^{m + d} \to
   \mathbb{R}$ agreeing with $\psi$ on $\mathbb{R}^m \times \{0\}$, together with
   `MeasureTheory.isSmoothCompactOddKernel_lift` and
   `MeasureTheory.dyadicScaledKernel_lift_embedLeft`.
2. `MeasureTheory.IsADRegularSetWith.global_upper_bound`,
   `MeasureTheory.IsADRegularSetWith.isDoublingMeasureWith_comap`, and
   `MeasureTheory.IsADRegularSetWith.maximalFunction_L2_bound`: unconditional upper ball-measure
   bound for all radii $r > 0$ on $(d, C)$-ADR sets, doubling property of the restricted Hausdorff
   measure on `Subtype E`, and the strong-type $(2, 2)$ bound for
   `TauCeti.maximalFunction (μH[d].restrict E)`.
3. Auxiliary smearing lemmas: a measurable quasi-nearest-point selector
   (`MeasureTheory.exists_measurable_quasi_nearest`), a dyadic geometric sum bound
   (`MeasureTheory.sum_zpow_neg_le_of_lower_bound`), Hausdorff measure pushforward under
   `euclidEmbedLeft` (`MeasureTheory.map_euclidEmbedLeft_hausdorff`), and finite $\ell^2$
   inequalities (`MeasureTheory.finset_sum_mul_le_sqrt_mul_sqrt`,
   `MeasureTheory.sqrt_sum_sq_add_le`, `MeasureTheory.sqrt_sum_sq_le_sum_abs`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal ContDiff Topology

namespace MeasureTheory

section KernelLift

/-- Continuous linear projection $\mathbb{R}^{m + d} \to \mathbb{R}^m$ onto the first $m$
coordinates. -/
noncomputable def euclidProjLeftCLM (m d : ℕ) :
    EuclideanSpace ℝ (Fin (m + d)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := euclidProjLeft (m := m) (d := d)
      map_add' := fun z₁ z₂ ↦ by
        conv_lhs => rw [← euclidAppend_proj z₁, ← euclidAppend_proj z₂, ← euclidAppend_add]
        exact euclidProjLeft_euclidAppend _ _
      map_smul' := fun c z ↦ by
        conv_lhs => rw [← euclidAppend_proj z, ← euclidAppend_smul]
        exact euclidProjLeft_euclidAppend _ _ }
    1 (fun z ↦ by
      rw [one_mul]
      have h := norm_left_le_norm_euclidAppend
        (euclidProjLeft (m := m) (d := d) z) (euclidProjRight (m := m) (d := d) z)
      rwa [euclidAppend_proj] at h)

@[simp]
theorem euclidProjLeftCLM_apply {m d : ℕ} (z : EuclideanSpace ℝ (Fin (m + d))) :
    euclidProjLeftCLM m d z = euclidProjLeft z := rfl

/-- Continuous linear projection $\mathbb{R}^{m + d} \to \mathbb{R}^d$ onto the last $d$
coordinates. -/
noncomputable def euclidProjRightCLM (m d : ℕ) :
    EuclideanSpace ℝ (Fin (m + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := euclidProjRight (m := m) (d := d)
      map_add' := fun z₁ z₂ ↦ by
        conv_lhs => rw [← euclidAppend_proj z₁, ← euclidAppend_proj z₂, ← euclidAppend_add]
        exact euclidProjRight_euclidAppend _ _
      map_smul' := fun c z ↦ by
        conv_lhs => rw [← euclidAppend_proj z, ← euclidAppend_smul]
        exact euclidProjRight_euclidAppend _ _ }
    1 (fun z ↦ by
      rw [one_mul]
      have h := norm_right_le_norm_euclidAppend
        (euclidProjLeft (m := m) (d := d) z) (euclidProjRight (m := m) (d := d) z)
      rwa [euclidAppend_proj] at h)

@[simp]
theorem euclidProjRightCLM_apply {m d : ℕ} (z : EuclideanSpace ℝ (Fin (m + d))) :
    euclidProjRightCLM m d z = euclidProjRight z := rfl

/-- Lift a wavelet kernel $\psi : \mathbb{R}^m \to \mathbb{R}$ to
$\mathbb{R}^{m + d} \to \mathbb{R}$ by multiplying with a smooth even bump in the last $d$
coordinates. -/
noncomputable def liftSmoothCompactOddKernel {m : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun z ↦
  let b := dorronsoroRawBump d
  ψ (euclidProjLeft z) * ((b (euclidProjRight z) + b (-(euclidProjRight z))) / 2)

theorem isSmoothCompactOddKernel_lift {m : ℕ} (d : ℕ)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    IsSmoothCompactOddKernel (liftSmoothCompactOddKernel d ψ) := by
  let b := dorronsoroRawBump d
  obtain ⟨R_ψ, _, _, hR_ge, _, _, hψ_supp, _, _⟩ := hψ.exists_support_sup_lip_bounds
  rw [isSmoothCompactOddKernel_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + d)) ↦
        ψ (euclidProjLeftCLM m d z)) := hψ.contDiff.comp (euclidProjLeftCLM m d).contDiff
    have h2 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + d)) ↦
        b (euclidProjRightCLM m d z)) := b.contDiff.comp (euclidProjRightCLM m d).contDiff
    have h3 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + d)) ↦
        b (-(euclidProjRightCLM m d z))) :=
      b.contDiff.comp (euclidProjRightCLM m d).contDiff.neg
    exact h1.mul ((h2.add h3).div_const 2)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + d))) (R_ψ + 1)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hgt' : R_ψ + 1 < ‖z‖ := lt_of_not_ge hgt
    have htri : ‖z‖ ≤ ‖euclidProjLeft (m := m) (d := d) z‖ +
        ‖euclidProjRight (m := m) (d := d) z‖ := by
      have h := norm_euclidAppend_le_add
        (euclidProjLeft (m := m) (d := d) z) (euclidProjRight (m := m) (d := d) z)
      rwa [euclidAppend_proj] at h
    rcases le_or_gt R_ψ ‖euclidProjLeft (m := m) (d := d) z‖ with hL | hL
    · apply hz
      dsimp only [liftSmoothCompactOddKernel]
      rw [hψ_supp _ hL, zero_mul]
    · have hR : 1 ≤ ‖euclidProjRight (m := m) (d := d) z‖ := by linarith
      have hb1 : b (euclidProjRight (m := m) (d := d) z) = 0 := by
        refine b.zero_of_le_dist ?_
        rw [dist_zero_right]; exact hR
      have hb2 : b (-(euclidProjRight (m := m) (d := d) z)) = 0 := by
        refine b.zero_of_le_dist ?_
        rw [dist_zero_right, norm_neg]; exact hR
      apply hz
      dsimp only [liftSmoothCompactOddKernel]
      rw [hb1, hb2]; ring
  · intro z
    have hL : euclidProjLeft (m := m) (d := d) (-z) = -(euclidProjLeft z) :=
      (euclidProjLeftCLM m d).map_neg z
    have hR : euclidProjRight (m := m) (d := d) (-z) = -(euclidProjRight z) :=
      (euclidProjRightCLM m d).map_neg z
    dsimp only [liftSmoothCompactOddKernel]
    rw [hL, hR, neg_neg, hψ.2.2, add_comm]
    ring

@[simp]
theorem liftSmoothCompactOddKernel_embedLeft {m : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    liftSmoothCompactOddKernel d ψ (euclidEmbedLeft (d := d) x) = ψ x := by
  dsimp only [liftSmoothCompactOddKernel]
  rw [euclidProjLeft_euclidEmbedLeft, euclidProjRight_euclidEmbedLeft, neg_zero]
  have hb0 : dorronsoroRawBump d 0 = 1 :=
    (dorronsoroRawBump d).one_of_mem_closedBall
      (Metric.mem_closedBall_self (le_of_lt (dorronsoroRawBump d).rIn_pos))
  rw [hb0]
  ring

theorem dyadicScaledKernel_lift_embedLeft {m : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℤ) (x y : EuclideanSpace ℝ (Fin m)) :
    dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
        (euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y) =
      dyadicScaledKernel d ψ k (x - y) := by
  rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply]
  have hsub : euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y =
      euclidEmbedLeft (d := d) (x - y) := by
    calc euclidEmbedLeft (d := d) x - euclidEmbedLeft (d := d) y
        = euclidAppend x 0 - euclidAppend y 0 := rfl
      _ = euclidAppend (x - y) (0 - 0) := (euclidAppend_sub x y 0 0).symm
      _ = euclidEmbedLeft (d := d) (x - y) := by rw [sub_self]; rfl
  have hsmul : (2 : ℝ) ^ (-k) • euclidEmbedLeft (d := d) (x - y) =
      euclidEmbedLeft (d := d) ((2 : ℝ) ^ (-k) • (x - y)) := by
    calc (2 : ℝ) ^ (-k) • euclidEmbedLeft (d := d) (x - y)
        = (2 : ℝ) ^ (-k) • euclidAppend (x - y) 0 := rfl
      _ = euclidAppend ((2 : ℝ) ^ (-k) • (x - y)) ((2 : ℝ) ^ (-k) • 0) :=
          (euclidAppend_smul _ _ _).symm
      _ = euclidEmbedLeft (d := d) ((2 : ℝ) ^ (-k) • (x - y)) := by rw [smul_zero]; rfl
  rw [hsub, hsmul, liftSmoothCompactOddKernel_embedLeft]

end KernelLift

section GlobalADRAndMaximal

/-- **Global upper ball-measure bound for $(d, C)$-ADR sets.** For $1 \le d$ and any $(d, C)$-ADR
set $E \subseteq \mathbb{R}^m$, the $d$-dimensional Hausdorff measure of $E \cap B(x, r)$ is
bounded by $12^m C r^d$ for *every* $x \in E$ and *every* radius $r > 0$ (without assuming
$r \le \mathrm{diam}(E)$). -/
theorem IsADRegularSetWith.global_upper_bound {m d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) :
    μH[d] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal ((12 : ℝ) ^ m * C * r ^ d) := by
  have hC_pos : 0 < C := hE.pos_constant
  by_cases hle : ENNReal.ofReal r ≤ Metric.ediam E
  · refine (hE.upper_bound hx hr hle).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (1 : ℝ) ≤ (12 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    calc C * r ^ d = 1 * (C * r ^ d) := (one_mul _).symm
      _ ≤ (12 : ℝ) ^ m * (C * r ^ d) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (12 : ℝ) ^ m * C * r ^ d := by ring
  · have hlt : Metric.ediam E < ENNReal.ofReal r := lt_of_not_ge hle
    have hdiam_lt_top : Metric.ediam E < ⊤ := hlt.trans ENNReal.ofReal_lt_top
    have hdiam_pos : 0 < Metric.ediam E := hE.ediam_pos hd
    set D : ℝ := (Metric.ediam E).toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt_top.ne
    have hD_eq : Metric.ediam E = ENNReal.ofReal D := (ENNReal.ofReal_toReal hdiam_lt_top.ne).symm
    have hDr : D < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hD_eq ▸ hlt)
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
      by_contra hsub
      have : Subsingleton (EuclideanSpace ℝ (Fin m)) := not_nontrivial_iff_subsingleton.mp hsub
      have hzero : Metric.ediam E = 0 := Metric.ediam_subsingleton Set.subsingleton_of_subsingleton
      exact hdiam_pos.ne' hzero
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball
        E (fun z ↦ z) (fun _ ↦ D / 6) (D / 6) (fun _ _ ↦ le_rfl) 4 (by norm_num)
    have hu_ball_sub : ∀ z ∈ u, Metric.ball z (D / 6) ⊆ Metric.ball x (2 * D) := by
      intro z hz w hw
      rw [Metric.mem_ball] at hw ⊢
      have hzx : dist z x ≤ D := by
        have hed := Metric.edist_le_ediam_of_mem (hu_sub hz) hx
        rw [hD_eq, edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hed
      calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
        _ < D / 6 + D := add_lt_add_of_lt_of_le hw hzx
        _ < 2 * D := by linarith
    have hfin_bound : ∀ F : Finset (EuclideanSpace ℝ (Fin m)),
        (F : Set (EuclideanSpace ℝ (Fin m))) ⊆ u → F.card ≤ 12 ^ m := by
      intro F hFu
      set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
      have hB₁_pos : 0 < volume B₁ := Metric.measure_ball_pos volume 0 zero_lt_one
      have hB₁_lt : volume B₁ < ⊤ := measure_ball_lt_top
      have hvol_small : ∀ z ∈ u, volume (Metric.ball z (D / 6)) =
          ENNReal.ofReal ((D / 6) ^ m) * volume B₁ := fun z _ ↦ by
        rw [Measure.addHaar_ball volume z (by positivity), finrank_euclideanSpace_fin]
      have hvol_big : volume (Metric.ball x (2 * D)) =
          ENNReal.ofReal ((2 * D) ^ m) * volume B₁ := by
        rw [Measure.addHaar_ball volume x (by positivity), finrank_euclideanSpace_fin]
      have hF_disj : (F : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
          (fun z ↦ Metric.ball z (D / 6)) := hu_disj.subset hFu
      have hsum_le : ∑ z ∈ F, volume (Metric.ball z (D / 6)) ≤
          volume (Metric.ball x (2 * D)) := by
        rw [← measure_biUnion_finset hF_disj (fun _ _ ↦ measurableSet_ball)]
        exact measure_mono (Set.iUnion₂_subset fun z hz ↦ hu_ball_sub z (hFu hz))
      have hsum_eq : ∑ z ∈ F, volume (Metric.ball z (D / 6)) =
          (F.card : ℝ≥0∞) * (ENNReal.ofReal ((D / 6) ^ m) * volume B₁) := by
        calc ∑ z ∈ F, volume (Metric.ball z (D / 6))
            = ∑ _z ∈ F, (ENNReal.ofReal ((D / 6) ^ m) * volume B₁) :=
              Finset.sum_congr rfl fun z hz ↦ hvol_small z (hFu hz)
          _ = (F.card : ℝ≥0∞) * (ENNReal.ofReal ((D / 6) ^ m) * volume B₁) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, hvol_big] at hsum_le
      have h12 : ENNReal.ofReal ((2 * D) ^ m) =
          ((12 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((D / 6) ^ m) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; rw [← mul_pow]; congr 1; ring
      rw [h12, mul_assoc] at hsum_le
      have hpos_fac : ENNReal.ofReal ((D / 6) ^ m) * volume B₁ ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hB₁_pos.ne'
      have hfin_fac : ENNReal.ofReal ((D / 6) ^ m) * volume B₁ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₁_lt.ne
      have hle_nat : (F.card : ℝ≥0∞) ≤ ((12 ^ m : ℕ) : ℝ≥0∞) :=
        (ENNReal.mul_le_mul_iff_left hpos_fac hfin_fac).mp hsum_le
      exact Nat.cast_le.mp hle_nat
    have hu_fin : u.Finite := by
      by_contra hinf
      obtain ⟨F, hFu, hF_card⟩ := (Set.Infinite.exists_subset_card_eq hinf (12 ^ m + 1))
      have hle_card := hfin_bound F hFu
      omega
    let F_u : Finset (EuclideanSpace ℝ (Fin m)) := hu_fin.toFinset
    have hFu_card : F_u.card ≤ 12 ^ m :=
      hfin_bound F_u (by simp [F_u])
    have hE_cov : E ⊆ ⋃ z ∈ F_u, E ∩ Metric.ball z (2 * D / 3) := by
      intro y hy
      obtain ⟨z, hzu, hball⟩ := hu_cov y hy
      refine Set.mem_iUnion₂.mpr ⟨z, hu_fin.mem_toFinset.mpr hzu, hy, ?_⟩
      have hmem := hball (Metric.mem_ball_self (show 0 < D / 6 by positivity))
      simpa [show (4 : ℝ) * (D / 6) = 2 * D / 3 by ring] using hmem
    calc μH[d] (E ∩ Metric.ball x r)
        ≤ μH[d] E := measure_mono Set.inter_subset_left
      _ ≤ μH[d] (⋃ z ∈ F_u, E ∩ Metric.ball z (2 * D / 3)) := measure_mono hE_cov
      _ ≤ ∑ z ∈ F_u, μH[d] (E ∩ Metric.ball z (2 * D / 3)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ F_u, ENNReal.ofReal (C * (2 * D / 3) ^ d) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzu : z ∈ u := hu_fin.mem_toFinset.mp hz
          refine hE.upper_bound (hu_sub hzu) (by positivity) ?_
          rw [hD_eq]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = (F_u.card : ℝ≥0∞) * ENNReal.ofReal (C * (2 * D / 3) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((12 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * (2 * D / 3) ^ d) :=
          mul_le_mul_left (Nat.cast_le.mpr hFu_card) _
      _ ≤ ENNReal.ofReal ((12 : ℝ) ^ m * C * r ^ d) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          have hpow : (2 * D / 3) ^ d ≤ r ^ d :=
            pow_le_pow_left₀ (by positivity) (by linarith) d
          calc (12 : ℝ) ^ m * (C * (2 * D / 3) ^ d)
              = (12 : ℝ) ^ m * C * (2 * D / 3) ^ d := by ring
            _ ≤ (12 : ℝ) ^ m * C * r ^ d :=
                mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Pushforward identity relating the comap of `μH[d].restrict E` to `Subtype E` with
`μH[d].restrict E` itself. -/
private theorem map_subtype_comap_restrict {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : MeasurableSet E) :
    Measure.map (Subtype.val : E → EuclideanSpace ℝ (Fin m))
      (Measure.comap Subtype.val (μH[d].restrict E)) = μH[d].restrict E := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr ht)
      _ (measurable_subtype_coe hs),
    Subtype.image_preimage_coe, Set.inter_comm, Measure.restrict_apply (hs.inter hE),
    Measure.restrict_apply hs, Set.inter_assoc, Set.inter_self]

/-- **Doubling property on `Subtype E`** for a $(d, C)$-ADR set $E \subseteq \mathbb{R}^m$ with
$1 \le d$. -/
theorem IsADRegularSetWith.isDoublingMeasureWith_comap {m d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E) :
    IsDoublingMeasureWith (Real.toNNReal ((12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d + 1))
      (Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin m)) (μH[d].restrict E)) := by
  set D_E : ℝ≥0 := Real.toNNReal ((12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d + 1)
  have hC_pos : 0 < C := hE.pos_constant
  have hDE_val : (D_E : ℝ) = (12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d + 1 :=
    Real.coe_toNNReal _ (by positivity)
  have hDE_ge1 : (1 : ℝ≥0∞) ≤ (D_E : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal, hDE_val]
    have hnonneg : (0 : ℝ) ≤ (12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d := by positivity
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro x r hr
  have hcomap_cb : ∀ s : ℝ,
      Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin m)) (μH[d].restrict E)
          (Metric.closedBall x s) =
        μH[d] (E ∩ Metric.closedBall x.1 s) := fun s ↦ by
    have hpre : Metric.closedBall x s = Subtype.val ⁻¹' Metric.closedBall x.1 s := rfl
    rw [hpre, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦
        (MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet).measurableSet_image.mpr
        ht) _ (measurable_subtype_coe Metric.isClosed_closedBall.measurableSet),
      Subtype.image_preimage_coe, Set.inter_comm,
      Measure.restrict_apply
        (Metric.isClosed_closedBall.measurableSet.inter hE.isClosed.measurableSet),
      Set.inter_assoc, Set.inter_self, Set.inter_comm]
  rw [hcomap_cb (2 * r), hcomap_cb r]
  by_cases hle : ENNReal.ofReal r ≤ Metric.ediam E
  · have hup : μH[d] (E ∩ Metric.closedBall x.1 (2 * r)) ≤
        ENNReal.ofReal ((12 : ℝ) ^ m * C * (3 * r) ^ d) := by
      refine (measure_mono (Set.inter_subset_inter_right E
        (Metric.closedBall_subset_ball (show 2 * r < 3 * r by linarith)))).trans ?_
      exact hE.global_upper_bound hd x.2 (by positivity)
    have hlo : ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[d] (E ∩ Metric.closedBall x.1 r) :=
      (hE.lower_bound x.2 hr hle).trans
        (measure_mono (Set.inter_subset_inter_right E Metric.ball_subset_closedBall))
    calc μH[d] (E ∩ Metric.closedBall x.1 (2 * r))
        ≤ ENNReal.ofReal ((12 : ℝ) ^ m * C * (3 * r) ^ d) := hup
      _ ≤ (D_E : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D_E.coe_nonneg, hDE_val]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow]
          have h1 : (12 : ℝ) ^ m * C * ((3 : ℝ) ^ d * r ^ d) =
              ((12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d) * (C⁻¹ * r ^ d) := by
            field_simp [hC_pos.ne']
          rw [h1]
          nlinarith [show (0 : ℝ) ≤ C⁻¹ * r ^ d by positivity]
      _ ≤ (D_E : ℝ≥0∞) * μH[d] (E ∩ Metric.closedBall x.1 r) := mul_le_mul_right hlo _
  · have hlt : Metric.ediam E < ENNReal.ofReal r := lt_of_not_ge hle
    have hsub : E ⊆ Metric.closedBall x.1 r := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      have hed : edist y x.1 < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem hy x.2).trans_lt hlt
      rw [edist_dist] at hed
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).mp hed).le
    rw [Set.inter_eq_left.mpr hsub,
      Set.inter_eq_left.mpr (hsub.trans (Metric.closedBall_subset_closedBall (by linarith)))]
    exact le_mul_of_one_le_left bot_le hDE_ge1

/-- **Strong-type $(2, 2)$ bound for the centered Hardy–Littlewood maximal operator on a
$(d, C)$-ADR set.** -/
theorem IsADRegularSetWith.maximalFunction_L2_bound {m d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    (hC : 0 < C) :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsADRegularSetWith d C E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
          ∫⁻ x in E, (TauCeti.maximalFunction (μH[d].restrict E) f x) ^ (2 : ℝ) ∂μH[d] ≤
            ENNReal.ofReal C_M * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
  set D_E : ℝ≥0 := Real.toNNReal ((12 : ℝ) ^ m * C ^ 2 * (3 : ℝ) ^ d + 1)
  have hDE_pos : 0 < (D_E : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  refine ⟨8 * (D_E : ℝ) ^ 3, by positivity, fun E hE f hf ↦ ?_⟩
  let μ_E : Measure E := Measure.comap Subtype.val (μH[d].restrict E)
  have hmap : Measure.map (Subtype.val : E → EuclideanSpace ℝ (Fin m)) μ_E =
      μH[d].restrict E := map_subtype_comap_restrict hE.isClosed.measurableSet
  have hdoub : IsDoublingMeasureWith D_E μ_E := hE.isDoublingMeasureWith_comap hd
  let fm := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict E] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hM_congr : TauCeti.maximalFunction (μH[d].restrict E) f =
      TauCeti.maximalFunction (μH[d].restrict E) fm := by
    ext x
    exact TauCeti.maximalFunction_congr_ae
      (hfm_ae.mono fun y hy ↦ by rw [hy])
  have hM_pull : ∀ x : E,
      TauCeti.maximalFunction (μH[d].restrict E) fm x.1 =
        TauCeti.maximalFunction μ_E (fm ∘ Subtype.val) x := fun x ↦ by
    rw [TauCeti.maximalFunction_def, TauCeti.maximalFunction_def]
    refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    rw [setLAverage_eq, setLAverage_eq]
    have hball_pre : Metric.ball x r = Subtype.val ⁻¹' Metric.ball x.1 r := rfl
    have hμ_eq : (μH[d].restrict E) (Metric.ball x.1 r) = μ_E (Metric.ball x r) := by
      rw [← hmap, Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet,
        hball_pre]
    have hint_eq : ∫⁻ y in Metric.ball x.1 r, ‖fm y‖ₑ ∂(μH[d].restrict E) =
        ∫⁻ y in Metric.ball x r, ‖(fm ∘ Subtype.val) y‖ₑ ∂μ_E := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator Metric.isOpen_ball.measurableSet, ← hmap,
        lintegral_map ((hfm_meas.eNorm).indicator Metric.isOpen_ball.measurableSet)
          measurable_subtype_coe]
      refine lintegral_congr fun y ↦ ?_
      rw [hball_pre]
      by_cases hy : y.1 ∈ Metric.ball x.1 r
      · have hy' : y ∈ Subtype.val ⁻¹' Metric.ball x.1 r := hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']; rfl
      · have hy' : y ∉ Subtype.val ⁻¹' Metric.ball x.1 r := hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [hμ_eq, hint_eq]
  have hM_meas : Measurable (TauCeti.maximalFunction (μH[d].restrict E) fm) := by
    have := hE.isLocallyFiniteMeasure_restrict
    have : SigmaFinite (μH[d].restrict E) := inferInstance
    exact TauCeti.measurable_maximalFunction_of_sFinite hfm_meas.eNorm.aemeasurable
  have hlhs : ∫⁻ x in E, (TauCeti.maximalFunction (μH[d].restrict E) f x) ^ (2 : ℝ) ∂μH[d] =
      ∫⁻ x : E, (TauCeti.maximalFunction μ_E (fm ∘ Subtype.val) x) ^ (2 : ℝ) ∂μ_E := by
    rw [hM_congr]
    have hM_pow : Measurable
        (fun x ↦ (TauCeti.maximalFunction (μH[d].restrict E) fm x) ^ (2 : ℝ)) :=
      hM_meas.pow_const (2 : ℝ)
    calc ∫⁻ x, (TauCeti.maximalFunction (μH[d].restrict E) fm x) ^ (2 : ℝ) ∂(μH[d].restrict E)
        = ∫⁻ x, (TauCeti.maximalFunction (μH[d].restrict E) fm x) ^ (2 : ℝ)
            ∂(Measure.map Subtype.val μ_E) := by rw [hmap]
      _ = ∫⁻ x : E, (TauCeti.maximalFunction (μH[d].restrict E) fm x.1) ^ (2 : ℝ) ∂μ_E :=
            lintegral_map hM_pow measurable_subtype_coe
      _ = ∫⁻ x : E, (TauCeti.maximalFunction μ_E (fm ∘ Subtype.val) x) ^ (2 : ℝ) ∂μ_E :=
            lintegral_congr fun x ↦ by rw [hM_pull x]
  have hrhs : ∫⁻ y : E, ‖(fm ∘ Subtype.val) y‖ₑ ^ (2 : ℝ) ∂μ_E =
      ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
    have h1 : ∫⁻ y in E, ENNReal.ofReal (fm y ^ 2) ∂μH[d] =
        ∫⁻ y : E, ‖(fm ∘ Subtype.val) y‖ₑ ^ (2 : ℝ) ∂μ_E := by
      have hfm_sq : Measurable (fun y ↦ ENNReal.ofReal (fm y ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hfm_meas.pow_const 2)
      rw [← hmap, lintegral_map hfm_sq measurable_subtype_coe]
      refine lintegral_congr fun y ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← h1]
    exact lintegral_congr_ae (hfm_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hlhs, ← hrhs]
  have hbound := hdoub.lintegral_rpow_maximalFunction_le
    (hfm_meas.comp measurable_subtype_coe).aemeasurable (by norm_num : (1 : ℝ) < 2)
  have hconst : ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1)) * (D_E : ℝ≥0∞) ^ 3 =
      ENNReal.ofReal (8 * (D_E : ℝ) ^ 3) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow D_E.coe_nonneg,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  rwa [hconst] at hbound

end GlobalADRAndMaximal

section SmearingHelpers

/-- Elementary measurable quasi-nearest-point selector into any compact nonempty subset
$K \subseteq \mathbb{R}^m$, built via a countable dense sequence and `Nat.find`. -/
theorem exists_measurable_quasi_nearest {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      Measurable p ∧ (∀ y, p y ∈ K) ∧
      ∀ y, y ∉ K → Metric.infDist y K ≤ dist y (p y) ∧
        dist y (p y) < (5 / 4 : ℝ) * Metric.infDist y K := by
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨q_sub, hq_dense⟩ := TopologicalSpace.exists_dense_seq K
  let q : ℕ → EuclideanSpace ℝ (Fin m) := fun n ↦ (q_sub n).1
  have hq_mem : ∀ n, q n ∈ K := fun n ↦ (q_sub n).2
  have hex : ∀ y, y ∉ K → ∃ n : ℕ, dist y (q n) < (5 / 4 : ℝ) * Metric.infDist y K := by
    intro y hy
    have hd_pos : 0 < Metric.infDist y K := (hK_cpt.isClosed.notMem_iff_infDist_pos hK_ne).mp hy
    have hlt1 : Metric.infDist y K < (9 / 8 : ℝ) * Metric.infDist y K := by linarith
    obtain ⟨z, hzK, hdz⟩ := (Metric.infDist_lt_iff hK_ne).mp hlt1
    have hopen : IsOpen (Metric.ball (⟨z, hzK⟩ : K) ((1 / 8 : ℝ) * Metric.infDist y K)) :=
      Metric.isOpen_ball
    have hne : (Metric.ball (⟨z, hzK⟩ : K) ((1 / 8 : ℝ) * Metric.infDist y K)).Nonempty :=
      ⟨⟨z, hzK⟩, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨n, hn⟩ := hq_dense.exists_mem_open hopen hne
    refine ⟨n, ?_⟩
    have hdzq : dist z (q n) < (1 / 8 : ℝ) * Metric.infDist y K := by
      rw [dist_comm]; exact Metric.mem_ball.mp hn
    calc dist y (q n) ≤ dist y z + dist z (q n) := dist_triangle y z (q n)
      _ < (9 / 8 : ℝ) * Metric.infDist y K + (1 / 8 : ℝ) * Metric.infDist y K :=
          add_lt_add hdz hdzq
      _ = (5 / 4 : ℝ) * Metric.infDist y K := by ring
  classical
  let p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y ↦
    if hy : y ∉ K then q (Nat.find (hex y hy)) else q 0
  have hp_mem : ∀ y, p y ∈ K := fun y ↦ by
    dsimp only [p]; split_ifs <;> exact hq_mem _
  have hp_prop : ∀ y, y ∉ K → Metric.infDist y K ≤ dist y (p y) ∧
      dist y (p y) < (5 / 4 : ℝ) * Metric.infDist y K := fun y hy ↦ by
    refine ⟨Metric.infDist_le_dist_of_mem (hp_mem y), ?_⟩
    simp only [p, hy]
    exact Nat.find_spec (hex y hy)
  let U : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n ↦
    {y | y ∉ K ∧ dist y (q n) < (5 / 4 : ℝ) * Metric.infDist y K}
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦
    hK_cpt.isClosed.measurableSet.compl.inter
      (measurableSet_lt (continuous_id.dist continuous_const).measurable
        (measurable_const.mul (Metric.continuous_infDist_pt K).measurable))
  have hp_meas : Measurable p := by
    intro s _
    let A0 : Set (EuclideanSpace ℝ (Fin m)) := if q 0 ∈ s then K else ∅
    let An : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n ↦
      if q n ∈ s then U n \ ⋃ j < n, U j else ∅
    have hpre : p ⁻¹' s = A0 ∪ ⋃ n : ℕ, An n := by
      ext y
      by_cases hy : y ∈ K
      · have hnot : ¬(y ∉ K) := not_not.mpr hy
        have hp0 : p y = q 0 := by simp only [p, hnot, ↓reduceDIte]
        have hnotU : ∀ n, y ∉ An n := fun n hyn ↦ by
          dsimp only [An] at hyn
          split_ifs at hyn with hqn
          · exact hyn.1.1 hy
          · exact hyn
        simp only [Set.mem_preimage, hp0, Set.mem_union, Set.mem_iUnion, hnotU, exists_false,
          or_false, A0]
        split_ifs with hq0 <;> simp [hy, hq0]
      · set n₀ : ℕ := Nat.find (hex y hy)
        have hpn : p y = q n₀ := by simp only [p, hy]; rfl
        have hnotA0 : y ∉ A0 := by
          dsimp only [A0]; split_ifs <;> simp [hy]
        have hmem_n₀ : y ∈ U n₀ \ ⋃ j < n₀, U j := by
          refine ⟨⟨hy, Nat.find_spec (hex y hy)⟩, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro j hj hUj
          exact Nat.find_min (hex y hy) hj hUj.2
        have huniq : ∀ n, y ∈ U n \ ⋃ j < n, U j → n = n₀ := fun n hn ↦ by
          have hle : n₀ ≤ n := Nat.find_min' (hex y hy) hn.1.2
          by_contra hne
          have hlt : n₀ < n := lt_of_le_of_ne hle (Ne.symm hne)
          exact hn.2 (Set.mem_iUnion₂.mpr ⟨n₀, hlt, hmem_n₀.1⟩)
        simp only [Set.mem_preimage, hpn, Set.mem_union, hnotA0, false_or, Set.mem_iUnion]
        constructor
        · intro hq
          refine ⟨n₀, ?_⟩
          simp only [An, hq, ↓reduceIte]; exact hmem_n₀
        · rintro ⟨n, hn⟩
          dsimp only [An] at hn
          split_ifs at hn with hqn
          · rw [← huniq n hn]; exact hqn
          · exact False.elim hn
    rw [hpre]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun n ↦ ?_)
    · dsimp only [A0]; split_ifs
      · exact hK_cpt.isClosed.measurableSet
      · exact MeasurableSet.empty
    · dsimp only [An]; split_ifs
      · exact (hU_meas n).diff
          (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hU_meas j)
      · exact MeasurableSet.empty
  exact ⟨p, hp_meas, hp_mem, hp_prop⟩

/-- Geometric sum bound for `∑ k ∈ S, (2 : ℝ) ^ (-k)` whenever every `k ∈ S` satisfies
`A ≤ (2 : ℝ) ^ k` for some `A > 0`. -/
theorem sum_zpow_neg_le_of_lower_bound (S : Finset ℤ) {A : ℝ} (hA : 0 < A)
    (hS : ∀ k ∈ S, A ≤ (2 : ℝ) ^ k) :
    ∑ k ∈ S, (2 : ℝ) ^ (-k) ≤ 4 / A := by
  set k₁ : ℤ := ⌊Real.logb 2 A⌋
  have hk₁_le : ∀ k ∈ S, k₁ ≤ k := fun k hk ↦ by
    have hlog : Real.logb 2 A ≤ (k : ℝ) := by
      have h1 := hS k hk
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hA h1
      have h3 : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
        rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    exact Int.floor_le_iff.mpr (by linarith)
  have hk₁_inv : (2 : ℝ) ^ (-k₁) ≤ 2 / A := by
    have hlog : Real.logb 2 A - 1 < (k₁ : ℝ) := by
      have := Int.lt_floor_add_one (Real.logb 2 A)
      linarith
    have hpow : A / 2 < (2 : ℝ) ^ k₁ := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 A - 1) < (2 : ℝ) ^ (k₁ : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) hA, Real.rpow_intCast] at h1
      exact h1
    rw [zpow_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) hA]
    have h1 : A / 2 * 2 < (2 : ℝ) ^ k₁ * 2 := mul_lt_mul_of_pos_right hpow zero_lt_two
    linarith
  let T : Finset ℕ := S.image (fun k ↦ (k - k₁).toNat)
  have hsum_eq : ∑ k ∈ S, (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-k₁) * ∑ n ∈ T, (1 / 2 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    symm
    refine (Finset.sum_image (f := fun n : ℕ ↦ (2 : ℝ) ^ (-k₁) * (1 / 2 : ℝ) ^ n) ?_).trans ?_
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := hk₁_le a ha
      have hb' := hk₁_le b hb
      omega
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := hk₁_le k hk
      have hsplit : (-k : ℤ) = -k₁ + -((k - k₁).toNat : ℤ) := by omega
      rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_neg (2 : ℝ) ((k - k₁).toNat : ℤ), zpow_natCast, one_div, inv_pow]
  have hgeom : ∑ n ∈ T, (1 / 2 : ℝ) ^ n ≤ 2 := by
    let M : ℕ := T.sup id + 1
    have hsub : T ⊆ Finset.range M := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    calc ∑ n ∈ T, (1 / 2 : ℝ) ^ n
        ≤ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 2 - 2 * (1 / 2 : ℝ) ^ M := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
  rw [hsum_eq]
  calc (2 : ℝ) ^ (-k₁) * ∑ n ∈ T, (1 / 2 : ℝ) ^ n
      ≤ (2 : ℝ) ^ (-k₁) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (2 / A) * 2 := mul_le_mul_of_nonneg_right hk₁_inv zero_le_two
    _ = 4 / A := by ring

/-- Pushforward of restricted $d$-Hausdorff measure under the isometric embedding
`euclidEmbedLeft`. -/
theorem map_euclidEmbedLeft_hausdorff {m d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} :
    Measure.map (euclidEmbedLeft (m := m) (d := d)) (μH[d].restrict K) =
      μH[d].restrict (euclidEmbedLeft (d := d) '' K) := by
  have hemb : MeasurableEmbedding (euclidEmbedLeft (m := m) (d := d)) :=
    isometry_euclidEmbedLeft.isClosedEmbedding.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs,
    ← isometry_euclidEmbedLeft.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d)),
    Set.image_inter isometry_euclidEmbedLeft.injective,
    Set.image_preimage_eq_inter_range, Set.inter_assoc,
    Set.inter_eq_right.mpr (Set.image_subset_range _ _)]

/-- Finite Cauchy–Schwarz inequality for real sums indexed by a `Finset ℤ`. -/
theorem finset_sum_mul_le_sqrt_mul_sqrt (S : Finset ℤ) (a b : ℤ → ℝ) :
    ∑ k ∈ S, a k * b k ≤ Real.sqrt (∑ k ∈ S, a k ^ 2) * Real.sqrt (∑ k ∈ S, b k ^ 2) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have ha : 0 ≤ ∑ k ∈ S, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ k ∈ S, b k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le hsq

/-- Finite Minkowski triangle inequality in `ℓ²(S)`. -/
theorem sqrt_sum_sq_add_le (S : Finset ℤ) (a b : ℤ → ℝ) :
    Real.sqrt (∑ k ∈ S, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ S, a k ^ 2) + Real.sqrt (∑ k ∈ S, b k ^ 2) := by
  have ha : 0 ≤ ∑ k ∈ S, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ k ∈ S, b k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := finset_sum_mul_le_sqrt_mul_sqrt S a b
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ k ∈ S, (a k + b k) ^ 2 =
      ∑ k ∈ S, a k ^ 2 + 2 * ∑ k ∈ S, a k * b k + ∑ k ∈ S, b k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Finite `ℓ² ≤ ℓ¹` inequality on a `Finset ℤ`. -/
theorem sqrt_sum_sq_le_sum_abs (S : Finset ℤ) (a : ℤ → ℝ) :
    Real.sqrt (∑ k ∈ S, a k ^ 2) ≤ ∑ k ∈ S, |a k| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have h1 : ∀ k ∈ S, a k ^ 2 ≤ |a k| * ∑ j ∈ S, |a j| := fun k hk ↦ by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ |a j|) (fun _ _ ↦ abs_nonneg _) hk) (abs_nonneg _)
  calc ∑ k ∈ S, a k ^ 2
      ≤ ∑ k ∈ S, |a k| * ∑ j ∈ S, |a j| := Finset.sum_le_sum h1
    _ = (∑ k ∈ S, |a k|) ^ 2 := by rw [← Finset.sum_mul, sq]

end SmearingHelpers

end MeasureTheory
