module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelSlobodeckij
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Weighted-Gradient Embedding into $H^{1/2}(\Omega)$ on Bounded Lipschitz Domains

This module establishes the global weighted-gradient embedding
`MeasureTheory.exists_gagliardoSeminorm_half_two_le_weightedGrad`: on any bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$, there exists a geometric constant $C_\Omega \ge 0$ such that every
function $h \in C^1(\Omega; \mathbb{R})$ satisfies
$$[h]_{H^{1/2}(\Omega)}^2 \le C_\Omega \left( \int_\Omega h(x)^2\,dx +
  \int_\Omega \mathrm{dist}(x, \Omega^c)\,\|Dh(x)\|^2\,dx \right).$$

Inside each local Lipschitz boundary graph cylinder, pairs of nearby points $x, y$ are joined by a
three-segment polygonal path $x \to x + a e_3 \to y + a e_3 \to y$ with
$a = (M + 2)\|x - y\|$. The two vertical segments are controlled via `vertical_diff_sq_le_lintegral`
and the dyadic shell integral `lintegral_rpow_neg_seven_halves_ge_le`, while the horizontal middle
segment is controlled via `line_diff_sq_le_lintegral` and `lintegral_inv_norm_sq_ball_le`.

## Main declarations

* `MeasureTheory.exists_gagliardoSeminorm_half_two_le_weightedGrad`: weighted-gradient embedding
  into $H^{1/2}(\Omega)$ on bounded Lipschitz domains in $\mathbb{R}^3$.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section EpigraphHelpers

private lemma sq_add_add_le_three_mul (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma continuous_tangentialCoord3 : Continuous (@tangentialCoord 3) := by
  have hdef : (@tangentialCoord 3) =
      fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :=
    funext tangentialCoord_def
  rw [hdef]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :
      Euclid3 →L[ℝ] ℝ).continuous)

private lemma chart_fromCoord_measurePreserving (C : BoundaryGraphChart 3) :
    MeasurePreserving C.fromCoord volume volume := by
  have h1 : MeasurePreserving (fun y : Euclid3 ↦ C.rotation.symm y) volume volume :=
    LinearIsometryEquiv.measurePreserving C.rotation.symm
  have h2 : MeasurePreserving (fun y : Euclid3 ↦ C.center + y) volume volume :=
    measurePreserving_add_left volume C.center
  have hdef : C.fromCoord =
      (fun y : Euclid3 ↦ C.center + y) ∘ (fun y : Euclid3 ↦ C.rotation.symm y) := C.fromCoord_def
  rw [hdef]
  exact h2.comp h1

private lemma epigraph_mid_bound {U W : Set Euclid3} {prof : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M δ : ℝ} (hM : 0 < M) (hU_open : IsOpen U) (hW_open : IsOpen W)
    (hprof_cont : Continuous prof)
    (hW_above : ∀ z ∈ W, prof (tangentialCoord z) < verticalCoord z)
    (hshift_W : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) ((M + 2) * δ), x + s • unitVert3 ∈ W)
    (hmid_W : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (x + ((M + 2) * ‖x - y‖) • unitVert3) + t • (y - x)
      z ∈ W ∧ 2 * ‖x - y‖ < verticalCoord z - prof (tangentialCoord z))
    {htilde : Euclid3 → ℝ} (hhtilde_cd : ContDiffOn ℝ 1 htilde W) :
    let hW : Euclid3 → ℝ := W.indicator htilde
    ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
        ENNReal.ofReal ((hW (x + ((M + 2) * ‖x - y‖) • unitVert3) -
          hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
        ∫⁻ z in W, ENNReal.ofReal
          ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
  intro hW
  let G : Euclid3 → ℝ≥0∞ := W.indicator (fun z ↦ ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2))
  have hG_meas : Measurable G :=
    measurable_indicator_of_continuousOn_borel hW_open.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hhtilde_cd.continuousOn_fderiv_of_isOpen hW_open le_rfl).norm.pow 2))
  let pMid : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((hW (x + ((M + 2) * ‖x - y‖) • unitVert3) -
      hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4)
  let H : Euclid3 → Euclid3 → ℝ≥0∞ := fun z v ↦
    W.indicator (fun w ↦
      {v : Euclid3 | 2 * ‖v‖ < verticalCoord w - prof (tangentialCoord w)}.indicator
        (fun _ ↦ ENNReal.ofReal (‖fderiv ℝ htilde w‖ ^ 2)) v) z
  have hH_meas : Measurable (fun p : Euclid3 × Euclid3 ↦ H p.1 p.2) := by
    let P : Set (Euclid3 × Euclid3) :=
      {p | p.1 ∈ W ∧ 2 * ‖p.2‖ < verticalCoord p.1 - prof (tangentialCoord p.1)}
    have hset : MeasurableSet P :=
      (hW_open.measurableSet.preimage measurable_fst).inter
        (measurableSet_lt (measurable_const.mul measurable_snd.norm)
          (((continuous_verticalCoord 3).measurable.comp measurable_fst).sub
            ((hprof_cont.comp continuous_tangentialCoord3).measurable.comp measurable_fst)))
    have heq : (fun p : Euclid3 × Euclid3 ↦ H p.1 p.2) = P.indicator (fun p ↦ G p.1) := by
      ext ⟨z, v⟩
      by_cases hz : z ∈ W
      · by_cases hv : 2 * ‖v‖ < verticalCoord z - prof (tangentialCoord z)
        · have hv' : v ∈ {v : Euclid3 | 2 * ‖v‖ < verticalCoord z - prof (tangentialCoord z)} := hv
          have hp' : (z, v) ∈ P := ⟨hz, hv⟩
          dsimp only [H, G]
          rw [indicator_of_mem hz, indicator_of_mem hv', indicator_of_mem hp', indicator_of_mem hz]
        · have hv' : v ∉ {v : Euclid3 | 2 * ‖v‖ < verticalCoord z - prof (tangentialCoord z)} := hv
          have hp' : (z, v) ∉ P := fun h ↦ hv h.2
          dsimp only [H, G]
          rw [indicator_of_mem hz, indicator_of_notMem hv', indicator_of_notMem hp']
      · have hp' : (z, v) ∉ P := fun h ↦ hz h.1
        dsimp only [H, G]
        rw [indicator_of_notMem hz, indicator_of_notMem hp']
    rw [heq]
    exact (hG_meas.comp measurable_fst).indicator hset
  have hinner : ∀ x ∈ U,
      ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y ≤
        ∫⁻ v in ball (0 : Euclid3) δ, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ∫⁻ t in Ioo (0 : ℝ) 1, H (x + t • v + ((M + 2) * ‖v‖) • unitVert3) v := by
    intro x hx
    have hsub_y : U ∩ {y | ‖x - y‖ < δ} ⊆ ball x δ := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hy.2
    have hpt : ∀ y ∈ U ∩ {y | ‖x - y‖ < δ},
        pMid x y ≤ ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
          ∫⁻ t in Ioo (0 : ℝ) 1,
            H (x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3) (y - x) := by
      intro y hy
      by_cases hxy : y = x
      · subst hxy; simp [pMid]
      · have hnr : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
        have hseg := hmid_W x hx y hy.1 hy.2
        have hline := line_diff_sq_le_lintegral hW_open hhtilde_cd
          (x := x + ((M + 2) * ‖x - y‖) • unitVert3) (v := y - x)
          (fun t ht ↦ (hseg t ht).1)
        have hadd_eq : x + ((M + 2) * ‖x - y‖) • unitVert3 + (y - x) =
            y + ((M + 2) * ‖x - y‖) • unitVert3 := by abel
        rw [hadd_eq] at hline
        have hxsW : x + ((M + 2) * ‖x - y‖) • unitVert3 ∈ W :=
          hshift_W x hx _ ⟨by positivity, by nlinarith [show ‖x - y‖ < δ from hy.2]⟩
        have hysW : y + ((M + 2) * ‖x - y‖) • unitVert3 ∈ W :=
          hshift_W y hy.1 _ ⟨by positivity, by nlinarith [show ‖x - y‖ < δ from hy.2]⟩
        simp only [pMid, hW, indicator_of_mem hxsW, indicator_of_mem hysW]
        rw [show htilde (x + ((M + 2) * ‖x - y‖) • unitVert3) -
            htilde (y + ((M + 2) * ‖x - y‖) • unitVert3) =
          -(htilde (y + ((M + 2) * ‖x - y‖) • unitVert3) -
            htilde (x + ((M + 2) * ‖x - y‖) • unitVert3)) by ring, neg_sq,
          div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((‖x - y‖ ^ 4)⁻¹) *
              ENNReal.ofReal ((htilde (y + ((M + 2) * ‖x - y‖) • unitVert3) -
                htilde (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2)
            ≤ ENNReal.ofReal ((‖x - y‖ ^ 4)⁻¹) *
                (ENNReal.ofReal (‖y - x‖ ^ 2) *
                  ∫⁻ t in Ioo (0 : ℝ) 1,
                    ENNReal.ofReal (‖fderiv ℝ htilde
                      (x + ((M + 2) * ‖x - y‖) • unitVert3 + t • (y - x))‖ ^ 2)) :=
              mul_le_mul' le_rfl hline
          _ = ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
                ∫⁻ t in Ioo (0 : ℝ) 1,
                  H (x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3) (y - x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              · congr 1
                rw [hnr]
                have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
                field_simp
              · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
                obtain ⟨hzW, hzgap⟩ := hseg t (Ioo_subset_Icc_self ht)
                have heq_pt : x + ((M + 2) * ‖x - y‖) • unitVert3 + t • (y - x) =
                    x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3 := by
                  rw [hnr]; abel
                rw [← heq_pt]
                have hzgap' : y - x ∈ {v : Euclid3 |
                    2 * ‖v‖ <
                      verticalCoord (x + ((M + 2) * ‖x - y‖) • unitVert3 + t • (y - x)) -
                        prof (tangentialCoord
                          (x + ((M + 2) * ‖x - y‖) • unitVert3 + t • (y - x)))} := by
                  rw [mem_ofPred_eq, ← hnr]; exact hzgap
                simp only [H, indicator_of_mem hzW, indicator_of_mem hzgap']
    have himg : (fun v : Euclid3 ↦ x + v) '' ball (0 : Euclid3) δ = ball x δ := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa [mem_ball, dist_eq_norm] using hv
      · intro hy; refine ⟨y - x, ?_, add_sub_cancel x y⟩; simpa [mem_ball, dist_eq_norm] using hy
    calc ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y
        ≤ ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
              ∫⁻ t in Ioo (0 : ℝ) 1,
                H (x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3) (y - x) :=
          setLIntegral_mono'
            (hU_open.measurableSet.inter
              (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)) hpt
      _ ≤ ∫⁻ y in ball x δ,
            ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
              ∫⁻ t in Ioo (0 : ℝ) 1,
                H (x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3) (y - x) :=
          lintegral_mono_set hsub_y
      _ = ∫⁻ v in ball (0 : Euclid3) δ, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
            ∫⁻ t in Ioo (0 : ℝ) 1, H (x + t • v + ((M + 2) * ‖v‖) • unitVert3) v := by
          rw [← himg]
          simpa [add_sub_cancel_left] using
            ((measurePreserving_add_left (volume : Measure Euclid3) x).setLIntegral_comp_emb
              (measurableEmbedding_addLeft x)
              (fun y ↦ ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
                ∫⁻ t in Ioo (0 : ℝ) 1,
                  H (x + t • (y - x) + ((M + 2) * ‖y - x‖) • unitVert3) (y - x))
              (ball (0 : Euclid3) δ)).symm
  have hmeas_xvt : Measurable (fun p : (Euclid3 × Euclid3) × ℝ ↦
      H (p.1.1 + p.2 • p.1.2 + ((M + 2) * ‖p.1.2‖) • unitVert3) p.1.2) :=
    hH_meas.comp (((measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd)).add
      ((measurable_const.mul measurable_fst.snd.norm).smul measurable_const)).prodMk
        measurable_fst.snd)
  have hmeas_xv : Measurable (fun p : Euclid3 × Euclid3 ↦
      ENNReal.ofReal ((‖p.2‖ ^ 2)⁻¹) *
        ∫⁻ t in Ioo (0 : ℝ) 1, H (p.1 + t • p.2 + ((M + 2) * ‖p.2‖) • unitVert3) p.2) :=
    ((measurable_snd.norm.pow_const 2).inv.ennreal_ofReal).mul
      (Measurable.lintegral_prod_right' hmeas_xvt)
  have hmeas_zv : Measurable (fun p : Euclid3 × Euclid3 ↦
      ENNReal.ofReal ((‖p.1‖ ^ 2)⁻¹) * H p.2 p.1) :=
    ((measurable_fst.norm.pow_const 2).inv.ennreal_ofReal).mul
      (hH_meas.comp (measurable_snd.prodMk measurable_fst))
  calc ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y
      ≤ ∫⁻ x in U, ∫⁻ v in ball (0 : Euclid3) δ, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ∫⁻ t in Ioo (0 : ℝ) 1, H (x + t • v + ((M + 2) * ‖v‖) • unitVert3) v :=
        setLIntegral_mono' hU_open.measurableSet hinner
    _ = ∫⁻ v in ball (0 : Euclid3) δ, ∫⁻ x in U, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ∫⁻ t in Ioo (0 : ℝ) 1, H (x + t • v + ((M + 2) * ‖v‖) • unitVert3) v :=
        lintegral_lintegral_swap hmeas_xv.aemeasurable
    _ ≤ ∫⁻ v in ball (0 : Euclid3) δ, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * ∫⁻ z : Euclid3, H z v := by
        refine setLIntegral_mono' measurableSet_ball fun v _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        have hmeas_xt : Measurable (fun p : Euclid3 × ℝ ↦
            H (p.1 + p.2 • v + ((M + 2) * ‖v‖) • unitVert3) v) :=
          hH_meas.comp ((((measurable_fst.add (measurable_snd.smul measurable_const)).add
            measurable_const).prodMk measurable_const))
        rw [lintegral_lintegral_swap hmeas_xt.aemeasurable]
        calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x in U,
                H (x + t • v + ((M + 2) * ‖v‖) • unitVert3) v
            ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : Euclid3,
                H (x + (t • v + ((M + 2) * ‖v‖) • unitVert3)) v :=
              setLIntegral_mono' measurableSet_Ioo fun t _ ↦ by
                simp_rw [add_assoc]; exact setLIntegral_le_lintegral _ _
          _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ z : Euclid3, H z v := by
              congr 1; ext t
              exact (measurePreserving_add_right (volume : Measure Euclid3)
                (t • v + ((M + 2) * ‖v‖) • unitVert3)).lintegral_comp_emb
                (measurableEmbedding_addRight _) (fun z ↦ H z v)
          _ = ∫⁻ z : Euclid3, H z v := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ v in ball (0 : Euclid3) δ, ∫⁻ z : Euclid3,
          ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * H z v := by
        congr 1; ext v; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ z : Euclid3, ∫⁻ v in ball (0 : Euclid3) δ,
          ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * H z v :=
        lintegral_lintegral_swap hmeas_zv.aemeasurable
    _ ≤ ∫⁻ z : Euclid3, W.indicator (fun z ↦ ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
          ENNReal.ofReal ((verticalCoord z - prof (tangentialCoord z)) *
            ‖fderiv ℝ htilde z‖ ^ 2)) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ W
        · simp only [indicator_of_mem hz, H]
          let gap : ℝ := verticalCoord z - prof (tangentialCoord z)
          have hgap_pos : 0 < gap := sub_pos.mpr (hW_above z hz)
          have hsub_v :
              ∫⁻ v in ball (0 : Euclid3) δ,
                ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
                  {v : Euclid3 | 2 * ‖v‖ < gap}.indicator
                    (fun _ ↦ ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2)) v ≤
              (∫⁻ v in ball (0 : Euclid3) (gap / 2),
                ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)) * ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2) := by
            rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
            refine lintegral_mono fun v ↦ ?_
            by_cases hvb : v ∈ ball (0 : Euclid3) δ
            · by_cases hlt : 2 * ‖v‖ < gap
              · have hvball : v ∈ ball (0 : Euclid3) (gap / 2) := by
                  rw [mem_ball_zero_iff]; linarith
                have hlt' : v ∈ {v : Euclid3 | 2 * ‖v‖ < gap} := hlt
                simp only [indicator_of_mem hvb, indicator_of_mem hlt', indicator_of_mem hvball,
                  le_rfl]
              · have hlt' : v ∉ {v : Euclid3 | 2 * ‖v‖ < gap} := hlt
                simp only [indicator_of_mem hvb, indicator_of_notMem hlt', mul_zero, zero_le]
            · simp only [indicator_of_notMem hvb, zero_le]
          calc ∫⁻ v in ball (0 : Euclid3) δ,
                  ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
                    {v : Euclid3 | 2 * ‖v‖ < gap}.indicator
                      (fun _ ↦ ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2)) v
              ≤ (∫⁻ v in ball (0 : Euclid3) (gap / 2),
                  ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)) * ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2) :=
                hsub_v
            _ ≤ (ENNReal.ofReal (8 * (gap / 2)) *
                  volume (ball (0 : Euclid3) 1)) * ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2) :=
                mul_le_mul' (lintegral_inv_norm_sq_ball_le (by positivity)) le_rfl
            _ = ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
                  ENNReal.ofReal (gap * ‖fderiv ℝ htilde z‖ ^ 2) := by
                rw [show 8 * (gap / 2) = 4 * gap by ring,
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hgap_pos.le]
                ring
        · simp [indicator_of_notMem hz, H]
    _ = ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
        have hfin : ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
        rw [lintegral_indicator hW_open.measurableSet, lintegral_const_mul' _ _ hfin]

private lemma lintegral_add_add_three {U : Set Euclid3} (hU : MeasurableSet U) {δ : ℝ}
    {f g k : Euclid3 → Euclid3 → ℝ≥0∞}
    (hf : Measurable (fun p : Euclid3 × Euclid3 ↦ f p.1 p.2))
    (hg : Measurable (fun p : Euclid3 × Euclid3 ↦ g p.1 p.2)) :
    ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, (f x y + g x y + k x y) =
      (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, f x y) +
      (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, g x y) +
      (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, k x y) := by
  let S : Set (Euclid3 × Euclid3) := {p | ‖p.1 - p.2‖ < δ}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const
  have hind : ∀ (F : Euclid3 → Euclid3 → ℝ≥0∞) (x : Euclid3),
      ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, F x y =
        ∫⁻ y in U, S.indicator (fun p ↦ F p.1 p.2) (x, y) := fun F x ↦ by
    have hb : MeasurableSet {y : Euclid3 | ‖x - y‖ < δ} :=
      measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const
    rw [← lintegral_indicator (hU.inter hb), ← lintegral_indicator hU]
    congr 1; ext y
    by_cases hy : y ∈ U <;> by_cases hxy : ‖x - y‖ < δ <;> simp [S, hy, hxy]
  have hinner : ∀ x : Euclid3,
      ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, (f x y + g x y + k x y) =
        (∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, f x y) +
        (∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, g x y) +
        (∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, k x y) := fun x ↦ by
    have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
    have hgx : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
    have hfg : Measurable (fun y ↦ f x y + g x y) := hfx.add hgx
    rw [lintegral_add_left hfg, lintegral_add_left hfx]
  have hm1 : Measurable (fun x : Euclid3 ↦ ∫⁻ y in U, S.indicator (fun p ↦ f p.1 p.2) (x, y)) :=
    Measurable.lintegral_prod_right' (hf.indicator hS)
  have hm2 : Measurable (fun x : Euclid3 ↦ ∫⁻ y in U, S.indicator (fun p ↦ g p.1 p.2) (x, y)) :=
    Measurable.lintegral_prod_right' (hg.indicator hS)
  have hm12 : Measurable (fun x : Euclid3 ↦
      (∫⁻ y in U, S.indicator (fun p ↦ f p.1 p.2) (x, y)) +
      (∫⁻ y in U, S.indicator (fun p ↦ g p.1 p.2) (x, y))) := hm1.add hm2
  simp_rw [hinner, hind f, hind g]
  rw [lintegral_add_left hm12, lintegral_add_left hm1]

private lemma epigraph_three_seg_bound {M δ : ℝ} (hM : 0 < M)
    {U W : Set Euclid3} (hU_open : IsOpen U) (hW_open : IsOpen W) (hU_sub_W : U ⊆ W)
    {prof : EuclideanSpace ℝ (Fin 2) → ℝ} (hprof_cont : Continuous prof)
    (hU_above : ∀ x ∈ U, prof (tangentialCoord x) < verticalCoord x)
    (hW_above : ∀ z ∈ W, prof (tangentialCoord z) < verticalCoord z)
    (hshift_W : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) ((M + 2) * δ), x + s • unitVert3 ∈ W)
    (hmid_W : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      let a := (M + 2) * ‖x - y‖
      let z := (x + a • unitVert3) + t • (y - x)
      z ∈ W ∧ 2 * ‖x - y‖ < verticalCoord z - prof (tangentialCoord z))
    {htilde : Euclid3 → ℝ} (hhtilde_cd : ContDiffOn ℝ 1 htilde W) :
    ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
        ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * volume (ball (0 : Euclid3) 1) *
        ∫⁻ z in W, ENNReal.ofReal
          ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
  let hW : Euclid3 → ℝ := W.indicator htilde
  have hhW_meas : Measurable hW :=
    measurable_indicator_of_continuousOn_borel hW_open.measurableSet hhtilde_cd.continuousOn
  let pV1 : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4)
  let pMid : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((hW (x + ((M + 2) * ‖x - y‖) • unitVert3) -
      hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4)
  let pV2 : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((hW (y + ((M + 2) * ‖x - y‖) • unitVert3) - hW y) ^ 2 / ‖x - y‖ ^ 4)
  have hmeas_shift1 : Measurable (fun p : Euclid3 × Euclid3 ↦
      hW (p.1 + ((M + 2) * ‖p.1 - p.2‖) • unitVert3)) :=
    hhW_meas.comp (measurable_fst.add
      ((measurable_const.mul (measurable_fst.sub measurable_snd).norm).smul measurable_const))
  have hmeas_shift2 : Measurable (fun p : Euclid3 × Euclid3 ↦
      hW (p.2 + ((M + 2) * ‖p.1 - p.2‖) • unitVert3)) :=
    hhW_meas.comp (measurable_snd.add
      ((measurable_const.mul (measurable_fst.sub measurable_snd).norm).smul measurable_const))
  have hmeas_den : Measurable (fun p : Euclid3 × Euclid3 ↦ ‖p.1 - p.2‖ ^ 4) :=
    ((measurable_fst.sub measurable_snd).norm).pow_const 4
  have hmeas_pV1 : Measurable (fun p : Euclid3 × Euclid3 ↦ pV1 p.1 p.2) :=
    ((((hhW_meas.comp measurable_fst).sub hmeas_shift1).pow_const 2).div hmeas_den).ennreal_ofReal
  have hmeas_pMid : Measurable (fun p : Euclid3 × Euclid3 ↦ pMid p.1 p.2) :=
    (((hmeas_shift1.sub hmeas_shift2).pow_const 2).div hmeas_den).ennreal_ofReal
  have hmeas_pV2 : Measurable (fun p : Euclid3 × Euclid3 ↦ pV2 p.1 p.2) :=
    (((hmeas_shift2.sub (hhW_meas.comp measurable_snd)).pow_const 2).div hmeas_den).ennreal_ofReal
  let S : Set (Euclid3 × Euclid3) := {p | ‖p.1 - p.2‖ < δ}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const
  have hind : ∀ (f : Euclid3 → Euclid3 → ℝ≥0∞) (x : Euclid3),
      ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, f x y =
        ∫⁻ y in U, S.indicator (fun p ↦ f p.1 p.2) (x, y) := fun f x ↦ by
    have hball_m : MeasurableSet {y : Euclid3 | ‖x - y‖ < δ} :=
      measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const
    rw [← lintegral_indicator (hU_open.measurableSet.inter hball_m),
      ← lintegral_indicator hU_open.measurableSet]
    congr 1; ext y
    by_cases hy : y ∈ U <;> by_cases hxy : ‖x - y‖ < δ <;> simp [S, hy, hxy]
  have h3seg : ∀ x ∈ U, ∀ y ∈ U ∩ {y | ‖x - y‖ < δ},
      ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ENNReal.ofReal 3 * (pV1 x y + pMid x y + pV2 x y) := by
    intro x hx y hy
    have hxW : x ∈ W := hU_sub_W hx
    have hyW : y ∈ W := hU_sub_W hy.1
    simp only [pV1, pMid, pV2]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxy_eq : htilde x - htilde y = hW x - hW y := by
      simp [hW, indicator_of_mem hxW, indicator_of_mem hyW]
    rw [hxy_eq]
    have hsplit : hW x - hW y =
        (hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) +
        (hW (x + ((M + 2) * ‖x - y‖) • unitVert3) - hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) +
        (hW (y + ((M + 2) * ‖x - y‖) • unitVert3) - hW y) := by ring
    rw [hsplit]
    have htri := sq_add_add_le_three_mul
      (hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3))
      (hW (x + ((M + 2) * ‖x - y‖) • unitVert3) - hW (y + ((M + 2) * ‖x - y‖) • unitVert3))
      (hW (y + ((M + 2) * ‖x - y‖) • unitVert3) - hW y)
    have hdiv := div_le_div_of_nonneg_right htri (by positivity : (0 : ℝ) ≤ ‖x - y‖ ^ 4)
    linarith [show (3 * ((hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 +
        (hW (x + ((M + 2) * ‖x - y‖) • unitVert3) - hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 +
        (hW (y + ((M + 2) * ‖x - y‖) • unitVert3) - hW y) ^ 2)) / ‖x - y‖ ^ 4 =
      3 * ((hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4 +
        (hW (x + ((M + 2) * ‖x - y‖) • unitVert3) - hW (y + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 /
          ‖x - y‖ ^ 4 +
        (hW (y + ((M + 2) * ‖x - y‖) • unitVert3) - hW y) ^ 2 / ‖x - y‖ ^ 4) by ring]
  have hV1_bound :
      ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y ≤
        ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) :=
    epigraph_vert_bound hM hU_open hW_open hU_sub_W hU_above hW_above hshift_W hhtilde_cd
  have hV2_bound :
      ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV2 x y ≤
        ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
    have hsym_eq :
        ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV2 x y =
          ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y := by
      simp_rw [hind pV1, hind pV2]
      have hswap_meas : AEMeasurable
          (Function.uncurry fun x y : Euclid3 ↦ S.indicator (fun p ↦ pV2 p.1 p.2) (x, y))
          ((volume.restrict U).prod (volume.restrict U)) :=
        (hmeas_pV2.indicator hS_meas).aemeasurable
      rw [lintegral_lintegral_swap hswap_meas]
      congr 1; ext y; congr 1; ext x
      by_cases hxy : ‖x - y‖ < δ
      · have hyx : ‖y - x‖ < δ := by rwa [norm_sub_rev]
        simp only [S, indicator_of_mem (show (x, y) ∈ S from hxy),
          indicator_of_mem (show (y, x) ∈ S from hyx), pV1, pV2]
        rw [norm_sub_rev x y, show hW (y + ((M + 2) * ‖y - x‖) • unitVert3) - hW y =
          -(hW y - hW (y + ((M + 2) * ‖y - x‖) • unitVert3)) by ring, neg_sq]
      · have hyx : ¬ ‖y - x‖ < δ := by rwa [norm_sub_rev]
        simp [S, indicator_of_notMem (show (x, y) ∉ S from hxy),
          indicator_of_notMem (show (y, x) ∉ S from hyx)]
    rw [hsym_eq]
    exact hV1_bound
  have hMid_bound :
      ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y ≤
        ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) :=
    epigraph_mid_bound hM hU_open hW_open hprof_cont hW_above hshift_W hmid_W hhtilde_cd
  have hpt_add :
      ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ENNReal.ofReal 3 *
          ((∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y) +
           (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y) +
           (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV2 x y)) := by
    calc ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal 3 * (pV1 x y + pMid x y + pV2 x y) := by
          refine setLIntegral_mono' hU_open.measurableSet fun x hx ↦ ?_
          have hmx : MeasurableSet (U ∩ {y : Euclid3 | ‖x - y‖ < δ}) :=
            hU_open.measurableSet.inter
              (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
          exact setLIntegral_mono' hmx (h3seg x hx)
      _ = ENNReal.ofReal 3 *
            ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, (pV1 x y + pMid x y + pV2 x y) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal 3 *
            ((∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y) +
             (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y) +
             (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV2 x y)) := by
          rw [lintegral_add_add_three hU_open.measurableSet hmeas_pV1 hmeas_pMid]
  calc ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ENNReal.ofReal 3 *
          ((∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y) +
           (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pMid x y) +
           (∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV2 x y)) := hpt_add
    _ ≤ ENNReal.ofReal 3 *
          ((ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
              ∫⁻ z in W, ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2)) +
           (ENNReal.ofReal 4 * volume (ball (0 : Euclid3) 1) *
              ∫⁻ z in W, ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2)) +
           (ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
              ∫⁻ z in W, ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) *
                  ‖fderiv ℝ htilde z‖ ^ 2))) :=
        mul_le_mul' le_rfl (add_le_add (add_le_add hV1_bound hMid_bound) hV2_bound)
    _ = ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
        rw [← add_mul, ← add_mul, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 3; ring

private lemma epigraph_chart_lintegral_le {Ω : Set Euclid3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {h : Euclid3 → ℝ} (hh : ContDiffOn ℝ 1 h Ω) :
    let δ := r₀ / (8 * (M + 2))
    let U_dom := Ω ∩ ball C.center (r₀ / 4)
    ∫⁻ x in U_dom, ∫⁻ y in U_dom ∩ {y | ‖x - y‖ < δ},
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2)) * volume (ball (0 : Euclid3) 1) *
        ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) := by
  intro δ U_dom
  have hδ : 0 < δ := by positivity
  have hmatch1 : C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M =
      {y | y ∈ boundaryCylinder 3 r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
    (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
  let U : Set Euclid3 :=
    {y | y ∈ boundaryCylinder 3 (r₀ / 4) M ∧ C.profile (tangentialCoord y) < verticalCoord y}
  let W : Set Euclid3 :=
    {y | y ∈ boundaryCylinder 3 (r₀ / 2) M ∧ C.profile (tangentialCoord y) < verticalCoord y}
  have hprof_cont : Continuous C.profile :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M, hM.le⟩) fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip a b).continuous
  have hcyl_open : ∀ r : ℝ, IsOpen (boundaryCylinder 3 r M) := fun r ↦ by
    rw [boundaryCylinder_def]
    exact (isOpen_lt continuous_tangentialCoord3.norm continuous_const).inter
      (isOpen_lt (continuous_verticalCoord 3).abs continuous_const)
  have hU_open : IsOpen U :=
    (hcyl_open (r₀ / 4)).inter
      (isOpen_lt (hprof_cont.comp continuous_tangentialCoord3) (continuous_verticalCoord 3))
  have hW_open : IsOpen W :=
    (hcyl_open (r₀ / 2)).inter
      (isOpen_lt (hprof_cont.comp continuous_tangentialCoord3) (continuous_verticalCoord 3))
  have hU_sub_W : U ⊆ W := fun z hz ↦ by
    have hc := mem_boundaryCylinder.mp hz.1
    exact ⟨mem_boundaryCylinder.mpr ⟨by linarith [hc.1], by nlinarith [hc.2]⟩, hz.2⟩
  have hW_cyl : W ⊆ boundaryCylinder 3 r₀ M := fun z hz ↦ by
    have hc := mem_boundaryCylinder.mp hz.1
    exact mem_boundaryCylinder.mpr ⟨by linarith [hc.1], by nlinarith [hc.2]⟩
  have hW_sub_Ω : C.fromCoord '' W ⊆ Ω := by
    rintro w ⟨z, hz, rfl⟩
    have hm : z ∈ {y | y ∈ boundaryCylinder 3 r₀ M ∧
        C.profile (tangentialCoord y) < verticalCoord y} := ⟨hW_cyl hz, hz.2⟩
    rw [← hmatch1, mem_inter_iff, C.mem_image_toCoord] at hm
    exact hm.1
  have hU_dom_sub : U_dom ⊆ C.fromCoord '' U := by
    intro x ⟨hxΩ, hxB⟩
    refine ⟨C.toCoord x, ⟨?_, ?_⟩, C.fromCoord_toCoord x⟩
    · exact C.toCoord_mem_boundaryCylinder_of_mem_ball (by positivity) hM.le hxB
    · have hcyl : C.toCoord x ∈ boundaryCylinder 3 r₀ M :=
        C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le
          (ball_subset_ball (by linarith) hxB)
      have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M :=
        ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
      rw [hmatch1] at hm
      exact hm.2
  have hcompl_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall 0
    refine ⟨(max R 0 + 1) • EuclideanSpace.single 0 (1 : ℝ), fun hm ↦ ?_⟩
    have hb := hR hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one] at hb
    linarith [le_max_left R 0]
  have hheight_le_infDist : ∀ z ∈ W,
      verticalCoord z - C.profile (tangentialCoord z) ≤
        (3 * M + 2) * Metric.infDist (C.fromCoord z) Ωᶜ := by
    intro z hz
    have hzc := mem_boundaryCylinder.mp hz.1
    have hprof_z : |C.profile (tangentialCoord z)| ≤ M * (r₀ / 2) := by
      have h1 : |C.profile (tangentialCoord z)| ≤ M * ‖tangentialCoord z‖ := by
        simpa [h0] using hlip (tangentialCoord z) 0
      exact h1.trans (mul_le_mul_of_nonneg_left hzc.1.le hM.le)
    have hgap_le : verticalCoord z - C.profile (tangentialCoord z) ≤ (3 * M + 2) * (r₀ / 2) := by
      have hv_le : verticalCoord z ≤ (2 * M + 2) * (r₀ / 2) := (le_abs_self _).trans hzc.2.le
      have hp_ge : -(M * (r₀ / 2)) ≤ C.profile (tangentialCoord z) := neg_le_of_abs_le hprof_z
      nlinarith
    have hrad_le_half : (verticalCoord z - C.profile (tangentialCoord z)) / (3 * M + 2) ≤ r₀ / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hball_sub : ball (C.fromCoord z)
        ((verticalCoord z - C.profile (tangentialCoord z)) / (3 * M + 2)) ⊆ Ω := by
      intro w hw
      let y := C.toCoord w
      have hyz : ‖y - z‖ < (verticalCoord z - C.profile (tangentialCoord z)) / (3 * M + 2) := by
        rw [mem_ball, dist_eq_norm] at hw
        have heq : y - z = C.rotation (w - C.fromCoord z) := by
          calc y - z
              = C.rotation (w - C.center) - C.rotation (C.rotation.symm z) := by
                simp [y, BoundaryGraphChart.toCoord_apply]
            _ = C.rotation (w - (C.center + C.rotation.symm z)) := by
                rw [← map_sub]; congr 1; abel
            _ = C.rotation (w - C.fromCoord z) := by
                rw [BoundaryGraphChart.fromCoord_apply]
        rw [heq, C.rotation.norm_map]; exact hw
      have hy_cyl : y ∈ boundaryCylinder 3 r₀ M := by
        rw [mem_boundaryCylinder]
        have ht_le : ‖tangentialCoord y‖ ≤ ‖tangentialCoord z‖ + ‖y - z‖ := by
          calc ‖tangentialCoord y‖
              = ‖tangentialCoord z + tangentialCoord (y - z)‖ := by
                congr 1; ext i; simp
            _ ≤ ‖tangentialCoord z‖ + ‖tangentialCoord (y - z)‖ := norm_add_le _ _
            _ ≤ ‖tangentialCoord z‖ + ‖y - z‖ := by gcongr; exact norm_tangentialCoord_le _
        have hv_le : |verticalCoord y| ≤ |verticalCoord z| + ‖y - z‖ := by
          have hv1 : |verticalCoord (y - z)| ≤ ‖y - z‖ := by
            simpa using PiLp.norm_apply_le (y - z) (2 : Fin 3)
          have hveq : verticalCoord y = verticalCoord z + verticalCoord (y - z) := by
            simp
          rw [hveq]
          exact (abs_add_le _ _).trans (by gcongr)
        exact ⟨by linarith [hzc.1], by nlinarith [hzc.2]⟩
      have hy_above : C.profile (tangentialCoord y) < verticalCoord y := by
        have hdiff_p : |C.profile (tangentialCoord y) - C.profile (tangentialCoord z)| ≤
            M * ‖y - z‖ := by
          have h1 := hlip (tangentialCoord y) (tangentialCoord z)
          have h2 : ‖tangentialCoord y - tangentialCoord z‖ ≤ ‖y - z‖ := by
            simpa [show tangentialCoord y - tangentialCoord z = tangentialCoord (y - z) by
              ext i; simp] using norm_tangentialCoord_le (y - z)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hM.le)
        have hdiff_v : |verticalCoord y - verticalCoord z| ≤ ‖y - z‖ := by
          simpa using PiLp.norm_apply_le (y - z) (2 : Fin 3)
        have h1 : C.profile (tangentialCoord y) - C.profile (tangentialCoord z) ≤ M * ‖y - z‖ :=
          (le_abs_self _).trans hdiff_p
        have h2 : -(‖y - z‖) ≤ verticalCoord y - verticalCoord z := neg_le_of_abs_le hdiff_v
        have h3 : (M + 1) * ‖y - z‖ < verticalCoord z - C.profile (tangentialCoord z) := by
          have hlt : (3 * M + 2) * ‖y - z‖ < verticalCoord z - C.profile (tangentialCoord z) :=
            (lt_div_iff₀' (by positivity)).mp hyz
          nlinarith [norm_nonneg (y - z)]
        linarith
      have hm : y ∈ {u | u ∈ boundaryCylinder 3 r₀ M ∧
          C.profile (tangentialCoord u) < verticalCoord u} := ⟨hy_cyl, hy_above⟩
      rw [← hmatch1, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
      exact hm.1
    have hle : (verticalCoord z - C.profile (tangentialCoord z)) / (3 * M + 2) ≤
        Metric.infDist (C.fromCoord z) Ωᶜ := by
      rw [Metric.le_infDist hcompl_ne]
      intro w hw
      rw [dist_comm]
      exact not_lt.mp fun hlt ↦ hw (hball_sub hlt)
    exact (div_le_iff₀' (by positivity)).mp hle
  let htilde : Euclid3 → ℝ := fun z ↦ h (C.fromCoord z)
  have hfrom_cd : ContDiff ℝ 1 C.fromCoord := by
    have hdef : C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y :=
      C.fromCoord_def
    rw [hdef]
    exact ContDiff.add contDiff_const C.rotation.symm.toContinuousLinearMap.contDiff
  have hhtilde_cd : ContDiffOn ℝ 1 htilde W :=
    hh.comp hfrom_cd.contDiffOn fun z hz ↦ hW_sub_Ω ⟨z, hz, rfl⟩
  have hnorm_fderiv_htilde : ∀ z ∈ W, ‖fderiv ℝ htilde z‖ = ‖fderiv ℝ h (C.fromCoord z)‖ := by
    intro z hz
    have hd_h : HasFDerivAt h (fderiv ℝ h (C.fromCoord z)) (C.fromCoord z) :=
      ((hh.differentiableOn one_ne_zero (C.fromCoord z) (hW_sub_Ω ⟨z, hz, rfl⟩)).differentiableAt
        (hΩ_open.mem_nhds (hW_sub_Ω ⟨z, hz, rfl⟩))).hasFDerivAt
    have hd_from : HasFDerivAt C.fromCoord C.rotation.symm.toContinuousLinearMap z := by
      have h1 := C.rotation.symm.toContinuousLinearMap.hasFDerivAt (x := z) |>.const_add C.center
      have hdef : C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y :=
        C.fromCoord_def
      rwa [hdef]
    change ‖fderiv ℝ (h ∘ C.fromCoord) z‖ = _
    rw [(hd_h.comp z hd_from).fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ C.rotation.symm
  -- Change coordinates from U_dom to U via measure-preserving C.fromCoord
  have hfrom_emb : MeasurableEmbedding C.fromCoord := by
    let hhomeo : Homeomorph Euclid3 Euclid3 :=
      C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
    have heq : C.fromCoord = ⇑hhomeo := by
      ext y; simp [BoundaryGraphChart.fromCoord_apply, hhomeo]
    rw [heq]
    exact hhomeo.measurableEmbedding
  have hfrom_mp := chart_fromCoord_measurePreserving C
  have hcoord_step :
      ∫⁻ x in U_dom, ∫⁻ y in U_dom ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) := by
    have hfrom_norm : ∀ a b : Euclid3, ‖C.fromCoord a - C.fromCoord b‖ = ‖a - b‖ := fun a b ↦ by
      simp only [BoundaryGraphChart.fromCoord_apply, add_sub_add_left_eq_sub, ← map_sub,
        LinearIsometryEquiv.norm_map]
    calc ∫⁻ x in U_dom, ∫⁻ y in U_dom ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ x in C.fromCoord '' U, ∫⁻ y in (C.fromCoord '' U) ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) := by
          refine le_trans ?_ (lintegral_mono_set hU_dom_sub)
          refine setLIntegral_mono' (hΩ_open.measurableSet.inter measurableSet_ball) fun x _ ↦ ?_
          exact lintegral_mono_set (inter_subset_inter_left _ hU_dom_sub)
      _ = ∫⁻ x in U, ∫⁻ y in (C.fromCoord '' U) ∩ {y | ‖C.fromCoord x - y‖ < δ},
            ENNReal.ofReal ((h (C.fromCoord x) - h y) ^ 2 / ‖C.fromCoord x - y‖ ^ 4) :=
          (hfrom_mp.setLIntegral_comp_emb hfrom_emb
            (fun x ↦ ∫⁻ y in (C.fromCoord '' U) ∩ {y | ‖x - y‖ < δ},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) U).symm
      _ = ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) := by
          congr 1; ext x
          have himg : C.fromCoord '' (U ∩ {y | ‖x - y‖ < δ}) =
              (C.fromCoord '' U) ∩ {y | ‖C.fromCoord x - y‖ < δ} := by
            ext z
            constructor
            · rintro ⟨y, ⟨hyU, hxy⟩, rfl⟩
              exact ⟨⟨y, hyU, rfl⟩, by simpa [hfrom_norm] using hxy⟩
            · rintro ⟨⟨y, hyU, rfl⟩, hxy⟩
              exact ⟨y, ⟨hyU, by simpa [hfrom_norm] using hxy⟩, rfl⟩
          rw [← himg]
          simpa [htilde, hfrom_norm] using (hfrom_mp.setLIntegral_comp_emb hfrom_emb
            (fun y ↦ ENNReal.ofReal ((h (C.fromCoord x) - h y) ^ 2 / ‖C.fromCoord x - y‖ ^ 4))
            (U ∩ {y | ‖x - y‖ < δ})).symm
  -- Geometric membership helpers for the 3-segment path
  have hshift_W : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) ((M + 2) * δ), x + s • unitVert3 ∈ W := by
    intro x hx s hs
    have hxc := mem_boundaryCylinder.mp hx.1
    have hs_lt : s ≤ r₀ / 8 := by
      have : (M + 2) * δ = r₀ / 8 := by simp only [δ]; field_simp
      linarith [hs.2]
    refine ⟨mem_boundaryCylinder.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [tangentialCoord_add_smul_unitVert3]; linarith [hxc.1]
    · rw [verticalCoord_add_smul_unitVert3]
      have h1 : |verticalCoord x + s| ≤ |verticalCoord x| + |s| := abs_add_le _ _
      rw [abs_of_nonneg hs.1] at h1
      nlinarith [hxc.2]
    · rw [tangentialCoord_add_smul_unitVert3, verticalCoord_add_smul_unitVert3]
      linarith [hx.2, hs.1]
  have hmid_W : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      let a := (M + 2) * ‖x - y‖
      let z := (x + a • unitVert3) + t • (y - x)
      z ∈ W ∧ 2 * ‖x - y‖ < verticalCoord z - C.profile (tangentialCoord z) := by
    intro x hx y hy hxy t ht a z
    have hxc := mem_boundaryCylinder.mp hx.1
    have hyc := mem_boundaryCylinder.mp hy.1
    have ha_nn : 0 ≤ a := by positivity
    have ha_lt : a < r₀ / 8 := by
      have : (M + 2) * δ = r₀ / 8 := by simp only [δ]; field_simp
      nlinarith
    have hzt : tangentialCoord z = (1 - t) • tangentialCoord x + t • tangentialCoord y := by
      have hz' : z = (x + t • (y - x)) + a • unitVert3 := by simp only [z]; abel
      rw [hz', tangentialCoord_add_smul_unitVert3]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, tangentialCoord_apply,
        smul_eq_mul]
      ring
    have hzv : verticalCoord z = (1 - t) * verticalCoord x + t * verticalCoord y + a := by
      have hz' : z = (x + t • (y - x)) + a • unitVert3 := by simp only [z]; abel
      rw [hz', verticalCoord_add_smul_unitVert3]
      simp only [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have htang_lt : ‖tangentialCoord z‖ < r₀ / 2 := by
      rw [hzt]
      calc ‖(1 - t) • tangentialCoord x + t • tangentialCoord y‖
          ≤ ‖(1 - t) • tangentialCoord x‖ + ‖t • tangentialCoord y‖ := norm_add_le _ _
        _ = (1 - t) * ‖tangentialCoord x‖ + t * ‖tangentialCoord y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1]
        _ < (1 - t) * (r₀ / 4) + t * (r₀ / 4) := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simpa using hxc.1
            · nlinarith [hxc.1, hyc.1, ht.2]
        _ < r₀ / 2 := by linarith
    have hvert_lt : |verticalCoord z| < (2 * M + 2) * (r₀ / 2) := by
      rw [hzv]
      have h1 : |(1 - t) * verticalCoord x + t * verticalCoord y + a| ≤
          (1 - t) * |verticalCoord x| + t * |verticalCoord y| + a := by
        calc |(1 - t) * verticalCoord x + t * verticalCoord y + a|
            ≤ |(1 - t) * verticalCoord x + t * verticalCoord y| + |a| := abs_add_le _ _
          _ ≤ |(1 - t) * verticalCoord x| + |t * verticalCoord y| + a := by
              rw [abs_of_nonneg ha_nn]; gcongr; exact abs_add_le _ _
          _ = (1 - t) * |verticalCoord x| + t * |verticalCoord y| + a := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      nlinarith [hxc.2, hyc.2, ht.1, ht.2]
    have hgap : 2 * ‖x - y‖ < verticalCoord z - C.profile (tangentialCoord z) := by
      have hdx : ‖tangentialCoord z - tangentialCoord x‖ ≤ t * ‖x - y‖ := by
        have heq : tangentialCoord z - tangentialCoord x = t • tangentialCoord (y - x) := by
          rw [hzt]; ext i; simp [tangentialCoord_apply]; ring
        rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
        have : ‖tangentialCoord (y - x)‖ ≤ ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_tangentialCoord_le (y - x)
        exact mul_le_mul_of_nonneg_left this ht.1
      have hdy : ‖tangentialCoord z - tangentialCoord y‖ ≤ (1 - t) * ‖x - y‖ := by
        have heq : tangentialCoord z - tangentialCoord y = (1 - t) • tangentialCoord (x - y) := by
          rw [hzt]; ext i; simp [tangentialCoord_apply]; ring
        rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        exact mul_le_mul_of_nonneg_left (norm_tangentialCoord_le (x - y)) (by linarith [ht.2])
      have hpx : C.profile (tangentialCoord z) - C.profile (tangentialCoord x) ≤
          M * (t * ‖x - y‖) :=
        ((le_abs_self _).trans (hlip _ _)).trans (mul_le_mul_of_nonneg_left hdx hM.le)
      have hpy : C.profile (tangentialCoord z) - C.profile (tangentialCoord y) ≤
          M * ((1 - t) * ‖x - y‖) :=
        ((le_abs_self _).trans (hlip _ _)).trans (mul_le_mul_of_nonneg_left hdy hM.le)
      have hcomb : C.profile (tangentialCoord z) -
          ((1 - t) * C.profile (tangentialCoord x) + t * C.profile (tangentialCoord y)) ≤
          M * ‖x - y‖ := by
        have hident : C.profile (tangentialCoord z) -
            ((1 - t) * C.profile (tangentialCoord x) + t * C.profile (tangentialCoord y)) =
            (1 - t) * (C.profile (tangentialCoord z) - C.profile (tangentialCoord x)) +
              t * (C.profile (tangentialCoord z) - C.profile (tangentialCoord y)) := by ring
        rw [hident]
        have h1 : (1 - t) * (C.profile (tangentialCoord z) - C.profile (tangentialCoord x)) ≤
            (1 - t) * (M * (t * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hpx (by linarith [ht.2])
        have h2 : t * (C.profile (tangentialCoord z) - C.profile (tangentialCoord y)) ≤
            t * (M * ((1 - t) * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hpy ht.1
        have h3 : 2 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
        have h4 : (1 - t) * (M * (t * ‖x - y‖)) + t * (M * ((1 - t) * ‖x - y‖)) =
            (2 * t * (1 - t)) * (M * ‖x - y‖) := by ring
        nlinarith [mul_nonneg hM.le (norm_nonneg (x - y))]
      have hbase : (1 - t) * C.profile (tangentialCoord x) + t * C.profile (tangentialCoord y) <
          (1 - t) * verticalCoord x + t * verticalCoord y := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using hx.2
        · nlinarith [hx.2, hy.2, ht.2]
      rw [hzv]
      linarith
    exact ⟨⟨mem_boundaryCylinder.mpr ⟨htang_lt, hvert_lt⟩, by linarith [norm_nonneg (x - y)]⟩, hgap⟩
  have hsum_3 :
      ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - C.profile (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) :=
    epigraph_three_seg_bound hM hU_open hW_open hU_sub_W hprof_cont (fun _ hz ↦ hz.2)
      (fun _ hz ↦ hz.2) hshift_W hmid_W hhtilde_cd
  have hpush_Ω :
      ∫⁻ z in W, ENNReal.ofReal
          ((verticalCoord z - C.profile (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) ≤
        ENNReal.ofReal (3 * M + 2) *
          ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) := by
    calc ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - C.profile (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2)
        ≤ ∫⁻ z in W, ENNReal.ofReal (3 * M + 2) *
            ENNReal.ofReal (Metric.infDist (C.fromCoord z) Ωᶜ *
              ‖fderiv ℝ h (C.fromCoord z)‖ ^ 2) := by
          refine setLIntegral_mono' hW_open.measurableSet fun z hz ↦ ?_
          rw [hnorm_fderiv_htilde z hz, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle := hheight_le_infDist z hz
          nlinarith [sq_nonneg ‖fderiv ℝ h (C.fromCoord z)‖]
      _ = ENNReal.ofReal (3 * M + 2) *
            ∫⁻ z in W, ENNReal.ofReal
              (Metric.infDist (C.fromCoord z) Ωᶜ * ‖fderiv ℝ h (C.fromCoord z)‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (3 * M + 2) *
            ∫⁻ w in C.fromCoord '' W,
              ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) := by
          congr 1
          exact hfrom_mp.setLIntegral_comp_emb hfrom_emb
            (fun w ↦ ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2)) W
      _ ≤ ENNReal.ofReal (3 * M + 2) *
            ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) :=
          mul_le_mul' le_rfl (lintegral_mono_set hW_sub_Ω)
  calc ∫⁻ x in U_dom, ∫⁻ y in U_dom ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
          ENNReal.ofReal ((htilde x - htilde y) ^ 2 / ‖x - y‖ ^ 4) := hcoord_step
    _ ≤ ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * volume (ball (0 : Euclid3) 1) *
          (ENNReal.ofReal (3 * M + 2) *
            ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2)) :=
        hsum_3.trans (mul_le_mul' le_rfl hpush_Ω)
    _ = ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) := by
        have hrearr : ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * volume (ball (0 : Euclid3) 1) *
            (ENNReal.ofReal (3 * M + 2) *
              ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2)) =
            (ENNReal.ofReal (3 * (128 * (M + 2) + 4)) * ENNReal.ofReal (3 * M + 2)) *
              volume (ball (0 : Euclid3) 1) *
              ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2) := by ring
        rw [hrearr, ← ENNReal.ofReal_mul (by positivity)]

end EpigraphHelpers

section WeightedGradientGlobal

/-- **Weighted-gradient embedding into $H^{1/2}(\Omega)$**: on every bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$, there exists a geometric constant $C_\Omega \ge 0$ such that every
function $h \in C^1(\Omega; \mathbb{R})$ satisfies
$$[h]_{H^{1/2}(\Omega)}^2 \le C_\Omega \left( \int_\Omega h(x)^2\,dx +
  \int_\Omega \mathrm{dist}(x, \Omega^c)\,\|Dh(x)\|^2\,dx \right).$$ -/
theorem exists_gagliardoSeminorm_half_two_le_weightedGrad {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Euclid3 → ℝ, ContDiffOn ℝ 1 h Ω →
      (gagliardoSeminorm 3 (1 / 2) 2 Ω volume h) ^ 2 ≤
        ENNReal.ofReal C *
          ((∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2)) +
           (∫⁻ x in Ω, ENNReal.ofReal (Metric.infDist x Ωᶜ * ‖fderiv ℝ h x‖ ^ 2))) := by
  classical
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hLip⟩
  rcases hasLipschitzBoundary_iff.mp hLip with ⟨_, hr₀, hM, hopen, hcharts⟩
  have hΩ_fin : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
  -- Cover compact frontier Ω with finitely many chart balls of radius r₀ / 8
  have hfr_comp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨I_set, hI_sub', hI_fin, hI_cov'⟩ := hfr_comp.elim_finite_subcover_image
    (c := fun z ↦ ball z (r₀ / 8)) (fun _ _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (by positivity)⟩)
  let I : Finset Euclid3 := hI_fin.toFinset
  have hI_sub : ∀ z ∈ I, z ∈ frontier Ω := fun z hz ↦ hI_sub' (hI_fin.mem_toFinset.mp hz)
  have hI_cov : frontier Ω ⊆ ⋃ z ∈ I, ball z (r₀ / 8) := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hI_cov' hx)
    exact mem_iUnion₂.mpr ⟨z, hI_fin.mem_toFinset.mpr hz, hxz⟩
  -- Cover compact interior piece K_int := closure Ω \ ⋃_{z ∈ I} ball z (r₀ / 8)
  let U_fr : Set Euclid3 := ⋃ z ∈ I, ball z (r₀ / 8)
  let K_int : Set Euclid3 := closure Ω \ U_fr
  have hU_fr_open : IsOpen U_fr := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hK_int_comp : IsCompact K_int := hbdd.isCompact_closure.diff hU_fr_open
  have hK_int_sub : K_int ⊆ Ω := by
    intro x ⟨hxcl, hxnfr⟩
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hopen.interior_eq]⟩
    exact hxnfr (hI_cov hxfr)
  -- For each x ∈ K_int, pick r_x > 0 with ball x (4 * r_x) ⊆ Ω
  have hrad_int : ∀ x ∈ K_int, ∃ r : ℝ, 0 < r ∧ ball x (4 * r) ⊆ Ω := by
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen x (hK_int_sub hx)
    exact ⟨ρ / 4, by positivity, by simpa [show 4 * (ρ / 4) = ρ by ring] using hsub⟩
  choose r_int hr_int_pos hr_int_sub using hrad_int
  let r_fn : Euclid3 → ℝ := fun x ↦ if hx : x ∈ K_int then r_int x hx else 1
  have hr_fn_pos : ∀ x : Euclid3, 0 < r_fn x := fun x ↦ by
    dsimp only [r_fn]; split_ifs with hx
    · exact hr_int_pos x hx
    · exact one_pos
  obtain ⟨J_set, hJ_sub', hJ_fin, hJ_cov'⟩ := hK_int_comp.elim_finite_subcover_image
    (c := fun x ↦ ball x (r_fn x)) (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr_fn_pos x)⟩)
  let J : Finset Euclid3 := hJ_fin.toFinset
  have hJ_sub : ∀ x ∈ J, x ∈ K_int := fun x hx ↦ hJ_sub' (hJ_fin.mem_toFinset.mp hx)
  have hJ_cov : K_int ⊆ ⋃ x ∈ J, ball x (r_fn x) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hJ_cov' hy)
    exact mem_iUnion₂.mpr ⟨x, hJ_fin.mem_toFinset.mpr hx, hyx⟩
  -- Uniform near-pair threshold δ₀ > 0
  let δ_bdry : ℝ := min (r₀ / 8) (r₀ / (8 * (M + 2)))
  have hδ_bdry_pos : 0 < δ_bdry := lt_min (by positivity) (by positivity)
  let δ₀ : ℝ := if hJ : J.Nonempty then min δ_bdry (J.inf' hJ r_fn) else δ_bdry
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with hJ
    · refine lt_min hδ_bdry_pos ?_
      rw [Finset.lt_inf'_iff]
      exact fun x _ ↦ hr_fn_pos x
    · exact hδ_bdry_pos
  have hδ₀_le_bdry : δ₀ ≤ δ_bdry := by
    dsimp only [δ₀]; split_ifs with hJ
    · exact min_le_left _ _
    · exact le_rfl
  have hδ₀_le_r : ∀ x ∈ J, δ₀ ≤ r_fn x := by
    intro x hx
    have hJ : J.Nonempty := ⟨x, hx⟩
    dsimp only [δ₀]; split_ifs
    exact (min_le_right _ _).trans (Finset.inf'_le r_fn hx)
  -- Assemble the constant C
  let V₁ : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  let VΩ : ℝ := (volume Ω).toReal
  let C_far : ℝ := (4 / δ₀ ^ 4) * VΩ
  let C_bdry : ℝ := (I.card : ℝ) * (3 * (128 * (M + 2) + 4) * (3 * M + 2) * V₁)
  let C_int : ℝ := (J.card : ℝ) * (16 * V₁)
  let C : ℝ := max C_far (C_bdry + C_int)
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ C_far) (le_max_left _ _), fun h hh ↦ ?_⟩
  have hΩ_cov : Ω ⊆ (⋃ z ∈ I, Ω ∩ ball z (r₀ / 8)) ∪ (⋃ x ∈ J, ball x (r_fn x)) := by
    intro x hx
    by_cases hxfr : x ∈ U_fr
    · obtain ⟨z, hzI, hxz⟩ := mem_iUnion₂.mp hxfr
      exact Or.inl (mem_iUnion₂.mpr ⟨z, hzI, hx, hxz⟩)
    · have hxK : x ∈ K_int := ⟨subset_closure hx, hxfr⟩
      exact Or.inr (hJ_cov hxK)
  have hh_meas : AEMeasurable h (volume.restrict Ω) := by
    have hm := measurable_indicator_of_continuousOn_borel hopen.measurableSet hh.continuousOn
    exact hm.aemeasurable.congr ((ae_restrict_iff' hopen.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ indicator_of_mem hx h))
  rw [gagliardoSeminorm_half_two_sq_eq hh_meas]
  -- Split the inner y-integral into far (‖x - y‖ ≥ δ₀) and near (‖x - y‖ < δ₀)
  have hsplit_far_near :
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
        (∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖},
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
        (∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) := by
    have hinner : ∀ x ∈ Ω,
        ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          (∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
          (∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) := by
      intro x _
      have hunion : Ω = (Ω ∩ {y | δ₀ ≤ ‖x - y‖}) ∪ (Ω ∩ {y | ‖x - y‖ < δ₀}) := by
        ext y; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hy ↦ (le_or_gt δ₀ ‖x - y‖).imp (fun h1 ↦ ⟨hy, h1⟩) (fun h2 ↦ ⟨hy, h2⟩),
          fun h ↦ h.elim And.left And.left⟩
      conv_lhs => rw [hunion]
      exact lintegral_union_le _ _ _
    have hmeas_far : AEMeasurable (fun x : Euclid3 ↦
        ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4))
        (volume.restrict Ω) := by
      let S_far : Set (Euclid3 × Euclid3) := {p | δ₀ ≤ ‖p.1 - p.2‖}
      have hS_meas : MeasurableSet S_far :=
        measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
      have hm : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
          S_far.indicator (fun q ↦ ENNReal.ofReal ((h q.1 - h q.2) ^ 2 / ‖q.1 - q.2‖ ^ 4)) p)
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        (aemeasurable_enorm_gagliardo_half_two hh_meas).indicator hS_meas
      have heq : (fun x : Euclid3 ↦
          ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) =
          fun x ↦ ∫⁻ y in Ω,
            S_far.indicator (fun q ↦ ENNReal.ofReal ((h q.1 - h q.2) ^ 2 / ‖q.1 - q.2‖ ^ 4))
              (x, y) := by
        ext x
        have hSm : MeasurableSet (Ω ∩ {y : Euclid3 | δ₀ ≤ ‖x - y‖}) :=
          hopen.measurableSet.inter (measurableSet_le measurable_const
            (continuous_const.sub continuous_id).norm.measurable)
        rw [← lintegral_indicator hSm, ← lintegral_indicator hopen.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ Ω <;> by_cases hxy : δ₀ ≤ ‖x - y‖ <;> simp [S_far, hy, hxy]
      rw [heq]
      exact hm.lintegral_prod_right'
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ x in Ω,
            ((∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
             (∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4))) :=
          setLIntegral_mono' hopen.measurableSet hinner
      _ = (∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
          (∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) :=
          lintegral_add_left' hmeas_far _
  -- Bound far pairs
  have hfar : ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖},
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal C_far * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2) := by
    calc ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ₀ ≤ ‖x - y‖},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ENNReal.ofReal (4 / δ₀ ^ 4) * volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2) :=
          far_pair_lintegral_le hopen.measurableSet hΩ_fin hδ₀_pos h
      _ = ENNReal.ofReal C_far * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2) := by
          rw [← ENNReal.ofReal_toReal hΩ_fin, ← ENNReal.ofReal_mul (by positivity)]
  -- Bound near pairs using the finite cover I ∪ J
  let W_grad := ∫⁻ w in Ω, ENNReal.ofReal (Metric.infDist w Ωᶜ * ‖fderiv ℝ h w‖ ^ 2)
  have hnear : ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal (C_bdry + C_int) * W_grad := by
    have hcov_le :
        ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          (∑ z ∈ I, ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
          (∑ x₀ ∈ J, ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) := by
      calc ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
          ≤ ∫⁻ x in (⋃ z ∈ I, Ω ∩ ball z (r₀ / 8)) ∪ (⋃ x₀ ∈ J, ball x₀ (r_fn x₀)),
              ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) :=
            lintegral_mono_set hΩ_cov
        _ ≤ (∫⁻ x in ⋃ z ∈ I, Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
            (∫⁻ x in ⋃ x₀ ∈ J, ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) :=
            lintegral_union_le _ _ _
        _ ≤ (∑ z ∈ I, ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) +
            (∑ x₀ ∈ J, ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)) :=
            add_le_add (lintegral_biUnion_finset_le I _ _) (lintegral_biUnion_finset_le J _ _)
    have hsum_I :
        ∑ z ∈ I, ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          ENNReal.ofReal C_bdry * W_grad := by
      have hterm : ∀ z ∈ I,
          ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
            ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2) * V₁) * W_grad := by
        intro z hzI
        obtain ⟨Cchart, hcent, h0, hlip, hmatch⟩ := hcharts z (hI_sub z hzI)
        have hstep := epigraph_chart_lintegral_le hopen hbdd hr₀ hM Cchart h0 hlip hmatch hh
        rw [hcent] at hstep
        have hle_chart :
            ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
              ∫⁻ x in Ω ∩ ball z (r₀ / 4),
                ∫⁻ y in (Ω ∩ ball z (r₀ / 4)) ∩ {y | ‖x - y‖ < r₀ / (8 * (M + 2))},
                  ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) := by
          have hsub_outer : Ω ∩ ball z (r₀ / 8) ⊆ Ω ∩ ball z (r₀ / 4) :=
            inter_subset_inter_right Ω (ball_subset_ball (by linarith))
          calc ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                  ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
              ≤ ∫⁻ x in Ω ∩ ball z (r₀ / 8),
                  ∫⁻ y in (Ω ∩ ball z (r₀ / 4)) ∩ {y | ‖x - y‖ < r₀ / (8 * (M + 2))},
                    ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) := by
                refine setLIntegral_mono' (hopen.measurableSet.inter measurableSet_ball)
                  fun x hx ↦ lintegral_mono_set fun y hy ↦ ?_
                have hxy_r : ‖x - y‖ < r₀ / 8 :=
                  hy.2.trans_le (hδ₀_le_bdry.trans (min_le_left _ _))
                have hxy_d : ‖x - y‖ < r₀ / (8 * (M + 2)) :=
                  hy.2.trans_le (hδ₀_le_bdry.trans (min_le_right _ _))
                have hyB : y ∈ ball z (r₀ / 4) := by
                  have hxB : dist x z < r₀ / 8 := by simpa [mem_ball] using hx.2
                  rw [mem_ball]
                  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
                    _ = ‖x - y‖ + dist x z := by rw [dist_comm, dist_eq_norm]
                    _ < r₀ / 8 + r₀ / 8 := add_lt_add hxy_r hxB
                    _ = r₀ / 4 := by ring
                exact ⟨⟨hy.1, hyB⟩, hxy_d⟩
            _ ≤ ∫⁻ x in Ω ∩ ball z (r₀ / 4),
                  ∫⁻ y in (Ω ∩ ball z (r₀ / 4)) ∩ {y | ‖x - y‖ < r₀ / (8 * (M + 2))},
                    ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) :=
                lintegral_mono_set hsub_outer
        calc ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
            ≤ ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2)) *
                volume (ball (0 : Euclid3) 1) * W_grad := hle_chart.trans hstep
          _ = ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2) * V₁) * W_grad := by
              rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
                ← ENNReal.ofReal_mul (by positivity)]
      calc ∑ z ∈ I, ∫⁻ x in Ω ∩ ball z (r₀ / 8), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
          ≤ ∑ _ ∈ I, ENNReal.ofReal (3 * (128 * (M + 2) + 4) * (3 * M + 2) * V₁) * W_grad :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal C_bdry * W_grad := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsum_J :
        ∑ x₀ ∈ J, ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          ENNReal.ofReal C_int * W_grad := by
      have hterm : ∀ x₀ ∈ J,
          ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
            ENNReal.ofReal (16 * V₁) * W_grad := by
        intro x₀ hx₀J
        have hx₀K : x₀ ∈ K_int := hJ_sub x₀ hx₀J
        have hr_eq : r_fn x₀ = r_int x₀ hx₀K := by dsimp only [r_fn]; split_ifs; rfl
        have hr_sub : ball x₀ (4 * r_fn x₀) ⊆ Ω := hr_eq ▸ hr_int_sub x₀ hx₀K
        have hstep := interior_ball_lintegral_le hopen hbdd (hr_fn_pos x₀) hr_sub hh
        have hle_ball :
            ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
              ∫⁻ x in ball x₀ (2 * r_fn x₀), ∫⁻ y in ball x₀ (2 * r_fn x₀),
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) := by
          have hr_le : r_fn x₀ ≤ 2 * r_fn x₀ := by linarith [hr_fn_pos x₀]
          calc ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                  ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
              ≤ ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in ball x₀ (2 * r_fn x₀),
                  ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) := by
                refine setLIntegral_mono' measurableSet_ball fun x hx ↦ lintegral_mono_set
                  fun y hy ↦ ?_
                rw [mem_ball] at hx ⊢
                calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
                  _ = ‖x - y‖ + dist x x₀ := by rw [dist_comm y x, dist_eq_norm]
                  _ < δ₀ + r_fn x₀ := add_lt_add hy.2 hx
                  _ ≤ r_fn x₀ + r_fn x₀ := by have := hδ₀_le_r x₀ hx₀J; linarith
                  _ = 2 * r_fn x₀ := by ring
            _ ≤ ∫⁻ x in ball x₀ (2 * r_fn x₀), ∫⁻ y in ball x₀ (2 * r_fn x₀),
                  ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) :=
                lintegral_mono_set (ball_subset_ball hr_le)
        calc ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
            ≤ ENNReal.ofReal 16 * volume (ball (0 : Euclid3) 1) * W_grad := hle_ball.trans hstep
          _ = ENNReal.ofReal (16 * V₁) * W_grad := by
              rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
                ← ENNReal.ofReal_mul (by positivity)]
      calc ∑ x₀ ∈ J, ∫⁻ x in ball x₀ (r_fn x₀), ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
          ≤ ∑ _ ∈ J, ENNReal.ofReal (16 * V₁) * W_grad := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal C_int * W_grad := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
    have hC_bdry_nn : 0 ≤ C_bdry :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hV₁_nn)
    have hC_int_nn : 0 ≤ C_int :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hV₁_nn)
    calc ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | ‖x - y‖ < δ₀},
            ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ENNReal.ofReal C_bdry * W_grad + ENNReal.ofReal C_int * W_grad :=
          hcov_le.trans (add_le_add hsum_I hsum_J)
      _ = ENNReal.ofReal (C_bdry + C_int) * W_grad := by
          rw [← add_mul, ← ENNReal.ofReal_add hC_bdry_nn hC_int_nn]
  calc ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ENNReal.ofReal C_far * (∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2)) +
        ENNReal.ofReal (C_bdry + C_int) * W_grad :=
        hsplit_far_near.trans (add_le_add hfar hnear)
    _ ≤ ENNReal.ofReal C * (∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2)) +
        ENNReal.ofReal C * W_grad := by
        have h1 : C_far ≤ C := le_max_left _ _
        have h2 : C_bdry + C_int ≤ C := le_max_right _ _
        gcongr
    _ = ENNReal.ofReal C * ((∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2)) + W_grad) := by
        rw [mul_add]

end WeightedGradientGlobal

end MeasureTheory
