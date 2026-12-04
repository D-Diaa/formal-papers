module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSobolevScale
public import PaperLib.Probability.JumpDirichletHeatKernel.NashUltracontractivity

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale-Adapted Local and Global Nash Inequalities for Jump Dirichlet Forms

Scale-invariant ball-averaging Nash inequalities and global small-time Nash inequalities for
admissible Euclidean pure-jump Dirichlet forms `IsAdmissibleJumpKernel β α ψ κ`.

## Main declarations

* `ProbabilityTheory.exists_thickening_nash_step`: unified ball-averaging $L^2$ splitting on any
  thickened measurable pair $U \subseteq W$ at scale $s > 0$.
* `ProbabilityTheory.exists_ball_nash`: scale-invariant local ball Nash inequality with exponent
  $\delta = \alpha / 2 \in (0, 1)$, valid for all dimensions $d \ge 1$.
* `ProbabilityTheory.exists_univ_smallTime_nash`: global small-time Nash inequality on
  $\mathbb{R}^d$ matching `SatisfiesNashInequality` with spectral dimension $\nu = 2 d / \alpha$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Translation and Tonelli Helpers -/

section TranslationHelpers

private lemma setLIntegral_ball_translate {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ y in Metric.ball x s, f y =
      ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, f (x + h) := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_add_left_eq_self _ x]
  refine lintegral_congr fun h ↦ ?_
  by_cases hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s
  · have hx : x + h ∈ Metric.ball x s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    simp only [Set.indicator_of_mem hh, Set.indicator_of_mem hx]
  · have hx : x + h ∉ Metric.ball x s := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem hx]

private lemma setLIntegral_add_right_le {d : ℕ} {U W : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (h : EuclideanSpace ℝ (Fin d)) (hshift : ∀ x ∈ U, x + h ∈ W)
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in U, g (x + h) ≤ ∫⁻ y in W, g y := by
  rw [← lintegral_indicator hU, ← lintegral_indicator hW,
    ← lintegral_add_right_eq_self (W.indicator g) h]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hshift x hx), le_rfl]
  · simp only [Set.indicator_of_notMem hx, zero_le]

private lemma lintegral_triple_swap₃ {E : Type*} [MeasurableSpace E]
    {μ₁ μ₂ μ₃ : Measure E} [SFinite μ₁] [SFinite μ₂] [SFinite μ₃]
    {ind : E → E → E → ℝ≥0∞} {g : E → ℝ≥0∞}
    (hind : Measurable (fun q : (E × E) × E ↦ ind q.1.1 q.1.2 q.2)) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ h, ∫⁻ u, ind x h u * g u ∂μ₃ ∂μ₂ ∂μ₁ =
      ∫⁻ u, (∫⁻ h, ∫⁻ x, ind x h u ∂μ₁ ∂μ₂) * g u ∂μ₃ := by
  have h1 : ∀ x, ∫⁻ h, ∫⁻ u, ind x h u * g u ∂μ₃ ∂μ₂ =
      ∫⁻ u, (∫⁻ h, ind x h u ∂μ₂) * g u ∂μ₃ := fun x ↦ by
    have hm : Measurable (Function.uncurry fun h u ↦ ind x h u * g u) :=
      (hind.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
        (hg.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun u ↦ lintegral_mul_const _ ?_
    exact hind.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  simp_rw [h1]
  have hm_ind : Measurable (fun q : (E × E) × E ↦ ind q.1.1 q.2 q.1.2) :=
    hind.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hm_outer : Measurable (Function.uncurry fun x u ↦ (∫⁻ h, ind x h u ∂μ₂) * g u) :=
    hm_ind.lintegral_prod_right'.mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hm_outer.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hm_xh : Measurable (Function.uncurry fun x h ↦ ind x h u) :=
    hind.comp (measurable_id.prodMk measurable_const)
  have hm_x : Measurable (fun x ↦ ∫⁻ h, ind x h u ∂μ₂) := hm_xh.lintegral_prod_right'
  rw [lintegral_mul_const (g u) hm_x, lintegral_lintegral_swap hm_xh.aemeasurable]

private lemma lintegral_double_finsetSum₂ {E : Type*} [MeasurableSpace E]
    {μ₁ μ₂ : Measure E} [SFinite μ₂] {N : ℕ} {g : ℕ → E → E → ℝ≥0∞}
    (hg : ∀ k, Measurable (Function.uncurry (g k))) :
    ∫⁻ x, ∫⁻ h, ∑ k ∈ Finset.range N, g k x h ∂μ₂ ∂μ₁ =
      ∑ k ∈ Finset.range N, ∫⁻ x, ∫⁻ h, g k x h ∂μ₂ ∂μ₁ := by
  have h1 : ∀ x, ∫⁻ h, ∑ k ∈ Finset.range N, g k x h ∂μ₂ =
      ∑ k ∈ Finset.range N, ∫⁻ h, g k x h ∂μ₂ := fun x ↦
    lintegral_finsetSum _ fun k _ ↦ (hg k).comp (measurable_const.prodMk measurable_id)
  simp_rw [h1]
  exact lintegral_finsetSum _ fun k _ ↦ (hg k).lintegral_prod_right'

private lemma measurable_ball_avg {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Measurable w) (s : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
        ∫ y in Metric.ball x s, w y) := by
  refine measurable_const.mul ?_
  have hconv : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y in Metric.ball x s, w y) =
      fun x ↦ ∫ y, (if dist y x < s then w y else 0) := by
    ext x; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : dist y x < s
    · simp only [Set.indicator, Metric.mem_ball, hy, ↓reduceIte]
    · simp only [Set.indicator, Metric.mem_ball, hy, ↓reduceIte]
  rw [hconv]
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist q.2 q.1 < s} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (Measurable.ite hset (hw.comp measurable_snd)
    measurable_const).stronglyMeasurable.integral_prod_right.measurable

private lemma integrableOn_integral_sub_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A B : Set E} (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤)
    {v : E → ℝ} (hv : Measurable v)
    (hA2 : IntegrableOn (fun x ↦ v x ^ 2) A μ) (hB2 : IntegrableOn (fun x ↦ v x ^ 2) B μ) :
    IntegrableOn (fun u ↦ ∫ w in B, (v u - v w) ^ 2 ∂μ) A μ := by
  have hA1 := integrableOn_of_sq_integrableOn hA hv hA2
  have hinner : ∀ u, ∫ w in B, (v u - v w) ^ 2 ∂μ =
      μ.real B * v u ^ 2 - (2 * ∫ w in B, v w ∂μ) * v u + ∫ w in B, v w ^ 2 ∂μ := fun u ↦ by
    rw [integral_sub_sq_eq hB hv hB2 (v u)]; ring
  simp_rw [hinner]
  exact ((hA2.const_mul _).sub (hA1.const_mul _)).add (integrableOn_const hA)

private lemma dirichletForm_eq_lintegral_double {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {W : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W) :
    ∫⁻ u in W, ∫⁻ z in W,
        ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z) =
      ENNReal.ofReal (nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
    ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z)
  have hfE_meas : Measurable (Function.uncurry fE) :=
    measurable_jumpEnergyIntegrand hadm hw.1
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff hw hw, ← Measure.prod_restrict]
  have hprod : ∫⁻ u in W, ∫⁻ z in W, fE u z =
      ∫⁻ q, Function.uncurry fE q ∂((volume.restrict W).prod (volume.restrict W)) :=
    (lintegral_prod (Function.uncurry fE) hfE_meas.aemeasurable).symm
  rw [hprod]
  have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w q.1 - w q.2) * (w q.1 - w q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
      fun q ↦ (w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by ext q; ring
  rw [hEq]
  exact (ofReal_integral_eq_lintegral_ofReal (by rw [Measure.prod_restrict]; exact hw.2)
    (ae_of_all _ fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mul_nonneg (sq_nonneg _) (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff q.1 q.2))).symm

end TranslationHelpers

/-! ### 2. Unified Ball-Averaging $L^2$ Splitting on Thickened Sets -/

section AveragingNashStep

/-- $L^2$ bound on the $s$-ball average $w_s$ in terms of $\int_W |w|$. -/
private lemma ball_avg_sq_lintegral_le {d : ℕ} {U W : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) (hW : MeasurableSet W) {s : ℝ} (hs : 0 < s)
    (hBall : ∀ x ∈ U, Metric.ball x s ⊆ W)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w)
    (hw1 : IntegrableOn w W volume) :
    let V_s := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)
    let w_s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V_s⁻¹ * ∫ y in Metric.ball x s, w y
    ∫⁻ x in U, ENNReal.ofReal (w_s x ^ 2) ≤
      ENNReal.ofReal (V_s⁻¹ * (∫ y in W, |w y|) ^ 2) := by
  intro V_s w_s
  have hV_s : 0 < V_s := by
    rw [show V_s = s ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 hs]
    have := volume_real_unitBall_pos d; positivity
  let I₁ : ℝ := ∫ y in W, |w y|
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hpt : ∀ x ∈ U, ENNReal.ofReal (w_s x ^ 2) ≤
      ENNReal.ofReal (I₁ / V_s ^ 2) *
        ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, ENNReal.ofReal |w (x + h)| := by
    intro x hx
    have hsub := hBall x hx
    have h1 : |w_s x| ≤ V_s⁻¹ * ∫ y in Metric.ball x s, |w y| := by
      dsimp only [w_s]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hV_s)]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.mpr hV_s).le
    have h2 : ∫ y in Metric.ball x s, |w y| ≤ I₁ :=
      setIntegral_mono_set hw1.norm (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
    have h3 : w_s x ^ 2 ≤ (I₁ / V_s ^ 2) * ∫ y in Metric.ball x s, |w y| := by
      have hsq : w_s x ^ 2 = |w_s x| * |w_s x| := by rw [← sq, sq_abs]
      have hbd1 : |w_s x| ≤ V_s⁻¹ * I₁ := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [hsq]
      calc |w_s x| * |w_s x|
          ≤ (V_s⁻¹ * I₁) * (V_s⁻¹ * ∫ y in Metric.ball x s, |w y|) :=
            mul_le_mul hbd1 h1 (abs_nonneg _) (by positivity)
        _ = (I₁ / V_s ^ 2) * ∫ y in Metric.ball x s, |w y| := by ring
    calc ENNReal.ofReal (w_s x ^ 2)
        ≤ ENNReal.ofReal ((I₁ / V_s ^ 2) * ∫ y in Metric.ball x s, |w y|) :=
          ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (I₁ / V_s ^ 2) * ENNReal.ofReal (∫ y in Metric.ball x s, |w y|) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (I₁ / V_s ^ 2) *
            ∫⁻ y in Metric.ball x s, ENNReal.ofReal |w y| := by
          gcongr
          exact (ofReal_integral_eq_lintegral_ofReal (hw1.mono_set hsub).norm
            (ae_of_all _ fun _ ↦ abs_nonneg _)).le
      _ = ENNReal.ofReal (I₁ / V_s ^ 2) *
            ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
              ENNReal.ofReal |w (x + h)| := by
          rw [setLIntegral_ball_translate x s (fun y ↦ ENNReal.ofReal |w y|)]
  have hmeas_ab : Measurable (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal |w (x + h)|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hw_meas.comp (measurable_fst.add measurable_snd)))
  have hI₁_eq : ∫⁻ y in W, ENNReal.ofReal |w y| = ENNReal.ofReal I₁ :=
    (ofReal_integral_eq_lintegral_ofReal hw1.norm (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  have hvol_s : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) = ENNReal.ofReal V_s := by
    rw [show V_s = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)).toReal from rfl,
      ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
  calc ∫⁻ x in U, ENNReal.ofReal (w_s x ^ 2)
      ≤ ∫⁻ x in U, ENNReal.ofReal (I₁ / V_s ^ 2) *
          ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, ENNReal.ofReal |w (x + h)| :=
        setLIntegral_mono' hU hpt
    _ = ENNReal.ofReal (I₁ / V_s ^ 2) *
          ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ENNReal.ofReal |w (x + h)| :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (I₁ / V_s ^ 2) *
          ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ∫⁻ x in U, ENNReal.ofReal |w (x + h)| := by
        rw [lintegral_lintegral_swap hmeas_ab.aemeasurable]
    _ ≤ ENNReal.ofReal (I₁ / V_s ^ 2) *
          ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ∫⁻ y in W, ENNReal.ofReal |w y| := by
        have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun h hh ↦
          setLIntegral_add_right_le hU hW h
            (fun x hx ↦ hBall x hx (Metric.mem_ball.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left]
              exact (dist_zero_right h).symm.trans_lt (Metric.mem_ball.mp hh))))
            (fun y ↦ ENNReal.ofReal |w y|)
        gcongr
    _ = ENNReal.ofReal (I₁ / V_s ^ 2) *
          (ENNReal.ofReal I₁ * ENNReal.ofReal V_s) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hI₁_eq, hvol_s]
    _ = ENNReal.ofReal (V_s⁻¹ * I₁ ^ 2) := by
        rw [← ENNReal.ofReal_mul hI₁_nn, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hV_s.ne']

/-- Direct averaging-difference lintegral bound when a lower bound $c_0 \|x - y\|^{-d-\alpha} \le J$
holds on all pairs with $\|x - y\| < s$. -/
private lemma avg_diff_lintegral_direct {d : ℕ} {β : ℝ≥0∞} {α c₀ : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hc₀ : 0 < c₀)
    {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (hUW : U ⊆ W)
    {s : ℝ} (hs : 0 < s) (hBall : ∀ x ∈ U, Metric.ball x s ⊆ W)
    (hJ_low : ∀ x ∈ U, ∀ y ∈ Metric.ball x s, x ≠ y →
      c₀ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) W volume) :
    let V_s := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)
    let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let w_s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V_s⁻¹ * ∫ y in Metric.ball x s, w y
    ∫⁻ x in U, ENNReal.ofReal ((w x - w_s x) ^ 2) ≤
      ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α *
        nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
  intro V_s V₁ w_s
  have hα₀ := hadm.alpha_pos
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  have hV_s_eq : V_s = s ^ d * V₁ := volume_real_ball_eq d 0 hs
  have hV_s : 0 < V_s := by rw [hV_s_eq]; positivity
  have hV_ball : ∀ x : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball x s) = V_s := fun x ↦ by
    dsimp only [V_s]; rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
    ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z)
  have hpt : ∀ x ∈ U, ENNReal.ofReal ((w x - w_s x) ^ 2) ≤
      ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ y in W, fE x y := by
    intro x hx
    have hsub := hBall x hx
    have hsq := sq_sub_avg_le_avg_sq (A := Metric.ball x s)
      Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_s)
      hw.1 (hw2.mono_set hsub) (w x)
    rw [hV_ball] at hsq
    have hkern : ∀ y ∈ Metric.ball x s,
        (w x - w y) ^ 2 ≤ (c₀⁻¹ * s ^ ((d : ℝ) + α)) *
          ((w x - w y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
      intro y hy
      by_cases hxy : x = y
      · simp [hxy]
      · have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hdist_lt : ‖x - y‖ < s :=
          by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have hpow : s ^ (-(d : ℝ) - α) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) :=
          Real.rpow_le_rpow_of_nonpos hdist_pos hdist_lt.le
            (by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
        have hJ := (mul_le_mul_of_nonneg_left hpow hc₀.le).trans (hJ_low x hx y hy hxy)
        have hmul : 1 ≤ c₀⁻¹ * s ^ ((d : ℝ) + α) * stableLikeJumpKernel β α ψ κ x y := by
          have h1 := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ c₀⁻¹ * s ^ ((d : ℝ) + α))
          have hsimp : c₀⁻¹ * s ^ ((d : ℝ) + α) * (c₀ * s ^ (-(d : ℝ) - α)) = 1 := by
            rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg hs.le]
            field_simp [hc₀.ne', (Real.rpow_pos_of_pos hs _).ne']
          linarith
        nlinarith [sq_nonneg (w x - w y)]
    have hcoef : V_s⁻¹ * (c₀⁻¹ * s ^ ((d : ℝ) + α)) = (c₀ * V₁)⁻¹ * s ^ α := by
      rw [hV_s_eq, Real.rpow_add hs, Real.rpow_natCast]
      field_simp [hc₀.ne', hV₁.ne', (pow_pos hs d).ne']
    calc ENNReal.ofReal ((w x - w_s x) ^ 2)
        ≤ ENNReal.ofReal (V_s⁻¹ * ∫ y in Metric.ball x s, (w x - w y) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal V_s⁻¹ * ENNReal.ofReal (∫ y in Metric.ball x s, (w x - w y) ^ 2) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hV_s.le)
      _ ≤ ENNReal.ofReal V_s⁻¹ *
            ∫⁻ y in Metric.ball x s, ENNReal.ofReal ((w x - w y) ^ 2) := by
          gcongr
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hw.1 (hw2.mono_set hsub) _)
            (ae_of_all _ fun _ ↦ sq_nonneg _)).le
      _ ≤ ENNReal.ofReal V_s⁻¹ *
            ∫⁻ y in Metric.ball x s, ENNReal.ofReal (c₀⁻¹ * s ^ ((d : ℝ) + α)) * fE x y := by
          have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun y hy ↦
            (ENNReal.ofReal_le_ofReal (hkern y hy)).trans_eq (ENNReal.ofReal_mul (by positivity))
          gcongr
      _ = ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ y in Metric.ball x s, fE x y := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_s.le), hcoef]
      _ ≤ ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ y in W, fE x y := by
          have h := lintegral_mono_set (μ := volume) (f := fun y ↦ fE x y) hsub; gcongr
  have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff W w
  calc ∫⁻ x in U, ENNReal.ofReal ((w x - w_s x) ^ 2)
      ≤ ∫⁻ x in U, ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ y in W, fE x y :=
        setLIntegral_mono' hU hpt
    _ = ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ x in U, ∫⁻ y in W, fE x y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α) * ∫⁻ x in W, ∫⁻ y in W, fE x y := by
        have h := lintegral_mono_set (μ := volume) (f := fun x ↦ ∫⁻ y in W, fE x y) hUW; gcongr
    _ = ENNReal.ofReal ((c₀ * V₁)⁻¹ * s ^ α *
          nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
        rw [dirichletForm_eq_lintegral_double hadm hw, ← ENNReal.ofReal_mul (by positivity)]

/-- Straight-line $N$-step ball-averaged interpolation between $w(a)$ and $w(a + b)$. -/
private noncomputable def chainAvg {d : ℕ} (N : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : ℕ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j = 0 then w a else if j = N then w (a + b)
  else (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)))⁻¹ *
    ∫ z in Metric.ball (a + ((j : ℝ) / (N : ℝ)) • b) (1 / 8), w z

/-- Pointwise single-step bound along the straight-line chain $x + \frac{k}{N} h$ for large
averaging radius $s > 1$ ($\beta \neq 0$). -/
private lemma avg_diff_chain_step_pt {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    {U W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W) {s : ℝ}
    (hSeg : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (x + t • h) (1 / 8) ⊆ W)
    {N : ℕ} (hN_ge : 4 * s ≤ (N : ℝ)) (hN_ge_two : 2 ≤ N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) W volume)
    {k : ℕ} (hk_lt : k < N) {x h : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
      ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z)
    ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2) ≤
      if k = 0 then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ z in W, fE x z
      else if k + 1 = N then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in W, fE u (x + h)
      else ENNReal.ofReal (L₃ / V_sm ^ 2) *
        ∫⁻ u in W, ∫⁻ z in W,
          if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then fE u z else 0 := by
  intro V_sm fE
  have hα₀ := hadm.alpha_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hN_pos : 0 < N := by omega
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hV_ball : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c (1 / 8)) = V_sm :=
    fun c ↦ by dsimp only [V_sm]; rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  have hh_norm : ‖h‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hstep_norm : ‖((N : ℝ)⁻¹) • h‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      inv_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith
  have hsub : ∀ j ≤ N, Metric.ball (x + ((j : ℝ) / (N : ℝ)) • h) (1 / 8) ⊆ W := fun j hj ↦
    hSeg x hx h hh ((j : ℝ) / (N : ℝ))
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hj)⟩
  have hJ_pt : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a - b‖ ≤ 1 →
      (w a - w b) ^ 2 ≤ L₃ * ((w a - w b) ^ 2 * stableLikeJumpKernel β α ψ κ a b) := by
    intro a b hle
    by_cases hab : a = b
    · simp [hab]
    · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hJ := stableLikeJumpKernel_ge_inv_of_dist_le_one hα₀
        hadm.hasTemperingProfile hκ hpos hle
      have h1 : 1 ≤ L₃ * stableLikeJumpKernel β α ψ κ a b := by
        have := mul_le_mul_of_nonneg_left hJ hL₃.le
        rwa [mul_inv_cancel₀ hL₃.ne'] at this
      nlinarith [sq_nonneg (w a - w b)]
  by_cases hk0 : k = 0
  · subst hk0
    have h1neN : (1 : ℕ) ≠ N := by omega
    simp only [↓reduceIte, chainAvg, zero_add, Nat.one_ne_zero, h1neN]
    have hsub1 : Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8) ⊆ W := by
      simpa only [Nat.cast_one] using hsub 1 (by omega)
    have hsq1 := sq_sub_avg_le_avg_sq (A := Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8))
      Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_sm)
      hw.1 (hw2.mono_set hsub1) (w x)
    rw [hV_ball] at hsq1
    have hpt1 : ∀ z ∈ Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8),
        (w x - w z) ^ 2 ≤ L₃ * ((w x - w z) ^ 2 * stableLikeJumpKernel β α ψ κ x z) := by
      intro z hz
      refine hJ_pt x z ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri : x - z =
          -(((N : ℝ)⁻¹) • h) - (z - (x + ((1 : ℝ) / (N : ℝ)) • h)) := by
        rw [one_div]; abel
      rw [htri]
      have ha := norm_sub_le (-(((N : ℝ)⁻¹) • h)) (z - (x + ((1 : ℝ) / (N : ℝ)) • h))
      rw [norm_neg] at ha; linarith
    calc ENNReal.ofReal ((w x - V_sm⁻¹ *
            ∫ z in Metric.ball (x + (((1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8), w z) ^ 2)
        ≤ ENNReal.ofReal (V_sm⁻¹ *
            ∫ z in Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8), (w x - w z) ^ 2) := by
          simpa only [Nat.cast_one] using ENNReal.ofReal_le_ofReal hsq1
      _ = ENNReal.ofReal V_sm⁻¹ * ENNReal.ofReal
            (∫ z in Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8), (w x - w z) ^ 2) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le)
      _ ≤ ENNReal.ofReal V_sm⁻¹ *
            ∫⁻ z in Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8),
              ENNReal.ofReal ((w x - w z) ^ 2) := by
          gcongr
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hw.1
              (hw2.mono_set hsub1) _)
            (ae_of_all _ fun _ ↦ sq_nonneg _)).le
      _ ≤ ENNReal.ofReal V_sm⁻¹ *
            ∫⁻ z in Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8),
              ENNReal.ofReal L₃ * fE x z := by
          have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun z hz ↦
            (ENNReal.ofReal_le_ofReal (hpt1 z hz)).trans_eq (ENNReal.ofReal_mul hL₃.le)
          gcongr
      _ = ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ z in Metric.ball (x + ((1 : ℝ) / (N : ℝ)) • h) (1 / 8), fE x z := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le), show V_sm⁻¹ * L₃ = L₃ / V_sm by ring]
      _ ≤ ENNReal.ofReal (L₃ / V_sm) * ∫⁻ z in W, fE x z := by
          have h := lintegral_mono_set (μ := volume) (f := fun z ↦ fE x z) hsub1; gcongr
  · by_cases hkN : k + 1 = N
    · have hk_neN : k ≠ N := by omega
      simp only [hk0, hkN, hk_neN, hN_pos.ne', ↓reduceIte, chainAvg]
      have hsubk := hsub k (by omega)
      have hsqk := sq_sub_avg_le_avg_sq (A := Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8))
        Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_sm)
        hw.1 (hw2.mono_set hsubk) (w (x + h))
      rw [hV_ball] at hsqk
      have hrev : (V_sm⁻¹ * (∫ z in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), w z) -
          w (x + h)) ^ 2 = (w (x + h) - V_sm⁻¹ *
          ∫ z in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), w z) ^ 2 := by ring
      rw [hrev]
      have hptk : ∀ u ∈ Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
          (w (x + h) - w u) ^ 2 ≤ L₃ * ((w u - w (x + h)) ^ 2 *
            stableLikeJumpKernel β α ψ κ u (x + h)) := by
        intro u hu
        rw [show (w (x + h) - w u) ^ 2 = (w u - w (x + h)) ^ 2 by ring]
        refine hJ_pt u (x + h) ?_
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have hcoeff : (1 : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
          have hN_eq : (N : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkN.symm
          have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
          field_simp [hN_ne]; linarith
        have htri : u - (x + h) =
            (u - (x + ((k : ℝ) / (N : ℝ)) • h)) - ((N : ℝ)⁻¹) • h := by
          rw [← hcoeff, sub_smul, one_smul]; abel
        rw [htri]
        linarith [norm_sub_le (u - (x + ((k : ℝ) / (N : ℝ)) • h)) (((N : ℝ)⁻¹) • h)]
      calc ENNReal.ofReal ((w (x + h) - V_sm⁻¹ *
              ∫ z in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), w z) ^ 2)
          ≤ ENNReal.ofReal (V_sm⁻¹ *
              ∫ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), (w (x + h) - w u) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsqk
        _ = ENNReal.ofReal V_sm⁻¹ * ENNReal.ofReal
              (∫ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), (w (x + h) - w u) ^ 2) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le)
        _ ≤ ENNReal.ofReal V_sm⁻¹ *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ENNReal.ofReal ((w (x + h) - w u) ^ 2) := by
            gcongr
            exact (ofReal_integral_eq_lintegral_ofReal
              (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hw.1
                (hw2.mono_set hsubk) _)
              (ae_of_all _ fun _ ↦ sq_nonneg _)).le
        _ ≤ ENNReal.ofReal V_sm⁻¹ *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ENNReal.ofReal L₃ * fE u (x + h) := by
            have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun u hu ↦
              (ENNReal.ofReal_le_ofReal (hptk u hu)).trans_eq (ENNReal.ofReal_mul hL₃.le)
            gcongr
        _ = ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), fE u (x + h) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le), show V_sm⁻¹ * L₃ = L₃ / V_sm by ring]
        _ ≤ ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in W, fE u (x + h) := by
            have h := lintegral_mono_set (μ := volume) (f := fun u ↦ fE u (x + h)) hsubk; gcongr
    · have hk_neN : k ≠ N := by omega
      simp only [hk0, hkN, hk_neN, ↓reduceIte, chainAvg,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hsub1 := hsub k (by omega)
      have hsub2 := hsub (k + 1) (by omega)
      have hsq := sq_avg_sub_avg_le_double
        (A := Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8))
        (B := Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8))
        Metric.isBounded_ball.measure_lt_top.ne Metric.isBounded_ball.measure_lt_top.ne
        (by rw [hV_ball]; exact hV_sm) (by rw [hV_ball]; exact hV_sm)
        hw.1 (hw2.mono_set hsub1) (hw2.mono_set hsub2)
      rw [hV_ball, hV_ball, ← sq] at hsq
      have hpt_uz : ∀ u ∈ Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
          ∀ z ∈ Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8),
          (w u - w z) ^ 2 ≤ L₃ * ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z) := by
        intro u hu z hz
        refine hJ_pt u z ?_
        rw [Metric.mem_ball, dist_eq_norm] at hu hz
        have hstep : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
          push_cast; ring
        have htri : u - z = (u - (x + ((k : ℝ) / (N : ℝ)) • h)) - ((N : ℝ)⁻¹) • h -
            (z - (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h)) := by
          rw [← hstep, sub_smul]; abel
        rw [htri]
        have ha := norm_sub_le ((u - (x + ((k : ℝ) / (N : ℝ)) • h)) - ((N : ℝ)⁻¹) • h)
          (z - (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h))
        have hb := norm_sub_le (u - (x + ((k : ℝ) / (N : ℝ)) • h)) (((N : ℝ)⁻¹) • h)
        linarith
      have hint_outer := integrableOn_integral_sub_sq
        Metric.isBounded_ball.measure_lt_top.ne Metric.isBounded_ball.measure_lt_top.ne
        hw.1 (hw2.mono_set hsub1) (hw2.mono_set hsub2)
      calc ENNReal.ofReal
            (((V_sm⁻¹ * ∫ z in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8), w z) -
              V_sm⁻¹ *
                ∫ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8), w z) ^ 2)
          ≤ ENNReal.ofReal ((V_sm ^ 2)⁻¹ *
              ∫ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8),
                  (w u - w z) ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal (V_sm ^ 2)⁻¹ * ENNReal.ofReal
              (∫ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8),
                  (w u - w z) ^ 2) := ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
        _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫⁻ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8),
                  ENNReal.ofReal ((w u - w z) ^ 2) := by
            gcongr
            refine (ofReal_integral_eq_lintegral_ofReal hint_outer
              (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).le.trans
              (lintegral_mono fun u ↦ (ofReal_integral_eq_lintegral_ofReal
                (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hw.1
                  (hw2.mono_set hsub2) (w u))
                (ae_of_all _ fun _ ↦ sq_nonneg _)).le)
        _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫⁻ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8),
                  ENNReal.ofReal L₃ * fE u z := by
            have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun u hu ↦
              setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun z hz ↦
                (ENNReal.ofReal_le_ofReal (hpt_uz u hu z hz)).trans_eq (ENNReal.ofReal_mul hL₃.le)
            gcongr
        _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫⁻ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8), fE u z := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
              show (V_sm ^ 2)⁻¹ * L₃ = L₃ / V_sm ^ 2 by ring]
        _ ≤ ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in W, ∫⁻ z in W,
                if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then fE u z else 0 := by
            have h : ∫⁻ u in Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8),
                ∫⁻ z in Metric.ball (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • h) (1 / 8), fE u z ≤
                ∫⁻ u in W, ∫⁻ z in W,
                  if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then fE u z else 0 := by
              refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u _ ↦
                lintegral_mono_set hsub2).trans ?_
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← lintegral_indicator hW]
              refine lintegral_mono fun u ↦ ?_
              by_cases hu : u ∈ Metric.ball (x + ((k : ℝ) / (N : ℝ)) • h) (1 / 8)
              · have huW : u ∈ W := hsub1 hu
                have hdist : dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 := by
                  simpa [Metric.mem_ball] using hu
                simp only [Set.indicator_of_mem hu, Set.indicator_of_mem huW, hdist, ↓reduceIte,
                  le_rfl]
              · simp only [Set.indicator_of_notMem hu, zero_le]
            gcongr

/-- Integrated single-step chain bound over $U \times B(0, s)$. -/
private lemma avg_diff_chain_step_lintegral {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hUW : U ⊆ W) {s : ℝ} (hBall : ∀ x ∈ U, Metric.ball x s ⊆ W)
    (hSeg : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (x + t • h) (1 / 8) ⊆ W)
    {N : ℕ} (hN_ge : 4 * s ≤ (N : ℝ)) (hN_ge_two : 2 ≤ N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) W volume)
    {k : ℕ} (hk_lt : k < N) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
      ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z)
    ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
        ∫⁻ u in W, ∫⁻ z in W, fE u z := by
  intro V_sm fE
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hfE_meas : Measurable (Function.uncurry fE) :=
    measurable_jumpEnergyIntegrand hadm hw.1
  have hstep1 : ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2) ≤
      ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
        (if k = 0 then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ z in W, fE x z
        else if k + 1 = N then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in W, fE u (x + h)
        else ENNReal.ofReal (L₃ / V_sm ^ 2) *
          ∫⁻ u in W, ∫⁻ z in W,
            if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then fE u z else 0) :=
    setLIntegral_mono' hU fun x hx ↦
      setLIntegral_mono' Metric.isOpen_ball.measurableSet fun h hh ↦
        avg_diff_chain_step_pt hadm hκ hW hSeg hN_ge hN_ge_two hw hw2 hk_lt hx hh
  refine hstep1.trans ?_
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const' _ _ Metric.isBounded_ball.measure_lt_top.ne,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmono := lintegral_mono_set (μ := volume) (f := fun x ↦ ∫⁻ z in W, fE x z) hUW
    calc ENNReal.ofReal (L₃ / V_sm) * (∫⁻ x in U, ∫⁻ z in W, fE x z) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)
        = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ x in U, ∫⁻ z in W, fE x z := by ring
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ u in W, ∫⁻ z in W, fE u z := by gcongr
  · by_cases hkN : k + 1 = N
    · simp only [hk0, hkN, ↓reduceIte]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hg_meas : Measurable (fun y ↦ ∫⁻ u in W, fE u y) :=
        (hfE_meas.comp measurable_swap).lintegral_prod_right'
      have hxh_meas : Measurable (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
          ∫⁻ u in W, fE u (x + h)) :=
        hg_meas.comp (measurable_fst.add measurable_snd)
      rw [lintegral_lintegral_swap hxh_meas.aemeasurable]
      have hfE_swap : Measurable (Function.uncurry fun y u ↦ fE u y) :=
        hfE_meas.comp measurable_swap
      calc ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
              ∫⁻ x in U, ∫⁻ u in W, fE u (x + h)
          ≤ ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
                ∫⁻ y in W, ∫⁻ u in W, fE u y := by
            have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun h hh ↦
              setLIntegral_add_right_le hU hW h
                (fun x hx ↦ hBall x hx (Metric.mem_ball.mpr (by
                  rw [dist_eq_norm, add_sub_cancel_left]
                  exact (dist_zero_right h).symm.trans_lt (Metric.mem_ball.mp hh))))
                (fun y ↦ ∫⁻ u in W, fE u y)
            gcongr
        _ = ENNReal.ofReal (L₃ / V_sm) *
              ((∫⁻ u in W, ∫⁻ z in W, fE u z) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)) := by
            rw [lintegral_const, Measure.restrict_apply_univ,
              lintegral_lintegral_swap hfE_swap.aemeasurable]
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ u in W, ∫⁻ z in W, fE u z := by ring
    · simp only [hk0, hkN, ↓reduceIte]
      let ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x h u ↦
        if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then 1 else 0
      have hind_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ ind q.1.1 q.1.2 q.2) :=
        Measurable.ite
          (isOpen_lt (continuous_snd.dist
            ((continuous_fst.comp continuous_fst).add
              ((continuous_snd.comp continuous_fst).const_smul ((k : ℝ) / (N : ℝ)))))
            continuous_const).measurableSet
          measurable_const measurable_const
      have hrewrite : ∀ x h, ∫⁻ u in W, ∫⁻ z in W,
          (if dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 then fE u z else 0) =
          ∫⁻ u in W, ind x h u * ∫⁻ z in W, fE u z := fun x h ↦ lintegral_congr fun u ↦ by
        dsimp only [ind]
        by_cases hd : dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8
        · simp only [hd, ↓reduceIte, one_mul]
        · simp only [hd, ↓reduceIte, zero_mul, lintegral_zero]
      simp_rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hg_meas : Measurable (fun u ↦ ∫⁻ z in W, fE u z) := hfE_meas.lintegral_prod_right'
      rw [lintegral_triple_swap₃ (μ₁ := volume.restrict U)
        (μ₂ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))
        (μ₃ := volume.restrict W) hind_meas hg_meas]
      have hind_bd : ∀ u, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
          ∫⁻ x in U, ind x h u ≤
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal V_sm := fun u ↦ by
        have hinner : ∀ h, ∫⁻ x in U, ind x h u ≤ ENNReal.ofReal V_sm := fun h ↦ by
          refine (setLIntegral_le_lintegral U (fun x ↦ ind x h u)).trans ?_
          have heq : (fun x ↦ ind x h u) =
              Set.indicator (Metric.ball (u - ((k : ℝ) / (N : ℝ)) • h) (1 / 8))
                (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
            ext x
            have hiff : dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8 ↔
                x ∈ Metric.ball (u - ((k : ℝ) / (N : ℝ)) • h) (1 / 8) := by
              rw [Metric.mem_ball, dist_eq_norm, dist_eq_norm, norm_sub_rev]
              rw [show x + ((k : ℝ) / (N : ℝ)) • h - u =
                x - (u - ((k : ℝ) / (N : ℝ)) • h) by abel]
            by_cases hd : dist u (x + ((k : ℝ) / (N : ℝ)) • h) < 1 / 8
            · simp only [ind, hd, ↓reduceIte, Set.indicator_of_mem (hiff.mp hd), Pi.one_apply]
            · simp only [ind, hd, ↓reduceIte,
                Set.indicator_of_notMem (mt hiff.mpr hd)]
          rw [heq, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
            Measure.addHaar_ball_center]
          rw [show V_sm = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))).toReal
            from rfl, ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
        calc ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, ∫⁻ x in U, ind x h u
            ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, ENNReal.ofReal V_sm :=
              setLIntegral_mono' Metric.isOpen_ball.measurableSet fun h _ ↦ hinner h
          _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal V_sm := by
              rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      have hprod_eq : ENNReal.ofReal (L₃ / V_sm ^ 2) * ENNReal.ofReal V_sm =
          ENNReal.ofReal (L₃ / V_sm) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hV_sm.ne']
      calc ENNReal.ofReal (L₃ / V_sm ^ 2) *
            ∫⁻ u in W, (∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
              ∫⁻ x in U, ind x h u) * ∫⁻ z in W, fE u z
          ≤ ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in W, (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) *
                ENNReal.ofReal V_sm) * ∫⁻ z in W, fE u z := by
            gcongr with u; exact hind_bd u
        _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal V_sm *
                ∫⁻ u in W, ∫⁻ z in W, fE u z) := by
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top Metric.isBounded_ball.measure_lt_top.ne ENNReal.ofReal_ne_top)]
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) *
              (ENNReal.ofReal (L₃ / V_sm ^ 2) * ENNReal.ofReal V_sm) *
              ∫⁻ u in W, ∫⁻ z in W, fE u z := by ring
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ u in W, ∫⁻ z in W, fE u z := by rw [hprod_eq]

private lemma measurable_avgDiff_chain {d : ℕ} {N : ℕ} (hN_pos : 0 < N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w) (k : ℕ) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if k = 0 then w q.1 else if k = N then w (q.1 + q.2)
      else V_sm⁻¹ * ∫ z in Metric.ball (q.1 + ((k : ℝ) / (N : ℝ)) • q.2) (1 / 8), w z) := by
  intro V_sm
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; exact hw.comp measurable_fst
  · by_cases hkN : k = N
    · simp only [hkN, hN_pos.ne', ↓reduceIte]; exact hw.comp (measurable_fst.add measurable_snd)
    · simp only [hk0, hkN, ↓reduceIte]
      refine measurable_const.mul ?_
      have hconv : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ z in Metric.ball (q.1 + ((k : ℝ) / (N : ℝ)) • q.2) (1 / 8), w z) =
          fun q ↦ ∫ z,
            (if dist z (q.1 + ((k : ℝ) / (N : ℝ)) • q.2) < 1 / 8 then w z else 0) := by
        ext q; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        by_cases hz : dist z (q.1 + ((k : ℝ) / (N : ℝ)) • q.2) < 1 / 8
        · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
        · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
      rw [hconv]
      have hset : MeasurableSet {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) |
          dist q.2 (q.1.1 + ((k : ℝ) / (N : ℝ)) • q.1.2) < 1 / 8} :=
        (isOpen_lt (continuous_snd.dist
          ((continuous_fst.comp continuous_fst).add
            ((continuous_snd.comp continuous_fst).const_smul ((k : ℝ) / (N : ℝ)))))
          continuous_const).measurableSet
      exact (Measurable.ite hset (hw.comp measurable_snd)
        measurable_const).stronglyMeasurable.integral_prod_right.measurable

/-- Large-radius ($s > 1$, $\beta \neq 0$) averaging-difference lintegral bound. -/
private lemma avg_diff_lintegral_large {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (hβ0 : β ≠ 0) {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    (hW : MeasurableSet W) (hUW : U ⊆ W) {s : ℝ} (hs : 1 < s)
    (hBall : ∀ x ∈ U, Metric.ball x s ⊆ W)
    (hSeg : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (x + t • h) (1 / 8) ⊆ W)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) W volume) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let V_s := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)
    let w_s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V_s⁻¹ * ∫ y in Metric.ball x s, w y
    ∫⁻ x in U, ENNReal.ofReal ((w x - w_s x) ^ 2) ≤
      ENNReal.ofReal ((25 * L₃ / V_sm) * stableLikeScale β α s *
        nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
  intro V_sm V_s w_s
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hs0 : 0 < s := by linarith
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hV_s : 0 < V_s := by
    rw [show V_s = s ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 hs0]
    have := volume_real_unitBall_pos d; positivity
  have hV_ball : ∀ x : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball x s) = V_s := fun x ↦ by
    dsimp only [V_s]; rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  let N : ℕ := Nat.ceil (4 * s)
  have hN_ge : 4 * s ≤ (N : ℝ) := Nat.le_ceil (4 * s)
  have hN_lt : (N : ℝ) < 5 * s := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * s by linarith); linarith
  have hN_pos : 0 < N := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hN_ge_two : 2 ≤ N := by
    have : (4 : ℕ) < N :=
      Nat.cast_lt (α := ℝ).mp (by simpa using (by linarith : (4 : ℝ) < (N : ℝ)))
    omega
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
    ENNReal.ofReal ((w u - w z) ^ 2 * stableLikeJumpKernel β α ψ κ u z)
  have hmeas_term : ∀ k, Measurable (Function.uncurry fun x h ↦
      ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2)) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_avgDiff_chain hN_pos hw.1 k).sub
        (measurable_avgDiff_chain hN_pos hw.1 (k + 1))).pow_const 2)
  have htelescope : ∀ x h, ENNReal.ofReal ((w x - w (x + h)) ^ 2) ≤ ENNReal.ofReal (N : ℝ) *
      ∑ k ∈ Finset.range N,
        ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2) := fun x h ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ∑ k ∈ Finset.range N, (chainAvg N w k x h - chainAvg N w (k + 1) x h) =
        w x - w (x + h) := by
      have h1 := Finset.sum_range_sub' (fun k ↦ chainAvg N w k x h) N
      have h0 : chainAvg N w 0 x h = w x := by simp [chainAvg]
      have hN : chainAvg N w N x h = w (x + h) := by simp [chainAvg, hN_pos.ne']
      rwa [h0, hN] at h1
    rw [← hsum]
    simpa only [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (Finset.range N)
        (fun k ↦ chainAvg N w k x h - chainAvg N w (k + 1) x h)
  have hpt : ∀ x ∈ U, ENNReal.ofReal ((w x - w_s x) ^ 2) ≤ ENNReal.ofReal V_s⁻¹ *
      ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
        ENNReal.ofReal ((w x - w (x + h)) ^ 2) := fun x hx ↦ by
    have hsub := hBall x hx
    have hsq := sq_sub_avg_le_avg_sq (A := Metric.ball x s)
      Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_s)
      hw.1 (hw2.mono_set hsub) (w x)
    rw [hV_ball] at hsq
    calc ENNReal.ofReal ((w x - w_s x) ^ 2)
        ≤ ENNReal.ofReal (V_s⁻¹ * ∫ y in Metric.ball x s, (w x - w y) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal V_s⁻¹ * ENNReal.ofReal (∫ y in Metric.ball x s, (w x - w y) ^ 2) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hV_s.le)
      _ ≤ ENNReal.ofReal V_s⁻¹ * ∫⁻ y in Metric.ball x s, ENNReal.ofReal ((w x - w y) ^ 2) := by
          gcongr
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hw.1 (hw2.mono_set hsub) _)
            (ae_of_all _ fun _ ↦ sq_nonneg _)).le
      _ = ENNReal.ofReal V_s⁻¹ *
            ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
              ENNReal.ofReal ((w x - w (x + h)) ^ 2) := by
          rw [setLIntegral_ball_translate x s (fun y ↦ ENNReal.ofReal ((w x - w y) ^ 2))]
  have hvol_s : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) = ENNReal.ofReal V_s := by
    rw [show V_s = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)).toReal from rfl,
      ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
  have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff W w
  have hs2 := sq_le_stableLikeScale_of_ne_zero hβ0 hadm.alpha_lt_two hs0
  calc ∫⁻ x in U, ENNReal.ofReal ((w x - w_s x) ^ 2)
      ≤ ∫⁻ x in U, ENNReal.ofReal V_s⁻¹ *
          ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ENNReal.ofReal ((w x - w (x + h)) ^ 2) := setLIntegral_mono' hU hpt
    _ = ENNReal.ofReal V_s⁻¹ *
          ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ENNReal.ofReal ((w x - w (x + h)) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal V_s⁻¹ *
          ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ENNReal.ofReal (N : ℝ) * ∑ k ∈ Finset.range N,
              ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2) := by
        gcongr with x h; exact htelescope x h
    _ = ENNReal.ofReal V_s⁻¹ * (ENNReal.ofReal (N : ℝ) * ∑ k ∈ Finset.range N,
          ∫⁻ x in U, ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
            ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 2
        exact lintegral_double_finsetSum₂ (μ₁ := volume.restrict U)
          (μ₂ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))
          (g := fun k x h ↦
            ENNReal.ofReal ((chainAvg N w k x h - chainAvg N w (k + 1) x h) ^ 2)) hmeas_term
    _ ≤ ENNReal.ofReal V_s⁻¹ * (ENNReal.ofReal (N : ℝ) * ∑ _k ∈ Finset.range N,
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) * ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ u in W, ∫⁻ z in W, fE u z)) := by
        gcongr with k hk
        exact avg_diff_chain_step_lintegral hadm hκ hU hW hUW hBall hSeg hN_ge hN_ge_two
          hw hw2 (Finset.mem_range.mp hk)
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (L₃ / V_sm) *
          nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          hvol_s, dirichletForm_eq_lintegral_double hadm hw]
        have hmul : ENNReal.ofReal V_s⁻¹ *
            (ENNReal.ofReal (N : ℝ) * (ENNReal.ofReal (N : ℝ) *
              (ENNReal.ofReal V_s * ENNReal.ofReal (L₃ / V_sm) *
                ENNReal.ofReal (nonlocalEuclideanDirichletForm β α ψ κ W w w)))) =
            ENNReal.ofReal (V_s⁻¹ * ((N : ℝ) * ((N : ℝ) * (V_s * (L₃ / V_sm) *
              nonlocalEuclideanDirichletForm β α ψ κ W w w)))) := by
          rw [← ENNReal.ofReal_mul hV_s.le,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ V_s * (L₃ / V_sm)),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_s.le)]
        rw [hmul]; congr 1; field_simp [hV_s.ne']
    _ ≤ ENNReal.ofReal ((25 * L₃ / V_sm) * stableLikeScale β α s *
          nonlocalEuclideanDirichletForm β α ψ κ W w w) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN2 : (N : ℝ) ^ 2 ≤ 25 * s ^ 2 := by nlinarith
        calc (N : ℝ) ^ 2 * (L₃ / V_sm) * nonlocalEuclideanDirichletForm β α ψ κ W w w
            ≤ (25 * s ^ 2) * (L₃ / V_sm) * nonlocalEuclideanDirichletForm β α ψ κ W w w := by gcongr
          _ = (25 * L₃ / V_sm) * s ^ 2 * nonlocalEuclideanDirichletForm β α ψ κ W w w := by ring
          _ ≤ (25 * L₃ / V_sm) * stableLikeScale β α s *
                nonlocalEuclideanDirichletForm β α ψ κ W w w := by gcongr

/-- **Unified thickening $L^2$-splitting inequality**: for every admissible jump kernel,
there exists $C_1 > 0$ such that for any measurable sets $U \subseteq W$, any $s > 0$ with
$B(x, s) \subseteq W$ for all $x \in U$ (and straight-line $1/8$-tubes inside $W$ when
$\beta \neq 0$ and $s > 1$), and any $w \in \mathcal{F}(W) \cap L^1(W) \cap L^2(W)$,
$$\int_U w^2 \le C_1\,\Phi_{\beta, \alpha}(s)\,\mathcal{E}_W(w, w) +
\frac{2}{V_1 s^d}\left(\int_W |w|\right)^2.$$ -/
theorem exists_thickening_nash_step {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C₁ > 0, ∀ {U W : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet U → MeasurableSet W → U ⊆ W →
      ∀ {s : ℝ}, 0 < s →
        (∀ x ∈ U, Metric.ball x s ⊆ W) →
        (β ≠ 0 → 1 < s → ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (x + t • h) (1 / 8) ⊆ W) →
        ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
          w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W →
          IntegrableOn (fun x ↦ w x ^ 2) W volume →
          IntegrableOn w W volume →
          ∫ x in U, w x ^ 2 ≤
            C₁ * stableLikeScale β α s * nonlocalEuclideanDirichletForm β α ψ κ W w w +
              2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
                (∫ x in W, |w x|) ^ 2 := by
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * V₁ from volume_real_ball_eq d 0 (by norm_num)]; positivity
  have hcombine : ∀ {C_avg : ℝ}, 0 < C_avg →
      ∀ {U W : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet U → MeasurableSet W → U ⊆ W → ∀ {s : ℝ}, 0 < s →
        (∀ x ∈ U, Metric.ball x s ⊆ W) →
        ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
          w ∈ nonlocalEuclideanDirichletDomain β α ψ κ W →
          IntegrableOn (fun x ↦ w x ^ 2) W volume → IntegrableOn w W volume →
          (∫⁻ x in U, ENNReal.ofReal ((w x -
            (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
              ∫ y in Metric.ball x s, w y) ^ 2) ≤
            ENNReal.ofReal (C_avg * stableLikeScale β α s *
              nonlocalEuclideanDirichletForm β α ψ κ W w w)) →
          ∫ x in U, w x ^ 2 ≤
            (2 * C_avg) * stableLikeScale β α s * nonlocalEuclideanDirichletForm β α ψ κ W w w +
              2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
                (∫ x in W, |w x|) ^ 2 := by
    intro C_avg hC U W hU hW hUW s hs hBall w hw hw2 hw1 hdiff
    let V_s := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s)
    let w_s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V_s⁻¹ * ∫ y in Metric.ball x s, w y
    have hV_s : 0 < V_s := by
      rw [show V_s = s ^ d * V₁ from volume_real_ball_eq d 0 hs]; positivity
    have hmeas_ws : Measurable w_s := measurable_ball_avg hw.1 s
    have hmeas_diff : Measurable (fun x ↦ ENNReal.ofReal ((w x - w_s x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hw.1.sub hmeas_ws).pow_const 2)
    have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff W w
    have hsc_nn := stableLikeScale_nonneg β α s
    have hpt : ∀ x, ENNReal.ofReal (w x ^ 2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((w x - w_s x) ^ 2) +
          ENNReal.ofReal 2 * ENNReal.ofReal (w_s x ^ 2) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w x - 2 * w_s x)])
    have havg := ball_avg_sq_lintegral_le hU hW hs hBall hw.1 hw1
    have hle : ENNReal.ofReal (∫ x in U, w x ^ 2) ≤
        ENNReal.ofReal ((2 * C_avg) * stableLikeScale β α s *
            nonlocalEuclideanDirichletForm β α ψ κ W w w +
          2 * V_s⁻¹ * (∫ x in W, |w x|) ^ 2) := by
      calc ENNReal.ofReal (∫ x in U, w x ^ 2)
          = ∫⁻ x in U, ENNReal.ofReal (w x ^ 2) :=
            ofReal_integral_eq_lintegral_ofReal (hw2.mono_set hUW)
              (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ ≤ ∫⁻ x in U, (ENNReal.ofReal 2 * ENNReal.ofReal ((w x - w_s x) ^ 2) +
              ENNReal.ofReal 2 * ENNReal.ofReal (w_s x ^ 2)) :=
            lintegral_mono hpt
        _ = (ENNReal.ofReal 2 * ∫⁻ x in U, ENNReal.ofReal ((w x - w_s x) ^ 2)) +
              ENNReal.ofReal 2 * ∫⁻ x in U, ENNReal.ofReal (w_s x ^ 2) := by
            rw [lintegral_add_left
                (show Measurable (fun x ↦ ENNReal.ofReal 2 * ENNReal.ofReal ((w x - w_s x) ^ 2))
                  from measurable_const.mul hmeas_diff)
                (fun x ↦ ENNReal.ofReal 2 * ENNReal.ofReal (w_s x ^ 2)),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C_avg * stableLikeScale β α s *
                nonlocalEuclideanDirichletForm β α ψ κ W w w) +
              ENNReal.ofReal 2 * ENNReal.ofReal (V_s⁻¹ * (∫ x in W, |w x|) ^ 2) := by
            gcongr
        _ = ENNReal.ofReal ((2 * C_avg) * stableLikeScale β α s *
                nonlocalEuclideanDirichletForm β α ψ κ W w w +
              2 * V_s⁻¹ * (∫ x in W, |w x|) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  by_cases hβ0 : β = 0
  · subst hβ0
    obtain ⟨c₀, hc₀, hlow⟩ := exists_stableLikeJumpKernel_global_lower_zero hadm
    refine ⟨2 * (c₀ * V₁)⁻¹, by positivity,
      fun {U W} hU hW hUW {s} hs hBall _ {w} hw hw2 hw1 ↦
        hcombine (show 0 < (c₀ * V₁)⁻¹ by positivity) hU hW hUW hs hBall hw hw2 hw1 ?_⟩
    have hsc : stableLikeScale 0 α s = s ^ α := by
      simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hs]
    rw [hsc]
    exact avg_diff_lintegral_direct hadm hc₀ hU hUW hs hBall
      (fun x _ y _ hxy ↦ hlow x y hxy) hw hw2
  · obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
    have hL₃ : 0 < L₃ := hκ.L₃_pos
    let C_sm := (L₃⁻¹ * V₁)⁻¹
    let C_lg := 25 * L₃ / V_sm
    refine ⟨2 * max C_sm C_lg, by positivity,
      fun {U W} hU hW hUW {s} hs hBall hSeg {w} hw hw2 hw1 ↦
        hcombine (show 0 < max C_sm C_lg from lt_of_lt_of_le (by positivity) (le_max_left _ _))
          hU hW hUW hs hBall hw hw2 hw1 ?_⟩
    have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff W w
    have hsc_nn := stableLikeScale_nonneg β α s
    by_cases hs1 : s ≤ 1
    · have hsc : stableLikeScale β α s = s ^ α := by
        simp [stableLikeScale_def, not_le.mpr hs, hs1]
      have hlow : ∀ x ∈ U, ∀ y ∈ Metric.ball x s, x ≠ y →
          L₃⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y := by
        intro x _ y hy hxy
        have hlt : ‖x - y‖ < s := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        exact stableLikeJumpKernel_ge_of_dist_le_one hadm.hasTemperingProfile hκ
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hlt.le.trans hs1)
      refine (avg_diff_lintegral_direct hadm (inv_pos.mpr hL₃) hU hUW hs hBall hlow hw hw2).trans
        ?_
      rw [← hsc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_sm C_lg) hsc_nn) hE_nn)
    · push Not at hs1
      refine (avg_diff_lintegral_large hadm hκ hβ0 hU hW hUW hs1 hBall
        (hSeg hβ0 hs1) hw hw2).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_sm C_lg) hsc_nn) hE_nn)

end AveragingNashStep

/-! ### 3. Local Ball Nash and Global Small-Time Nash Inequalities -/

section NashInequalities

/-- **Scale-invariant local ball Nash inequality**: with $\delta = \alpha / 2 \in (0, 1)$
(so $d > \delta$ in every dimension $d \ge 1$), there exists $C_N > 0$ such that for every ball
$B(x_0, r)$ ($r > 0$) and every $w \in \mathcal{F}(B(x_0, 2r)) \cap L^2(B(x_0, 2r))$ vanishing
outside $B(x_0, r)$,
$$\left(\int_{B(x_0, r)} w^2\right)^{1 + \delta / d} \le C_N\,r^{-\delta}\,
\bigl(\Phi_{\beta, \alpha}(r)\,\mathcal{E}_{B(x_0, 2r)}(w, w) + \int_{B(x_0, r)} w^2\bigr)\,
\left(\int_{B(x_0, r)} |w|\right)^{2 \delta / d}.$$ -/
theorem exists_ball_nash {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_N > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)) →
        IntegrableOn (fun x ↦ w x ^ 2) (Metric.ball x₀ (2 * r)) volume →
        (∀ x, x ∉ Metric.ball x₀ r → w x = 0) →
        (∫ x in Metric.ball x₀ r, w x ^ 2) ^ (1 + (α / 2) / (d : ℝ)) ≤
          C_N * r ^ (-(α / 2)) *
            (stableLikeScale β α r *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w +
              ∫ x in Metric.ball x₀ r, w x ^ 2) *
            (∫ x in Metric.ball x₀ r, |w x|) ^ (2 * (α / 2) / (d : ℝ)) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    have := hadm.nontrivial_space
    subst h
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  let δ : ℝ := α / 2
  have hδ : 0 < δ := half_pos hα₀
  have hδ_le_α : δ ≤ α := by dsimp only [δ]; linarith
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  obtain ⟨C₁, hC₁, hstep⟩ := exists_thickening_nash_step hadm
  let K₀ : ℝ := ((2 : ℝ) ^ (-δ) + (2 : ℝ) ^ d) ^ (1 + δ / (d : ℝ)) *
    max C₁ 2 * (2 / V₁) ^ (δ / (d : ℝ))
  refine ⟨K₀, by positivity, fun x₀ {r} hr {w} hw hw2 hsupp ↦ ?_⟩
  let A : ℝ := ∫ x in Metric.ball x₀ r, w x ^ 2
  let B₁ : ℝ := ∫ x in Metric.ball x₀ r, |w x|
  let E : ℝ := nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB₁_nn : 0 ≤ B₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hE_nn : 0 ≤ E := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff _ _
  have hsc_nn : 0 ≤ stableLikeScale β α r := stableLikeScale_nonneg β α r
  by_cases hA0 : A = 0
  · rw [show ∫ x in Metric.ball x₀ r, w x ^ 2 = A from rfl, hA0,
      Real.zero_rpow (by positivity)]
    positivity
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hsub_ball : Metric.ball x₀ r ⊆ Metric.ball x₀ (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hw1_2r : IntegrableOn w (Metric.ball x₀ (2 * r)) volume :=
    integrableOn_of_sq_integrableOn Metric.isBounded_ball.measure_lt_top.ne hw.1 hw2
  have hB₁_eq : ∫ x in Metric.ball x₀ (2 * r), |w x| = B₁ := by
    dsimp only [B₁]
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball x₀ r
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub_ball hx)]
    · by_cases hx2 : x ∈ Metric.ball x₀ (2 * r)
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hx2, hsupp x hx, abs_zero]
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx2]
  have hB₁_pos : 0 < B₁ := by
    by_contra hle
    push Not at hle
    have hB0 : B₁ = 0 := le_antisymm hle hB₁_nn
    have hae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), |w x| = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
        (hw1_2r.mono_set hsub_ball).norm).mp hB0
    have hA_zero : A = 0 := integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
      simp [abs_eq_zero.mp hx])
    exact hA0 hA_zero
  have hB_sq_le : B₁ ^ 2 ≤ volume.real (Metric.ball x₀ r) * A := by
    have hV_r : 0 < volume.real (Metric.ball x₀ r) := by
      rw [volume_real_ball_eq d x₀ hr]; positivity
    have hsq := sq_sub_avg_le_avg_sq (A := Metric.ball x₀ r)
      Metric.isBounded_ball.measure_lt_top.ne hV_r
      (show Measurable (fun x ↦ |w x|) from continuous_abs.measurable.comp hw.1)
      (by simpa [sq_abs] using hw2.mono_set hsub_ball) 0
    simp_rw [zero_sub, neg_sq, sq_abs] at hsq
    have hmul : (volume.real (Metric.ball x₀ r))⁻¹ ^ 2 * B₁ ^ 2 ≤
        (volume.real (Metric.ball x₀ r))⁻¹ * A := by
      simpa only [mul_pow, B₁, A] using hsq
    have := mul_le_mul_of_nonneg_left hmul (sq_nonneg (volume.real (Metric.ball x₀ r)))
    calc B₁ ^ 2 = volume.real (Metric.ball x₀ r) ^ 2 *
            ((volume.real (Metric.ball x₀ r))⁻¹ ^ 2 * B₁ ^ 2) := by field_simp [hV_r.ne']
      _ ≤ volume.real (Metric.ball x₀ r) ^ 2 *
            ((volume.real (Metric.ball x₀ r))⁻¹ * A) := this
      _ = volume.real (Metric.ball x₀ r) * A := by field_simp [hV_r.ne']
  let X : ℝ := C₁ * stableLikeScale β α r * E
  let Y : ℝ := 2 * (V₁ * r ^ d)⁻¹ * B₁ ^ 2
  have hX_nn : 0 ≤ X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hY_le_2A : Y ≤ 2 * A := by
    have hVr : volume.real (Metric.ball x₀ r) = V₁ * r ^ d := by
      rw [volume_real_ball_eq d x₀ hr]; ring
    rw [hVr] at hB_sq_le
    calc Y = 2 * (V₁ * r ^ d)⁻¹ * B₁ ^ 2 := rfl
      _ ≤ 2 * (V₁ * r ^ d)⁻¹ * (V₁ * r ^ d * A) := by gcongr
      _ = 2 * A := by field_simp [(by positivity : V₁ * r ^ d ≠ 0)]
  let lam : ℝ := (1 / 2 : ℝ) * (Y / (X + Y)) ^ (1 / ((d : ℝ) + δ))
  have hratio_pos : 0 < Y / (X + Y) := div_pos hY_pos (by linarith)
  have hratio_le1 : Y / (X + Y) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_half : lam ≤ 1 / 2 := by
    have : (Y / (X + Y)) ^ (1 / ((d : ℝ) + δ)) ≤ 1 :=
      Real.rpow_le_one hratio_pos.le hratio_le1 (by positivity)
    dsimp only [lam]; linarith
  let s : ℝ := lam * r
  have hs_pos : 0 < s := mul_pos hlam_pos hr
  have hs_le : s ≤ r / 2 := by dsimp only [s]; nlinarith
  have hBall_s : ∀ x ∈ Metric.ball x₀ r, Metric.ball x s ⊆ Metric.ball x₀ (2 * r) := by
    intro x hx z hz
    rw [Metric.mem_ball, dist_eq_norm] at hx hz ⊢
    have htri : z - x₀ = (z - x) + (x - x₀) := by abel
    rw [htri]; linarith [norm_add_le (z - x) (x - x₀)]
  have hSeg_s : β ≠ 0 → 1 < s → ∀ x ∈ Metric.ball x₀ r,
      ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball (x + t • h) (1 / 8) ⊆ Metric.ball x₀ (2 * r) := by
    intro _ hs1 x hx h hh t ht z hz
    rw [Metric.mem_ball, dist_eq_norm] at hx hh hz ⊢
    simp only [sub_zero] at hh
    have htri : z - x₀ = (z - (x + t • h)) + (x - x₀) + t • h := by abel
    rw [htri]
    have h1 := norm_add_le ((z - (x + t • h)) + (x - x₀)) (t • h)
    have h2 := norm_add_le (z - (x + t • h)) (x - x₀)
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
    have h3 : t * ‖h‖ ≤ s := by nlinarith [ht.2, norm_nonneg h]
    linarith
  have hstep_s := hstep Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
    hsub_ball hs_pos hBall_s hSeg_s hw hw2 hw1_2r
  rw [hB₁_eq] at hstep_s
  have hsc_div : stableLikeScale β α s ≤ lam ^ δ * stableLikeScale β α r := by
    have h1 := stableLikeScale_div_le_rpow β hα₀ hα₂ hs_pos (show s ≤ r by linarith)
    rw [show s / r = lam by dsimp only [s]; field_simp [hr.ne'],
      div_le_iff₀ (stableLikeScale_pos β α hr)] at h1
    have h2 : lam ^ α ≤ lam ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hlam_pos (by linarith) hδ_le_α
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hsc_nn)
  have hvol_s : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) =
      lam ^ d * (V₁ * r ^ d) := by
    rw [volume_real_ball_eq d 0 hs_pos, show s ^ d = lam ^ d * r ^ d from mul_pow lam r d]
    dsimp only [V₁]; ring
  have hA_le_lam : A ≤ lam ^ δ * X + lam ^ (-(d : ℝ)) * Y := by
    have hterm1 : C₁ * stableLikeScale β α s * E ≤ lam ^ δ * X := by
      calc C₁ * stableLikeScale β α s * E
          ≤ C₁ * (lam ^ δ * stableLikeScale β α r) * E := by gcongr
        _ = lam ^ δ * X := by dsimp only [X]; ring
    have hterm2 : 2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
        B₁ ^ 2 = lam ^ (-(d : ℝ)) * Y := by
      rw [hvol_s, Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [Y]; field_simp [(pow_pos hlam_pos d).ne', (by positivity : V₁ * r ^ d ≠ 0)]
    dsimp only [A]; linarith
  have hlam_pow_δ : lam ^ δ = (2 : ℝ) ^ (-δ) * (Y / (X + Y)) ^ (δ / ((d : ℝ) + δ)) := by
    dsimp only [lam]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hratio_pos.le,
      show (1 / ((d : ℝ) + δ)) * δ = δ / ((d : ℝ) + δ) by ring,
      one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hlam_pow_negd : lam ^ (-(d : ℝ)) =
      (2 : ℝ) ^ d * (Y / (X + Y)) ^ (-(d : ℝ) / ((d : ℝ) + δ)) := by
    dsimp only [lam]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hratio_pos.le,
      show (1 / ((d : ℝ) + δ)) * (-(d : ℝ)) = -(d : ℝ) / ((d : ℝ) + δ) by ring,
      one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
      Real.rpow_natCast]
  have hsum_exp : (d : ℝ) / ((d : ℝ) + δ) + δ / ((d : ℝ) + δ) = 1 := by
    field_simp [(by positivity : (d : ℝ) + δ ≠ 0)]
  have hA_geom : A ≤ ((2 : ℝ) ^ (-δ) + (2 : ℝ) ^ d) *
      (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) * Y ^ (δ / ((d : ℝ) + δ)) := by
    have ht1 : lam ^ δ * X ≤ (2 : ℝ) ^ (-δ) *
        (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) * Y ^ (δ / ((d : ℝ) + δ)) := by
      rw [hlam_pow_δ, Real.div_rpow hY_pos.le (by linarith)]
      have hX_le : X ≤ X + Y := by linarith
      have hpow_eq : (X + Y) ^ (-(δ / ((d : ℝ) + δ))) * (X + Y) =
          (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (X + Y)]
        rw [← Real.rpow_add (by linarith : 0 < X + Y)]
        congr 1; field_simp [(by positivity : (d : ℝ) + δ ≠ 0)]; ring
      calc (2 : ℝ) ^ (-δ) * (Y ^ (δ / ((d : ℝ) + δ)) / (X + Y) ^ (δ / ((d : ℝ) + δ))) * X
          ≤ (2 : ℝ) ^ (-δ) * (Y ^ (δ / ((d : ℝ) + δ)) / (X + Y) ^ (δ / ((d : ℝ) + δ))) *
              (X + Y) := by gcongr
        _ = (2 : ℝ) ^ (-δ) * ((X + Y) ^ (-(δ / ((d : ℝ) + δ))) * (X + Y)) *
              Y ^ (δ / ((d : ℝ) + δ)) := by
            rw [Real.rpow_neg (by linarith : 0 ≤ X + Y)]; ring
        _ = (2 : ℝ) ^ (-δ) * (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) *
              Y ^ (δ / ((d : ℝ) + δ)) := by rw [hpow_eq]
    have ht2 : lam ^ (-(d : ℝ)) * Y = (2 : ℝ) ^ d *
        (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) * Y ^ (δ / ((d : ℝ) + δ)) := by
      rw [hlam_pow_negd, show -(d : ℝ) / ((d : ℝ) + δ) = -((d : ℝ) / ((d : ℝ) + δ)) by ring,
        Real.rpow_neg hratio_pos.le, Real.div_rpow hY_pos.le (by linarith), inv_div]
      have hY_eq : Y ^ (-((d : ℝ) / ((d : ℝ) + δ))) * Y = Y ^ (δ / ((d : ℝ) + δ)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one Y]
        rw [← Real.rpow_add hY_pos]
        congr 1; field_simp [(by positivity : (d : ℝ) + δ ≠ 0)]; ring
      calc (2 : ℝ) ^ d * ((X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) /
            Y ^ ((d : ℝ) / ((d : ℝ) + δ))) * Y
          = (2 : ℝ) ^ d * (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) *
              (Y ^ (-((d : ℝ) / ((d : ℝ) + δ))) * Y) := by
            rw [Real.rpow_neg hY_pos.le]; ring
        _ = (2 : ℝ) ^ d * (X + Y) ^ ((d : ℝ) / ((d : ℝ) + δ)) *
              Y ^ (δ / ((d : ℝ) + δ)) := by rw [hY_eq]
    linarith
  have hexp_eq : 1 + δ / (d : ℝ) = ((d : ℝ) + δ) / (d : ℝ) := by field_simp [hd_pos.ne']
  have hA_pow := Real.rpow_le_rpow hA_nn hA_geom (by positivity : 0 ≤ 1 + δ / (d : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by linarith : 0 ≤ X + Y),
    ← Real.rpow_mul hY_pos.le,
    show (d : ℝ) / ((d : ℝ) + δ) * (1 + δ / (d : ℝ)) = 1 by
      rw [hexp_eq]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + δ ≠ 0)],
    show δ / ((d : ℝ) + δ) * (1 + δ / (d : ℝ)) = δ / (d : ℝ) by
      rw [hexp_eq]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + δ ≠ 0)],
    Real.rpow_one] at hA_pow
  have hXY_le : X + Y ≤ max C₁ 2 * (stableLikeScale β α r * E + A) := by
    have hX_le : X ≤ max C₁ 2 * (stableLikeScale β α r * E) := by
      dsimp only [X]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left C₁ 2) (by
      positivity)
    have hY_le : Y ≤ max C₁ 2 * A :=
      hY_le_2A.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ 2) hA_nn)
    linarith
  have hY_pow : Y ^ (δ / (d : ℝ)) =
    (2 / V₁) ^ (δ / (d : ℝ)) * r ^ (-δ) * B₁ ^ (2 * δ / (d : ℝ)) := by
    have hY_rw : Y = (2 / V₁) * (r ^ (-(d : ℝ)) * B₁ ^ (2 : ℝ)) := by
      dsimp only [Y]; rw [Real.rpow_neg hr.le, Real.rpow_natCast, Real.rpow_two]
      field_simp [hV₁.ne', (pow_pos hr d).ne']
    rw [hY_rw, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hB₁_nn,
      show -(d : ℝ) * (δ / (d : ℝ)) = -δ by field_simp [hd_pos.ne'],
      show (2 : ℝ) * (δ / (d : ℝ)) = 2 * δ / (d : ℝ) by ring, mul_assoc]
  calc A ^ (1 + δ / (d : ℝ))
      ≤ ((2 : ℝ) ^ (-δ) + (2 : ℝ) ^ d) ^ (1 + δ / (d : ℝ)) * (X + Y) * Y ^ (δ / (d : ℝ)) := hA_pow
    _ ≤ ((2 : ℝ) ^ (-δ) + (2 : ℝ) ^ d) ^ (1 + δ / (d : ℝ)) *
          (max C₁ 2 * (stableLikeScale β α r * E + A)) * Y ^ (δ / (d : ℝ)) := by gcongr
    _ = K₀ * r ^ (-δ) * (stableLikeScale β α r * E + A) * B₁ ^ (2 * δ / (d : ℝ)) := by
        rw [hY_pow]; dsimp only [K₀]; ring

/-- **Global small-time Nash inequality on $\mathbb{R}^d$**: matching
`SatisfiesNashInequality` with spectral dimension $\nu = 2 d / \alpha$ and damped Dirichlet form
$\mathcal{E}_1(w, w) = \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, w) + \int_{\mathbb{R}^d} w^2$. -/
theorem exists_univ_smallTime_nash {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_N > 0, SatisfiesNashInequality volume
      (fun u v ↦ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v +
        ∫ x, u x * v x)
      {w : EuclideanSpace ℝ (Fin d) → ℝ |
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
        Integrable (fun x ↦ w x ^ 2) volume ∧ Integrable w volume}
      (2 * (d : ℝ) / α) C_N := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    have := hadm.nontrivial_space
    subst h
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hα₀ := hadm.alpha_pos
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  obtain ⟨C₁, hC₁, hstep⟩ := exists_thickening_nash_step hadm
  let C_N : ℝ := max ((2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁)) ((2 : ℝ) ^ (α / (d : ℝ))) *
    (2 / V₁) ^ (α / (d : ℝ))
  refine ⟨C_N, by positivity, fun w hw ↦ ?_⟩
  rcases hw with ⟨hwD, hw2, hw1⟩
  have h2ν : 2 / (2 * (d : ℝ) / α) = α / (d : ℝ) := by field_simp [hd_pos.ne', hα₀.ne']
  have h4ν : 4 / (2 * (d : ℝ) / α) = 2 * α / (d : ℝ) := by field_simp [hd_pos.ne', hα₀.ne']; ring
  rw [h2ν, h4ν]
  let A : ℝ := ∫ x, w x ^ 2
  let B₁ : ℝ := ∫ x, |w x|
  let E : ℝ := nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB₁_nn : 0 ≤ B₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hE_nn : 0 ≤ E := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff _ _
  have hsq_eq : (∫ x, w x * w x) = A := by simp_rw [← sq]; rfl
  dsimp only
  rw [hsq_eq]
  by_cases hA0 : A = 0
  · rw [show ∫ x, w x ^ 2 = A from rfl, hA0, Real.zero_rpow (by positivity)]
    positivity
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hB₁_pos : 0 < B₁ := by
    by_contra hle; push Not at hle
    have hB0 : B₁ = 0 := le_antisymm hle hB₁_nn
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hw1.norm).mp hB0
    exact hA0 (integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [abs_eq_zero.mp hx]))
  let X : ℝ := C₁ * E
  let Y : ℝ := (2 / V₁) * B₁ ^ 2
  have hX_nn : 0 ≤ X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hA_s : ∀ s, 0 < s → s ≤ 1 → A ≤ s ^ α * X + s ^ (-(d : ℝ)) * Y := fun s hs hs1 ↦ by
    have hst := hstep MeasurableSet.univ MeasurableSet.univ subset_rfl hs
      (fun _ _ ↦ subset_univ _) (fun _ _ _ _ _ _ _ _ ↦ subset_univ _) hwD
      (by simpa [IntegrableOn] using hw2) (by simpa [IntegrableOn] using hw1)
    simp only [Measure.restrict_univ] at hst
    have hsc : stableLikeScale β α s = s ^ α := by
      simp [stableLikeScale_def, not_le.mpr hs, hs1]
    have hVs : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) = s ^ d * V₁ :=
      volume_real_ball_eq d 0 hs
    rw [hsc, hVs] at hst
    refine hst.trans_eq ?_
    rw [Real.rpow_neg hs.le, Real.rpow_natCast]
    dsimp only [X, Y, E, B₁]; field_simp [hV₁.ne', (pow_pos hs d).ne']
  have hY_pow : Y ^ (α / (d : ℝ)) = (2 / V₁) ^ (α / (d : ℝ)) * B₁ ^ (2 * α / (d : ℝ)) := by
    dsimp only [Y]
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_two,
      ← Real.rpow_mul hB₁_nn, show (2 : ℝ) * (α / (d : ℝ)) = 2 * α / (d : ℝ) by ring]
  by_cases hYX : Y ≤ X
  · have hX_pos : 0 < X := hY_pos.trans_le hYX
    let s : ℝ := (Y / X) ^ (1 / ((d : ℝ) + α))
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := Real.rpow_le_one (div_nonneg hY_pos.le hX_pos.le)
      ((div_le_one hX_pos).mpr hYX) (by positivity)
    have hAs := hA_s s hs_pos hs_le1
    have ht1 : s ^ α * X = X ^ ((d : ℝ) / ((d : ℝ) + α)) * Y ^ (α / ((d : ℝ) + α)) := by
      dsimp only [s]
      rw [← Real.rpow_mul (div_nonneg hY_pos.le hX_pos.le),
        show 1 / ((d : ℝ) + α) * α = α / ((d : ℝ) + α) by ring,
        Real.div_rpow hY_pos.le hX_pos.le]
      have hXeq : X ^ (-(α / ((d : ℝ) + α))) * X = X ^ ((d : ℝ) / ((d : ℝ) + α)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX_pos]
        congr 1; field_simp [(by positivity : (d : ℝ) + α ≠ 0)]; ring
      rw [← hXeq, Real.rpow_neg hX_pos.le]; ring
    have ht2 : s ^ (-(d : ℝ)) * Y =
        X ^ ((d : ℝ) / ((d : ℝ) + α)) * Y ^ (α / ((d : ℝ) + α)) := by
      dsimp only [s]
      rw [← Real.rpow_mul (div_nonneg hY_pos.le hX_pos.le),
        show 1 / ((d : ℝ) + α) * (-(d : ℝ)) = -((d : ℝ) / ((d : ℝ) + α)) by ring,
        Real.rpow_neg (div_nonneg hY_pos.le hX_pos.le), Real.div_rpow hY_pos.le hX_pos.le, inv_div]
      have hYeq : Y ^ (-((d : ℝ) / ((d : ℝ) + α))) * Y = Y ^ (α / ((d : ℝ) + α)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one Y]
        rw [← Real.rpow_add hY_pos]
        congr 1; field_simp [(by positivity : (d : ℝ) + α ≠ 0)]; ring
      rw [← hYeq, Real.rpow_neg hY_pos.le]; ring
    have hA2 : A ≤ 2 * (X ^ ((d : ℝ) / ((d : ℝ) + α)) * Y ^ (α / ((d : ℝ) + α))) := by linarith
    have hpow := Real.rpow_le_rpow hA_nn hA2 (by positivity : 0 ≤ 1 + α / (d : ℝ))
    have hexp : 1 + α / (d : ℝ) = ((d : ℝ) + α) / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hX_pos.le, ← Real.rpow_mul hY_pos.le,
      show (d : ℝ) / ((d : ℝ) + α) * (1 + α / (d : ℝ)) = 1 by
        rw [hexp]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + α ≠ 0)],
      show α / ((d : ℝ) + α) * (1 + α / (d : ℝ)) = α / (d : ℝ) by
        rw [hexp]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + α ≠ 0)],
      Real.rpow_one, hY_pow] at hpow
    calc A ^ (1 + α / (d : ℝ))
        ≤ (2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁) * ((1 / 2 : ℝ) * E) *
            ((2 / V₁) ^ (α / (d : ℝ)) * B₁ ^ (2 * α / (d : ℝ))) := by
          refine hpow.trans_eq ?_; dsimp only [X]; ring
      _ ≤ (2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁) * ((1 / 2 : ℝ) * E + A) *
            ((2 / V₁) ^ (α / (d : ℝ)) * B₁ ^ (2 * α / (d : ℝ))) := by gcongr; linarith
      _ ≤ C_N * ((1 / 2 : ℝ) * E + A) * B₁ ^ (2 * α / (d : ℝ)) := by
          have hle := le_max_left ((2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁))
            ((2 : ℝ) ^ (α / (d : ℝ)))
          dsimp only [C_N]
          calc (2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁) * ((1 / 2 : ℝ) * E + A) *
                ((2 / V₁) ^ (α / (d : ℝ)) * B₁ ^ (2 * α / (d : ℝ)))
              = ((2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁)) * (2 / V₁) ^ (α / (d : ℝ)) *
                  ((1 / 2 : ℝ) * E + A) * B₁ ^ (2 * α / (d : ℝ)) := by ring
            _ ≤ max ((2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁)) ((2 : ℝ) ^ (α / (d : ℝ))) *
                  (2 / V₁) ^ (α / (d : ℝ)) * ((1 / 2 : ℝ) * E + A) * B₁ ^ (2 * α / (d : ℝ)) := by
                gcongr
  · push Not at hYX
    have hA1 := hA_s 1 zero_lt_one le_rfl
    simp only [Real.one_rpow, one_mul] at hA1
    have hA_le_2Y : A ≤ 2 * Y := by linarith
    have hApow : A ^ (α / (d : ℝ)) ≤ (2 * Y) ^ (α / (d : ℝ)) :=
      Real.rpow_le_rpow hA_nn hA_le_2Y (by positivity)
    calc A ^ (1 + α / (d : ℝ))
        = A * A ^ (α / (d : ℝ)) := by rw [Real.rpow_add hA_pos, Real.rpow_one]
      _ ≤ A * (2 * Y) ^ (α / (d : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (α / (d : ℝ)) * (2 / V₁) ^ (α / (d : ℝ)) * A * B₁ ^ (2 * α / (d : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hY_pos.le, hY_pow]; ring
      _ ≤ (2 : ℝ) ^ (α / (d : ℝ)) * (2 / V₁) ^ (α / (d : ℝ)) *
            ((1 / 2 : ℝ) * E + A) * B₁ ^ (2 * α / (d : ℝ)) := by gcongr; linarith
      _ ≤ C_N * ((1 / 2 : ℝ) * E + A) * B₁ ^ (2 * α / (d : ℝ)) := by
          have hle := le_max_right ((2 : ℝ) ^ (1 + α / (d : ℝ)) * (2 * C₁))
            ((2 : ℝ) ^ (α / (d : ℝ)))
          dsimp only [C_N]; gcongr

end NashInequalities


end ProbabilityTheory
