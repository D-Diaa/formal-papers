module

public import PaperLib.NumericalAnalysis.BoundaryElement.SpaceTimePoly

/-!
# Space-Time Boundary Element Discrete Inverse Inequalities and Sharpness

Analytic infrastructure proving the spatial `H^{1/2}` and temporal `H^{1/4}` Slobodeckij
bounds for cellwise tent-bubble test functions, the scale-free and fixed-horizon discrete
`L^2`--`H^{-1/2, -1/4}` inverse inequalities on shape-regular surface triangulations, and the
rescaled unit-cube sharpness counterexample demonstrating necessity of the `+ 1` term (or a finite
time-horizon bound).

## Main declarations

* **Discrete `L^2`--`H^{-1/2, -1/4}` inverse inequalities**:
  `BoundaryElement.exists_spaceTime_inverse_inequality_scaleFree`,
  `BoundaryElement.exists_spaceTime_inverse_inequality_fixedHorizon`.
* **Rescaled unit-cube sharpness**:
  `BoundaryElement.scaledUnitCubeSurfaceTriangulation`,
  `BoundaryElement.meshWidth_scaledUnitCubeSurfaceTriangulation`,
  `BoundaryElement.surfaceMeasure_real_univ_scaledUnitCubeSurfaceTriangulation`,
  `BoundaryElement.not_exists_uniform_spaceTime_inverse_without_horizon`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Polynomial

namespace BoundaryElement

/-! ### 1. Spatial `H^{1/2}` Slobodeckij Estimate for Tent-Bubble Test Functions -/

section SpatialSlobodeckij

private lemma sum_erase_swap {α : Type*} [Fintype α] [DecidableEq α] (G : α → α → ℝ≥0∞) :
    (∑ a : α, ∑ b ∈ Finset.univ.erase a, G b a) = ∑ a : α, ∑ b ∈ Finset.univ.erase a, G a b := by
  have h1 (a : α) : ∑ b ∈ Finset.univ.erase a, G b a = ∑ b : α, if b ≠ a then G b a else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext b; simp [Finset.mem_erase]
  have h2 (a : α) : ∑ b ∈ Finset.univ.erase a, G a b = ∑ b : α, if b ≠ a then G a b else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext b; simp [Finset.mem_erase]
  simp_rw [h1, h2]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    by_cases h : a = b <;> simp [h, ne_comm]

private lemma sum_erase_lintegral_sub_sq_div_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ a, SFinite (μ a)] {f : α → ℝ}
    (hf : Measurable fun x ↦ ENNReal.ofReal (f x ^ 2)) {K : α → α → ℝ}
    (hK : Measurable fun p : α × α ↦ ENNReal.ofReal ((K p.1 p.2)⁻¹))
    (hK_symm : ∀ x y, K x y = K y x) (hK_nn : ∀ x y, 0 ≤ K x y) :
    ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2 / K x y) ∂μ b ∂μ a ≤
      ENNReal.ofReal 4 * ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ x, ENNReal.ofReal (f x ^ 2) * ∫⁻ y, ENNReal.ofReal ((K x y)⁻¹) ∂μ b ∂μ a := by
  have hsplit_pair (a b : ι) :
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2 / K x y) ∂μ b ∂μ a ≤
        ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (f x ^ 2) *
          ∫⁻ y, ENNReal.ofReal ((K x y)⁻¹) ∂μ b ∂μ a) +
        ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (f y ^ 2) *
          ∫⁻ x, ENNReal.ofReal ((K x y)⁻¹) ∂μ a ∂μ b) := by
    have hpt_le (x y : α) : ENNReal.ofReal ((f x - f y) ^ 2 / K x y) ≤
        ENNReal.ofReal 2 * (ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal ((K x y)⁻¹)) +
        ENNReal.ofReal 2 * (ENNReal.ofReal (f y ^ 2) * ENNReal.ofReal ((K x y)⁻¹)) := by
      have hKin_nn : 0 ≤ (K x y)⁻¹ := inv_nonneg.mpr (hK_nn x y)
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f x + f y)]) hKin_nn
    have hm1 : Measurable fun p : α × α ↦
        ENNReal.ofReal 2 * (ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal ((K p.1 p.2)⁻¹)) :=
      measurable_const.mul ((hf.comp measurable_fst).mul hK)
    have hm2 : Measurable fun p : α × α ↦
        ENNReal.ofReal 2 * (ENNReal.ofReal (f p.2 ^ 2) * ENNReal.ofReal ((K p.1 p.2)⁻¹)) :=
      measurable_const.mul ((hf.comp measurable_snd).mul hK)
    have hstep : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2 / K x y) ∂μ b ∂μ a ≤
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal 2 *
            (ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal ((K x y)⁻¹)) ∂μ b +
          ∫⁻ y, ENNReal.ofReal 2 *
            (ENNReal.ofReal (f y ^ 2) * ENNReal.ofReal ((K x y)⁻¹)) ∂μ b) ∂μ a :=
      lintegral_mono fun x ↦ (lintegral_mono (hpt_le x)).trans_eq
        (lintegral_add_left (hm1.comp (measurable_const.prodMk measurable_id)) _)
    refine hstep.trans ?_; rw [lintegral_add_left hm1.lintegral_prod_right']
    refine add_le_add (le_of_eq ?_) ?_
    · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [lintegral_lintegral_swap hm2.aemeasurable]
      exact le_of_eq (by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])
  let S1 := ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) * ∫⁻ y, ENNReal.ofReal ((K x y)⁻¹) ∂μ b ∂μ a
  let S2 := ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
    ∫⁻ y, ENNReal.ofReal (f y ^ 2) * ∫⁻ x, ENNReal.ofReal ((K x y)⁻¹) ∂μ a ∂μ b
  have hswap : S2 = S1 := by
    dsimp only [S1, S2]
    have hrev (a b : ι) :
        ∫⁻ y, ENNReal.ofReal (f y ^ 2) * ∫⁻ x, ENNReal.ofReal ((K x y)⁻¹) ∂μ a ∂μ b =
        ∫⁻ y, ENNReal.ofReal (f y ^ 2) * ∫⁻ x, ENNReal.ofReal ((K y x)⁻¹) ∂μ a ∂μ b :=
      lintegral_congr fun y ↦ congrArg _ (lintegral_congr fun x ↦ by rw [hK_symm x y])
    simp_rw [hrev]
    exact sum_erase_swap fun a b ↦
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) * ∫⁻ y, ENNReal.ofReal ((K x y)⁻¹) ∂μ b ∂μ a
  calc ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2 / K x y) ∂μ b ∂μ a
      ≤ ENNReal.ofReal 2 * S1 + ENNReal.ofReal 2 * S2 := by
        calc ∑ a : ι, ∑ b ∈ Finset.univ.erase a, _
            ≤ ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
                (ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (f x ^ 2) *
                  ∫⁻ y, ENNReal.ofReal ((K x y)⁻¹) ∂μ b ∂μ a) +
                ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (f y ^ 2) *
                  ∫⁻ x, ENNReal.ofReal ((K x y)⁻¹) ∂μ a ∂μ b)) :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hsplit_pair a b
          _ = ENNReal.ofReal 2 * S1 + ENNReal.ofReal 2 * S2 := by
              dsimp only [S1, S2]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ENNReal.ofReal 4 * S1 := by
        rw [hswap, ← add_mul, ← ENNReal.ofReal_add zero_le_two zero_le_two]; norm_num

private lemma spatial_diag_cell {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t C_lip_s : ℝ} (hh_t : 0 < h_t) (hCls : 0 ≤ C_lip_s)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s)
    (hlip_s : ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s,
      ∀ ξ ∈ refTriangle, ∀ η ∈ refTriangle,
        |refTriangleBubble ξ * p ξ - refTriangleBubble η * p η| ≤
          C_lip_s * Real.sqrt (∫ ζ in refTriangle, (p ζ) ^ 2) * ‖ξ - η‖)
    (k : Fin N_s) (i : Fin N_t) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        ((bubbleTestFun T h_t c (x, (i.1 : ℝ) * h_t + h_t * s) -
          bubbleTestFun T h_t c (y, (i.1 : ℝ) * h_t + h_t * s)) ^ 2 / ‖x - y‖ ^ 3)
        ∂T.patchMeasure k ∂T.patchMeasure k ≤
      ENNReal.ofReal (16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) *
          T.meshWidth⁻¹) *
        ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) := by
  set t : ℝ := (i.1 : ℝ) * h_t + h_t * s
  have hv_meas : Measurable (bubbleTestFun T h_t c) := measurable_bubbleTestFun T h_t hc_poly
  have hL := T.lipLower_pos; have hW := T.meshWidth_pos; have hJl := T.jacLower_pos
  have hJu_nn : 0 ≤ T.jacUpper := by
    have h0 := T.jacobian_bounds k (WithLp.toLp 2 ![0, 0]) (mem_refTriangle_iff.mpr (by simp))
    exact le_trans hJl.le (le_of_mul_le_mul_right (h0.1.trans h0.2) (sq_pos_of_pos hW))
  have hf_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal ((bubbleTestFun T h_t c (p.1, t) - bubbleTestFun T h_t c (p.2, t)) ^ 2 /
        ‖p.1 - p.2‖ ^ 3) :=
    ENNReal.measurable_ofReal.comp
      ((((hv_meas.comp (measurable_fst.prodMk measurable_const)).sub
        (hv_meas.comp (measurable_snd.prodMk measurable_const))).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3))
  rw [T.lintegral_patchMeasure k hf_meas.lintegral_prod_right']
  let p_s_fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ refTent1D s * cellPoly c k i ξ s
  have hp_mem : p_s_fun ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s := by
    have hp_eq : p_s_fun = ∑ d : Fin (p_t + 1), (refTent1D s * s ^ (d : ℕ)) • c k i d := by
      ext ξ; simp only [p_s_fun, cellPoly_def, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hp_eq]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hc_poly k i d)
  have hcell_cont := cellPoly_continuous hc_poly k i
  have hE_eq : ∫ ζ in refTriangle, (p_s_fun ζ) ^ 2 ≤
      ∫ ζ in refTriangle, cellPoly c k i ζ s ^ 2 := by
    have hc1 : Continuous fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (p_s_fun ζ) ^ 2 :=
      (continuous_const.mul (hcell_cont.comp (continuous_id.prodMk continuous_const))).pow 2
    have hc2 : Continuous fun ζ : EuclideanSpace ℝ (Fin 2) ↦ cellPoly c k i ζ s ^ 2 :=
      (hcell_cont.comp (continuous_id.prodMk continuous_const)).pow 2
    refine setIntegral_mono_on (hc1.continuousOn.integrableOn_compact isCompact_refTriangle)
      (hc2.continuousOn.integrableOn_compact isCompact_refTriangle)
      measurableSet_refTriangle fun ζ _ ↦ ?_
    dsimp only [p_s_fun]; rw [mul_pow]
    have ht1 : refTent1D s ^ 2 ≤ 1 := by
      have h1 := refTent1D_le s; have h0 := refTent1D_nonneg s; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) ht1
  let E_int : ℝ := ∫ ζ in refTriangle, cellPoly c k i ζ s ^ 2
  have hE_nn : 0 ≤ E_int := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt_pair (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ∈ refTriangle)
      (η : EuclideanSpace ℝ (Fin 2)) (hη : η ∈ refTriangle) :
      ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
          bubbleTestFun T h_t c (T.chart k η, t)) ^ 2 / ‖T.chart k ξ - T.chart k η‖ ^ 3) ≤
        ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3 * ‖ξ - η‖⁻¹) := by
    rw [bubbleTestFun_chart_apply T hh_t c k hξ i hs,
      bubbleTestFun_chart_apply T hh_t c k hη i hs]
    by_cases hξη : ξ = η
    · subst hξη; simp
    · have hdist_pos : 0 < ‖ξ - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξη)
      have hchart_lb : T.lipLower * T.meshWidth * ‖ξ - η‖ ≤ ‖T.chart k ξ - T.chart k η‖ :=
        (T.chart_biLipschitz k ξ hξ η hη).1
      have hdiff_le : |refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
          refTriangleBubble η * refTent1D s * cellPoly c k i η s| ≤
          C_lip_s * Real.sqrt E_int * ‖ξ - η‖ := by
        have hl := hlip_s p_s_fun hp_mem ξ hξ η hη
        have hrw : refTriangleBubble ξ * p_s_fun ξ - refTriangleBubble η * p_s_fun η =
            refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
            refTriangleBubble η * refTent1D s * cellPoly c k i η s := by dsimp [p_s_fun]; ring
        rw [hrw] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE_eq) hCls) (norm_nonneg _))
      have hsq_le : (refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
          refTriangleBubble η * refTent1D s * cellPoly c k i η s) ^ 2 ≤
          C_lip_s ^ 2 * E_int * ‖ξ - η‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hE_nn] at this; exact this
      refine ENNReal.ofReal_le_ofReal ?_
      calc (refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
              refTriangleBubble η * refTent1D s * cellPoly c k i η s) ^ 2 /
              ‖T.chart k ξ - T.chart k η‖ ^ 3
          ≤ (C_lip_s ^ 2 * E_int * ‖ξ - η‖ ^ 2) /
              (T.lipLower * T.meshWidth * ‖ξ - η‖) ^ 3 :=
            div_le_div₀ (by positivity) hsq_le (by positivity)
              (pow_le_pow_left₀ (by positivity) hchart_lb 3)
        _ = C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3 * ‖ξ - η‖⁻¹ := by
            field_simp [hL.ne', hW.ne', hdist_pos.ne']
  have hinner_bd (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ∈ refTriangle) :
      ∫⁻ y, ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
          bubbleTestFun T h_t c (y, t)) ^ 2 / ‖T.chart k ξ - y‖ ^ 3) ∂T.patchMeasure k ≤
        ENNReal.ofReal (32 * T.jacUpper * T.meshWidth ^ 2 *
          (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3)) := by
    have hm_y : Measurable fun y ↦
        ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
          bubbleTestFun T h_t c (y, t)) ^ 2 / ‖T.chart k ξ - y‖ ^ 3) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub
          (hv_meas.comp (measurable_id.prodMk measurable_const))).pow_const 2).div
          (((measurable_const.sub measurable_id).norm).pow_const 3))
    rw [T.lintegral_patchMeasure k hm_y]
    have hfac : ∀ η, ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3 *
          ‖ξ - η‖⁻¹) =
        ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3) *
          ENNReal.ofReal (‖ξ - η‖⁻¹) := fun η ↦ ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ η in refTriangle, ENNReal.ofReal (T.jacobian k η) *
            ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
              bubbleTestFun T h_t c (T.chart k η, t)) ^ 2 / ‖T.chart k ξ - T.chart k η‖ ^ 3)
        ≤ ∫⁻ η in refTriangle, ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
            ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3 * ‖ξ - η‖⁻¹) :=
          setLIntegral_mono' measurableSet_refTriangle fun η hη ↦
            mul_le_mul' (ENNReal.ofReal_le_ofReal (T.jacobian_bounds k η hη).2)
              (hpt_pair ξ hξ η hη)
      _ = ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
            (ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3) *
              ∫⁻ η in refTriangle, ENNReal.ofReal (‖ξ - η‖⁻¹)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; simp_rw [hfac]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
            (ENNReal.ofReal (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3) *
              ENNReal.ofReal 32) :=
          mul_le_mul_right (mul_le_mul_right (lintegral_refTriangle_inv_dist_le ξ hξ) _) _
      _ = ENNReal.ofReal (32 * T.jacUpper * T.meshWidth ^ 2 *
            (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hE_lower : ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) * ENNReal.ofReal E_int ≤
      ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
        ENNReal.ofReal (q (T.chart k ξ, t) ^ 2) := by
    have hpull_E : ∫⁻ ξ in refTriangle, ENNReal.ofReal (cellPoly c k i ξ s ^ 2) =
        ENNReal.ofReal E_int :=
      (ofReal_integral_eq_lintegral_ofReal
        (((hcell_cont.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn
          |>.integrableOn_compact isCompact_refTriangle)
        (ae_restrict_of_forall_mem measurableSet_refTriangle fun _ _ ↦ sq_nonneg _)).symm
    rw [← hpull_E, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_interior_refTriangle.mono fun ξ hξ ↦ ?_)
    rw [hq_eq k i ξ hξ s hs]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (T.jacobian_bounds k ξ (interior_subset hξ)).1) _
  have hC1 : ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
        ENNReal.ofReal (32 * T.jacUpper * T.meshWidth ^ 2 *
          (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3)) * ENNReal.ofReal (1 / 2) =
      ENNReal.ofReal (16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) *
          T.meshWidth⁻¹) *
        (ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) * ENNReal.ofReal E_int) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hJl.ne', hL.ne', hW.ne']; ring
  calc ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ∫⁻ y, ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
            bubbleTestFun T h_t c (y, t)) ^ 2 / ‖T.chart k ξ - y‖ ^ 3) ∂T.patchMeasure k
      ≤ ∫⁻ _ in refTriangle, ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
          ENNReal.ofReal (32 * T.jacUpper * T.meshWidth ^ 2 *
            (C_lip_s ^ 2 * E_int / (T.lipLower * T.meshWidth) ^ 3)) :=
        setLIntegral_mono' measurableSet_refTriangle fun ξ hξ ↦
          mul_le_mul' (ENNReal.ofReal_le_ofReal (T.jacobian_bounds k ξ hξ).2) (hinner_bd ξ hξ)
    _ = ENNReal.ofReal (16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) *
          T.meshWidth⁻¹) *
        (ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) * ENNReal.ofReal E_int) := by
        rw [setLIntegral_const, volume_refTriangle, hC1]
    _ ≤ ENNReal.ofReal (16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) *
          T.meshWidth⁻¹) *
        ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ENNReal.ofReal (q (T.chart k ξ, t) ^ 2) := mul_le_mul_right hE_lower _

private lemma spatial_offdiag_slice {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t : ℝ} {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s) (t : ℝ) :
    ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (y, t)) ^ 2 / ‖x - y‖ ^ 3)
          ∂T.patchMeasure k' ∂T.patchMeasure k ≤
      ENNReal.ofReal (32 * T.ahlforsUpper / T.collarSep * T.meshWidth⁻¹) *
        ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) ∂T.surfaceMeasure := by
  have hv_meas : Measurable (bubbleTestFun T h_t c) := measurable_bubbleTestFun T h_t hc_poly
  have hv_x : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((hv_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2)
  have hker : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal ((‖p.1 - p.2‖ ^ 3)⁻¹) :=
    ENNReal.measurable_ofReal.comp ((((measurable_fst.sub measurable_snd).norm).pow_const 3).inv)
  have hsum_split :
      ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal
              ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (y, t)) ^ 2 / ‖x - y‖ ^ 3)
            ∂T.patchMeasure k' ∂T.patchMeasure k ≤
        ENNReal.ofReal 4 * ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
            ∫⁻ y, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' ∂T.patchMeasure k :=
    sum_erase_lintegral_sub_sq_div_le T.patchMeasure hv_x hker
      (fun x y ↦ by rw [norm_sub_rev]) (fun _ _ ↦ by positivity)
  have hrow_bd (k : Fin N_s) :
      ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
            ∫⁻ y, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' ∂T.patchMeasure k ≤
        ENNReal.ofReal (8 * T.ahlforsUpper / (T.collarSep * T.meshWidth)) *
          ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) ∂T.patchMeasure k := by
    have hm_inner (k' : Fin N_s) : Measurable fun x ↦
        ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
          ∫⁻ y, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' :=
      hv_x.mul hker.lintegral_prod_right'
    rw [← lintegral_finsetSum (Finset.univ.erase k) fun k' _ ↦ hm_inner k',
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm_rhs : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (8 * T.ahlforsUpper / (T.collarSep * T.meshWidth)) *
          ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) := measurable_const.mul hv_x
    rw [T.lintegral_patchMeasure k (Finset.measurable_sum _ fun k' _ ↦ hm_inner k'),
      T.lintegral_patchMeasure k hm_rhs]
    refine setLIntegral_mono' measurableSet_refTriangle fun ξ hξ ↦ ?_
    refine mul_le_mul_right ?_ _; rw [← Finset.mul_sum]
    by_cases hξ_in : ξ ∈ refInnerSquare
    · rw [mul_comm]; refine mul_le_mul_left ?_ _
      have htail (k' : Fin N_s) (hk' : k' ∈ Finset.univ.erase k) :
          ∫⁻ y, ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' =
            ∫⁻ y in {y | T.collarSep * T.meshWidth ≤ ‖T.chart k ξ - y‖},
              ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' := by
        have hne : k ≠ k' := (Finset.mem_erase.mp hk').1.symm
        have hm_set : MeasurableSet {y : EuclideanSpace ℝ (Fin 3) |
            T.collarSep * T.meshWidth ≤ ‖T.chart k ξ - y‖} :=
          (isClosed_le continuous_const
            ((continuous_const.sub continuous_id).norm)).measurableSet
        rw [← lintegral_indicator hm_set]
        refine lintegral_congr_ae <| (ae_iff.mpr (T.patchMeasure_compl_image_eq_zero k')).mono
          fun y hy ↦ ?_
        obtain ⟨η, hη, rfl⟩ := hy
        rw [indicator_of_mem (T.collar_separation hne ξ hξ_in η hη)]
      calc ∑ k' ∈ Finset.univ.erase k,
              ∫⁻ y, ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.patchMeasure k'
          = ∑ k' ∈ Finset.univ.erase k,
              ∫⁻ y in {y | T.collarSep * T.meshWidth ≤ ‖T.chart k ξ - y‖},
                ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' :=
            Finset.sum_congr rfl fun k' hk' ↦ htail k' hk'
        _ ≤ ∑ k' : Fin N_s,
              ∫⁻ y in {y | T.collarSep * T.meshWidth ≤ ‖T.chart k ξ - y‖},
                ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.patchMeasure k' :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ = ∫⁻ y in {y | T.collarSep * T.meshWidth ≤ ‖T.chart k ξ - y‖},
              ENNReal.ofReal ((‖T.chart k ξ - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure := by
            rw [T.surfaceMeasure_def, Measure.restrict_sum_of_countable, lintegral_sum_measure,
              tsum_fintype]
        _ ≤ ENNReal.ofReal (8 * T.ahlforsUpper / (T.collarSep * T.meshWidth)) :=
            lintegral_surfaceMeasure_inv_cube_le T (T.chart k ξ)
              (mul_pos T.collarSep_pos T.meshWidth_pos)
    · have hv0 : bubbleTestFun T h_t c (T.chart k ξ, t) = 0 := by
        rw [bubbleTestFun_def]
        refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
        by_cases hmem : t ∈ Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t)
        · rw [indicator_of_mem hmem]
          have hsum0 : (∑ d : Fin (p_t + 1),
              T.pushforwardBasis (fun d' η ↦ refTriangleBubble η * c k' i' d' η) k' d
                (T.chart k ξ) * ((t - (i'.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) = 0 :=
            Finset.sum_eq_zero fun d _ ↦ by
              by_cases hk' : k' = k
              · subst hk'; rw [T.pushforwardBasis_chart_apply _ k' d hξ,
                  refTriangleBubble_eq_zero_of_notMem_refInnerSquare hξ_in, zero_mul, zero_mul]
              · rw [pushforwardBasis_bubble_other_eq_zero T c hk' i' d hξ, zero_mul]
          rw [hsum0, mul_zero]
        · rw [indicator_of_notMem hmem]
      simp [hv0]
  have hAhl := T.ahlforsUpper_pos; have hSep := T.collarSep_pos; have hW := T.meshWidth_pos
  calc ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal
              ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (y, t)) ^ 2 / ‖x - y‖ ^ 3)
            ∂T.patchMeasure k' ∂T.patchMeasure k
      ≤ ENNReal.ofReal 4 * ∑ k : Fin N_s,
          (ENNReal.ofReal (8 * T.ahlforsUpper / (T.collarSep * T.meshWidth)) *
            ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) ∂T.patchMeasure k) :=
        hsum_split.trans (mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hrow_bd k) _)
    _ = ENNReal.ofReal (32 * T.ahlforsUpper / T.collarSep * T.meshWidth⁻¹) *
          ∫⁻ x, ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) ∂T.surfaceMeasure := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          T.surfaceMeasure_def, lintegral_sum_measure, tsum_fintype]
        congr 2; field_simp [hSep.ne', hW.ne']; ring

private lemma step3_spatial_slobodeckij {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t C_lip_s : ℝ} (hh_t : 0 < h_t) (hCls : 0 ≤ C_lip_s)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq_meas : Measurable q)
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s)
    (hlip_s : ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s,
      ∀ ξ ∈ refTriangle, ∀ η ∈ refTriangle,
        |refTriangleBubble ξ * p ξ - refTriangleBubble η * p η| ≤
          C_lip_s * Real.sqrt (∫ ζ in refTriangle, (p ζ) ^ 2) * ‖ξ - η‖) :
    eSurfaceSlobodeckijH12Sq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) (bubbleTestFun T h_t c) ≤
      ENNReal.ofReal ((16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) +
          32 * T.ahlforsUpper / T.collarSep) * T.meshWidth⁻¹) *
        eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  by_cases hN : N_s = 0
  · subst hN
    have hσ0 : T.surfaceMeasure = 0 := by simp [SurfaceTriangulation.surfaceMeasure_def]
    simp [eSurfaceSlobodeckijH12Sq_def, hσ0]
  have hJu_nn : 0 ≤ T.jacUpper := by
    have h0 := T.jacobian_bounds ⟨0, Nat.pos_of_ne_zero hN⟩ (WithLp.toLp 2 ![0, 0])
      (mem_refTriangle_iff.mpr (by simp))
    exact le_trans T.jacLower_pos.le
      (le_of_mul_le_mul_right (h0.1.trans h0.2) (sq_pos_of_pos T.meshWidth_pos))
  let v := bubbleTestFun T h_t c
  have hv_meas : Measurable v := measurable_bubbleTestFun T h_t hc_poly
  let f (t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
    ENNReal.ofReal ((v (x, t) - v (y, t)) ^ 2 / ‖x - y‖ ^ 3)
  have hf_meas (t : ℝ) : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f t p.1 p.2 :=
    ENNReal.measurable_ofReal.comp
      ((((hv_meas.comp (measurable_fst.prodMk measurable_const)).sub
        (hv_meas.comp (measurable_snd.prodMk measurable_const))).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3))
  have hf_time_meas (k k' : Fin N_s) : Measurable fun t : ℝ ↦
      ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k := by
    have h3 : Measurable fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
        f p.1.1 p.1.2 p.2 :=
      ENNReal.measurable_ofReal.comp
        ((((hv_meas.comp
            ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).sub
          (hv_meas.comp
            (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).pow_const 2).div
          ((((measurable_snd.comp measurable_fst).sub measurable_snd).norm).pow_const 3))
    exact h3.lintegral_prod_right'.lintegral_prod_right'
  have hsplit_t (t : ℝ) :
      ∫⁻ x, ∫⁻ y, f t x y ∂T.surfaceMeasure ∂T.surfaceMeasure =
        (∑ k : Fin N_s, ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k ∂T.patchMeasure k) +
        (∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k) := by
    rw [T.surfaceMeasure_def, lintegral_sum_measure, tsum_fintype]
    have hinner (k : Fin N_s) :
        ∫⁻ x, ∫⁻ y, f t x y ∂Measure.sum T.patchMeasure ∂T.patchMeasure k =
          (∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k ∂T.patchMeasure k) +
          ∑ k' ∈ Finset.univ.erase k, ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k := by
      have hpt (x : EuclideanSpace ℝ (Fin 3)) :
          ∫⁻ y, f t x y ∂Measure.sum T.patchMeasure =
            ∑ k' : Fin N_s, ∫⁻ y, f t x y ∂T.patchMeasure k' := by
        rw [lintegral_sum_measure, tsum_fintype]
      simp_rw [hpt]
      rw [lintegral_finsetSum _ fun k' _ ↦ (hf_meas t).lintegral_prod_right',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hdiag_total :
      ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t),
          ∑ k : Fin N_s, ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k ∂T.patchMeasure k ≤
        ENNReal.ofReal (16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) *
            T.meshWidth⁻¹) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
    rw [lintegral_finsetSum _ fun k _ ↦ hf_time_meas k k, eSpaceTimeL2NormSq_def,
      lintegral_spaceTime_eq_sum_cells T hh_t (g := fun z ↦ ENNReal.ofReal (q z ^ 2))
        (ENNReal.measurable_ofReal.comp (hq_meas.pow_const 2)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [restrict_Ico_eq_sum_timeCell N_t hh_t, lintegral_sum_measure, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hstep : (((i.1 + 1 : ℕ) : ℝ) * h_t) = (i.1 : ℝ) * h_t + h_t := by push_cast; ring
    rw [hstep, setLIntegral_Ico_affine hh_t (hf_time_meas k k)]
    have htonelli : ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) =
        ∫⁻ s in Ico (0 : ℝ) 1, ∫⁻ ξ in refTriangle,
          ENNReal.ofReal (T.jacobian k ξ) *
            ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) := by
      have hm : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ENNReal.ofReal (T.jacobian k p.1) *
            ENNReal.ofReal (q (T.chart k p.1, (i.1 : ℝ) * h_t + h_t * p.2) ^ 2) :=
        (ENNReal.measurable_ofReal.comp ((T.measurable_jacobian k).comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp ((hq_meas.comp (((T.continuous_chart k).measurable.comp
            measurable_fst).prodMk
            (measurable_const.add (measurable_const.mul measurable_snd)))).pow_const 2))
      have hpull (ξ : EuclideanSpace ℝ (Fin 2)) :
          ENNReal.ofReal (T.jacobian k ξ) *
            ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) =
          ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (T.jacobian k ξ) *
            ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [hpull]; exact lintegral_lintegral_swap hm.aemeasurable
    rw [htonelli, ← mul_assoc, mul_comm (ENNReal.ofReal (_ * _)), mul_assoc]
    refine mul_le_mul_right ?_ (ENNReal.ofReal h_t)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ico fun s hs ↦
      spatial_diag_cell T hh_t hCls hc_poly hq_eq hlip_s k i hs
  have hoff_total :
      ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t),
          ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
            ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k ≤
        ENNReal.ofReal (32 * T.ahlforsUpper / T.collarSep * T.meshWidth⁻¹) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
    have h1 : ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t),
          ∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
            ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k ≤
        ENNReal.ofReal (32 * T.ahlforsUpper / T.collarSep * T.meshWidth⁻¹) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) v := by
      refine (lintegral_mono (spatial_offdiag_slice T hc_poly)).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eSpaceTimeL2NormSq_def]
      congr 1
      exact (lintegral_prod_symm (fun z ↦ ENNReal.ofReal (v z ^ 2))
        (ENNReal.measurable_ofReal.comp (hv_meas.pow_const 2)).aemeasurable).symm
    exact h1.trans (mul_le_mul_right
      (eSpaceTimeL2NormSq_bubbleTestFun_le T hh_t hq_meas hc_poly hq_eq) _)
  rw [eSurfaceSlobodeckijH12Sq_def]
  have hrew : (fun t ↦ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((v (x, t) - v (y, t)) ^ 2 / ‖x - y‖ ^ 3)
        ∂T.surfaceMeasure ∂T.surfaceMeasure) =
      fun t ↦ (∑ k : Fin N_s, ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k ∂T.patchMeasure k) +
        (∑ k : Fin N_s, ∑ k' ∈ Finset.univ.erase k,
          ∫⁻ x, ∫⁻ y, f t x y ∂T.patchMeasure k' ∂T.patchMeasure k) := funext hsplit_t
  rw [hrew, lintegral_add_left (Finset.measurable_sum _ fun k _ ↦ hf_time_meas k k)]
  refine (add_le_add hdiag_total hoff_total).trans_eq ?_
  have hAhl := T.ahlforsUpper_pos; have hSep := T.collarSep_pos
  have hJl := T.jacLower_pos; have hLip := T.lipLower_pos; have hW := T.meshWidth_pos
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring

end SpatialSlobodeckij

/-! ### 2. Temporal `H^{1/4}` Slobodeckij Estimate for Tent-Bubble Test Functions -/

section TemporalSlobodeckij

private lemma temporal_diag_cell {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t C_lip_t : ℝ} (hh_t : 0 < h_t) (hClt : 0 ≤ C_lip_t)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s)
    (hlip_t : ∀ P ∈ Polynomial.degreeLE ℝ p_t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      |refTent1D u * P.eval u - refTent1D w * P.eval w| ≤
        C_lip_t * Real.sqrt (∫ s in Icc (0 : ℝ) 1, (P.eval s) ^ 2) * |u - w|)
    (k : Fin N_s) (i : Fin N_t) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ interior refTriangle) :
    ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
      ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
        ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, t) -
          bubbleTestFun T h_t c (T.chart k ξ, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (C_lip_t ^ 2 * h_t ^ (-(1 / 2 : ℝ))) *
        (ENNReal.ofReal h_t * ∫⁻ s in Ico (0 : ℝ) 1,
          ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2)) := by
  have hv_meas : Measurable (bubbleTestFun T h_t c) := measurable_bubbleTestFun T h_t hc_poly
  have hg_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, p.1) -
        bubbleTestFun T h_t c (T.chart k ξ, p.2)) ^ 2 / |p.1 - p.2| ^ (3 / 2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp
      ((((hv_meas.comp (measurable_const.prodMk measurable_fst)).sub
        (hv_meas.comp (measurable_const.prodMk measurable_snd))).pow_const 2).div
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
          (3 / 2 : ℝ)))
  have hstep : (((i.1 + 1 : ℕ) : ℝ) * h_t) = (i.1 : ℝ) * h_t + h_t := by push_cast; ring
  rw [hstep, setLIntegral_Ico_affine hh_t hg_meas.lintegral_prod_right']
  have hcell_cont : Continuous fun u : ℝ ↦ cellPoly c k i ξ u :=
    (cellPoly_continuous hc_poly k i).comp (continuous_const.prodMk continuous_id)
  let E_t : ℝ := ∫ u in Icc (0 : ℝ) 1, cellPoly c k i ξ u ^ 2
  have hEt_nn : 0 ≤ E_t := integral_nonneg fun _ ↦ sq_nonneg _
  let P : ℝ[X] := ∑ d : Fin (p_t + 1), Polynomial.C (refTriangleBubble ξ * c k i d ξ) *
    Polynomial.X ^ (d : ℕ)
  have hP_deg : P ∈ Polynomial.degreeLE ℝ p_t :=
    Submodule.sum_mem _ fun d _ ↦ Polynomial.mem_degreeLE.mpr <|
      (Polynomial.degree_C_mul_X_pow_le (d : ℕ) _).trans
        (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ d.2))
  have hP_eval (u : ℝ) : P.eval u = refTriangleBubble ξ * cellPoly c k i ξ u := by
    simp [P, cellPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum, mul_assoc]
  have hP_int_le : ∫ u in Icc (0 : ℝ) 1, (P.eval u) ^ 2 ≤ E_t := by
    have hc1 : Continuous fun u : ℝ ↦ (P.eval u) ^ 2 := by
      simp_rw [hP_eval]; exact (continuous_const.mul hcell_cont).pow 2
    refine setIntegral_mono_on (hc1.continuousOn.integrableOn_compact isCompact_Icc)
      ((hcell_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun u _ ↦ ?_
    rw [hP_eval u, mul_pow]
    have hb1 : refTriangleBubble ξ ^ 2 ≤ 1 := by
      have h1 := refTriangleBubble_le ξ; have h0 := refTriangleBubble_nonneg ξ; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hb1
  have hpt_s (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) ((i.1 : ℝ) * h_t + h_t),
          ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) -
            bubbleTestFun T h_t c (T.chart k ξ, τ)) ^ 2 /
            |(i.1 : ℝ) * h_t + h_t * s - τ| ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal h_t * ENNReal.ofReal (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))) := by
    have hm_τ : Measurable fun τ : ℝ ↦
        ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) -
          bubbleTestFun T h_t c (T.chart k ξ, τ)) ^ 2 /
          |(i.1 : ℝ) * h_t + h_t * s - τ| ^ (3 / 2 : ℝ)) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub
          (hv_meas.comp (measurable_const.prodMk measurable_id))).pow_const 2).div
          ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const
            (3 / 2 : ℝ)))
    rw [setLIntegral_Ico_affine hh_t hm_τ]
    refine mul_le_mul_right ?_ _
    have hpair (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1) :
        ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) -
            bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * θ)) ^ 2 /
            |(i.1 : ℝ) * h_t + h_t * s - ((i.1 : ℝ) * h_t + h_t * θ)| ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))) := by
      rw [bubbleTestFun_chart_apply T hh_t c k (interior_subset hξ) i hs,
        bubbleTestFun_chart_apply T hh_t c k (interior_subset hξ) i hθ]
      by_cases hsθ : s = θ
      · subst hsθ; simp
      · have hdiff_pos : 0 < |s - θ| := abs_pos.mpr (sub_ne_zero.mpr hsθ)
        have hdiff_le1 : |s - θ| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hs.1, hθ.2], by linarith [hs.2, hθ.1]⟩
        have hl := hlip_t P hP_deg s (Ico_subset_Icc_self hs) θ (Ico_subset_Icc_self hθ)
        have hrw : refTent1D s * P.eval s - refTent1D θ * P.eval θ =
            refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
            refTriangleBubble ξ * refTent1D θ * cellPoly c k i ξ θ := by
          rw [hP_eval s, hP_eval θ]; ring
        rw [hrw] at hl
        have hsq_le : (refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
            refTriangleBubble ξ * refTent1D θ * cellPoly c k i ξ θ) ^ 2 ≤
            C_lip_t ^ 2 * E_t * |s - θ| ^ 2 := by
          have h1 := hl.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP_int_le) hClt) (abs_nonneg _))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hEt_nn] at h2; exact h2
        have hsub_eq : |(i.1 : ℝ) * h_t + h_t * s - ((i.1 : ℝ) * h_t + h_t * θ)| =
            h_t * |s - θ| := by
          rw [show (i.1 : ℝ) * h_t + h_t * s - ((i.1 : ℝ) * h_t + h_t * θ) =
              h_t * (s - θ) by ring, abs_mul, abs_of_pos hh_t]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsub_eq, Real.mul_rpow hh_t.le (abs_nonneg _)]
        have hrpow_ratio : |s - θ| ^ 2 / |s - θ| ^ (3 / 2 : ℝ) = |s - θ| ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast |s - θ| 2, ← Real.rpow_sub hdiff_pos]; norm_num
        have hhalf_le : |s - θ| ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) hdiff_le1 (by norm_num)
        calc (refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s -
                refTriangleBubble ξ * refTent1D θ * cellPoly c k i ξ θ) ^ 2 /
                (h_t ^ (3 / 2 : ℝ) * |s - θ| ^ (3 / 2 : ℝ))
            ≤ (C_lip_t ^ 2 * E_t * |s - θ| ^ 2) / (h_t ^ (3 / 2 : ℝ) * |s - θ| ^ (3 / 2 : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
          _ = C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ)) * |s - θ| ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_neg hh_t.le, ← hrpow_ratio]; ring
          _ ≤ C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ)) :=
              mul_le_of_le_one_right (by positivity) hhalf_le
    calc ∫⁻ θ in Ico (0 : ℝ) 1,
            ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) -
              bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * θ)) ^ 2 /
              |(i.1 : ℝ) * h_t + h_t * s - ((i.1 : ℝ) * h_t + h_t * θ)| ^ (3 / 2 : ℝ))
        ≤ ∫⁻ _ in Ico (0 : ℝ) 1, ENNReal.ofReal (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))) :=
          setLIntegral_mono' measurableSet_Ico hpair
      _ = ENNReal.ofReal (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))) := by simp
  have hE_eq_q : ENNReal.ofReal E_t =
      ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) := by
    have heq : ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (cellPoly c k i ξ u ^ 2) =
        ENNReal.ofReal E_t :=
      (ofReal_integral_eq_lintegral_ofReal
        ((hcell_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ sq_nonneg _)).symm
    rw [← heq, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ by rw [hq_eq k i ξ hξ s hs]
  have hht_pow : h_t * (h_t * h_t ^ (-(3 / 2 : ℝ))) = h_t ^ (-(1 / 2 : ℝ)) * h_t := by
    have h1 : h_t * h_t ^ (-(3 / 2 : ℝ)) = h_t ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one h_t]; rw [← Real.rpow_add hh_t]; norm_num
    rw [h1, mul_comm]
  calc ENNReal.ofReal h_t * ∫⁻ s in Ico (0 : ℝ) 1,
          ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) ((i.1 : ℝ) * h_t + h_t),
            ENNReal.ofReal ((bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) -
              bubbleTestFun T h_t c (T.chart k ξ, τ)) ^ 2 /
              |(i.1 : ℝ) * h_t + h_t * s - τ| ^ (3 / 2 : ℝ))
      ≤ ENNReal.ofReal h_t * ∫⁻ _ in Ico (0 : ℝ) 1,
          ENNReal.ofReal h_t * ENNReal.ofReal (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ico hpt_s) _
    _ = ENNReal.ofReal (C_lip_t ^ 2 * h_t ^ (-(1 / 2 : ℝ))) *
          (ENNReal.ofReal h_t * ENNReal.ofReal E_t) := by
        simp only [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
        rw [← ENNReal.ofReal_mul hh_t.le, ← ENNReal.ofReal_mul hh_t.le,
          ← ENNReal.ofReal_mul hh_t.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc h_t * (h_t * (C_lip_t ^ 2 * E_t * h_t ^ (-(3 / 2 : ℝ))))
            = C_lip_t ^ 2 * (h_t * (h_t * h_t ^ (-(3 / 2 : ℝ)))) * E_t := by ring
          _ = C_lip_t ^ 2 * h_t ^ (-(1 / 2 : ℝ)) * (h_t * E_t) := by rw [hht_pow]; ring
    _ = ENNReal.ofReal (C_lip_t ^ 2 * h_t ^ (-(1 / 2 : ℝ))) *
          (ENNReal.ofReal h_t * ∫⁻ s in Ico (0 : ℝ) 1,
            ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2)) := by rw [hE_eq_q]

private lemma temporal_offdiag_slice {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t : ℝ} (hh_t : 0 < h_t)
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
        ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
          ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
            ENNReal.ofReal
              ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (x, τ)) ^ 2 /
                |t - τ| ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (32 * Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ))) *
        ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t), ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) := by
  have hv_meas : Measurable (bubbleTestFun T h_t c) := measurable_bubbleTestFun T h_t hc_poly
  have hv_t : Measurable fun t : ℝ ↦ ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((hv_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2)
  have hker : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((|p.1 - p.2| ^ (3 / 2 : ℝ))⁻¹) :=
    ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const (3 / 2 : ℝ)).inv)
  have hsum_split :
      ∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
              ENNReal.ofReal ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (x, τ)) ^ 2 /
                |t - τ| ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal 4 * ∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
              ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
                ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) :=
    sum_erase_lintegral_sub_sq_div_le
      (fun i : Fin N_t ↦ volume.restrict (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)))
      hv_t hker (fun t τ ↦ by rw [abs_sub_comm]) (fun _ _ ↦ by positivity)
  have hrow_bd (i : Fin N_t) :
      ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
              ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
                ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) ≤
        ENNReal.ofReal (8 * (h_t / 6) ^ (-(1 / 2 : ℝ))) *
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) := by
    have hm_inner (i' : Fin N_t) : Measurable fun t ↦
        ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) *
          ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
            ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) :=
      hv_t.mul hker.lintegral_prod_right'
    rw [← lintegral_finsetSum _ fun i' _ ↦ hm_inner i',
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ ?_
    rw [← Finset.mul_sum]
    by_cases ht_supp : (t - (i.1 : ℝ) * h_t) / h_t ∈ Icc (1 / 6 : ℝ) (1 / 3)
    · rw [mul_comm]; refine mul_le_mul_left ?_ _
      have hlo : (i.1 : ℝ) * h_t + h_t / 6 ≤ t := by
        have := (le_div_iff₀ hh_t).mp ht_supp.1; linarith
      have hhi : t ≤ (i.1 : ℝ) * h_t + h_t / 3 := by
        have := (div_le_iff₀ hh_t).mp ht_supp.2; linarith
      have hsub : (⋃ i' ∈ Finset.univ.erase i,
            Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t)) ⊆
          {τ : ℝ | h_t / 6 ≤ |t - τ|} := by
        rintro τ hτ
        simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hτ
        obtain ⟨i', hne, hτ_mem⟩ := hτ
        change h_t / 6 ≤ |t - τ|
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hstep : (((i'.1 + 1 : ℕ) : ℝ) * h_t) ≤ (i.1 : ℝ) * h_t :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh_t.le
          rw [abs_of_nonneg (by linarith [hτ_mem.2])]; linarith [hτ_mem.2]
        · have hstep : (((i.1 + 1 : ℕ) : ℝ) * h_t) ≤ (i'.1 : ℝ) * h_t :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh_t.le
          push_cast at hstep
          rw [abs_of_neg (by linarith [hτ_mem.1]), neg_sub]; linarith [hτ_mem.1]
      have hsum_eq :
          ∑ i' ∈ Finset.univ.erase i,
              ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
                ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) =
            ∫⁻ τ in ⋃ i' ∈ Finset.univ.erase i,
                Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
              ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) :=
        (lintegral_biUnion_finset
          (fun a _ b _ hab ↦ disjoint_Ico_timeCell hh_t (Fin.val_ne_of_ne hab))
          (fun _ _ ↦ measurableSet_Ico) _).symm
      rw [hsum_eq]
      exact (lintegral_mono_set hsub).trans (lintegral_real_inv_rpow32_le t (by positivity))
    · have hv0 : bubbleTestFun T h_t c (x, t) = 0 := by
        rw [bubbleTestFun_def]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [indicator_of_mem ht, refTent1D_eq_zero_of_notMem_Icc ht_supp, zero_mul]
        · intro i' _ hi'
          have hnot : t ∉ Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t) :=
            Set.disjoint_left.mp (disjoint_Ico_timeCell hh_t (Fin.val_ne_of_ne hi'.symm)) ht
          rw [indicator_of_notMem hnot]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      simp [hv0]
  have hconst_eq :
      4 * (8 * (h_t / 6) ^ (-(1 / 2 : ℝ))) = 32 * Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ)) := by
    have hdiv : (h_t / 6) ^ (-(1 / 2 : ℝ)) = Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hh_t.le (by norm_num), div_eq_mul_inv,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6), inv_inv, ← Real.sqrt_eq_rpow, mul_comm]
    rw [hdiv]; ring
  calc ∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t),
              ENNReal.ofReal ((bubbleTestFun T h_t c (x, t) - bubbleTestFun T h_t c (x, τ)) ^ 2 /
                |t - τ| ^ (3 / 2 : ℝ))
      ≤ ENNReal.ofReal 4 * ∑ i : Fin N_t,
          (ENNReal.ofReal (8 * (h_t / 6) ^ (-(1 / 2 : ℝ))) *
            ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
              ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2)) :=
        hsum_split.trans (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hrow_bd i) _)
    _ = ENNReal.ofReal (32 * Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ))) *
          ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t), ENNReal.ofReal (bubbleTestFun T h_t c (x, t) ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hconst_eq,
          restrict_Ico_eq_sum_timeCell N_t hh_t, lintegral_sum_measure, tsum_fintype]

private lemma step4_temporal_slobodeckij {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t C_lip_t : ℝ} (hh_t : 0 < h_t) (hClt : 0 ≤ C_lip_t)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq_meas : Measurable q)
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s)
    (hlip_t : ∀ P ∈ Polynomial.degreeLE ℝ p_t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      |refTent1D u * P.eval u - refTent1D w * P.eval w| ≤
        C_lip_t * Real.sqrt (∫ s in Icc (0 : ℝ) 1, (P.eval s) ^ 2) * |u - w|) :
    eTimeSlobodeckijH14Sq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) (bubbleTestFun T h_t c) ≤
      ENNReal.ofReal ((C_lip_t ^ 2 + 32 * Real.sqrt 6) * h_t ^ (-(1 / 2 : ℝ))) *
        eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  let v := bubbleTestFun T h_t c
  have hv_meas : Measurable v := measurable_bubbleTestFun T h_t hc_poly
  let g (x : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((v (x, t) - v (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ))
  have hg_meas (x : EuclideanSpace ℝ (Fin 3)) : Measurable fun p : ℝ × ℝ ↦ g x p.1 p.2 :=
    ENNReal.measurable_ofReal.comp
      ((((hv_meas.comp (measurable_const.prodMk measurable_fst)).sub
        (hv_meas.comp (measurable_const.prodMk measurable_snd))).pow_const 2).div
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
          (3 / 2 : ℝ)))
  have hg_x_meas (i i' : Fin N_t) : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
        ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ := by
    have h3 : Measurable fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2 :=
      ENNReal.measurable_ofReal.comp
        ((((hv_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))).sub
          (hv_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const 2).div
          ((continuous_abs.measurable.comp
            ((measurable_snd.comp measurable_fst).sub measurable_snd)).pow_const (3 / 2 : ℝ)))
    exact h3.lintegral_prod_right'.lintegral_prod_right'
  have hsplit_x (x : EuclideanSpace ℝ (Fin 3)) :
      ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t), ∫⁻ τ in Ico 0 ((N_t : ℝ) * h_t), g x t τ =
        (∑ i : Fin N_t, ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
          ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) +
        (∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) := by
    rw [restrict_Ico_eq_sum_timeCell N_t hh_t, lintegral_sum_measure, tsum_fintype]
    have hinner (i : Fin N_t) :
        ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ, g x t τ ∂Measure.sum (fun i' : Fin N_t ↦
              volume.restrict (Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t))) =
          (∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) +
          ∑ i' ∈ Finset.univ.erase i,
            ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
              ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ := by
      have hpt (t : ℝ) :
          ∫⁻ τ, g x t τ ∂Measure.sum (fun i' : Fin N_t ↦
              volume.restrict (Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t))) =
            ∑ i' : Fin N_t,
              ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ := by
        rw [lintegral_sum_measure, tsum_fintype]
      simp_rw [hpt]
      rw [lintegral_finsetSum _ fun i' _ ↦ (hg_meas x).lintegral_prod_right',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hdiag_total :
      ∫⁻ x, (∑ i : Fin N_t, ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
          ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) ∂T.surfaceMeasure ≤
        ENNReal.ofReal (C_lip_t ^ 2 * h_t ^ (-(1 / 2 : ℝ))) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
    rw [eSpaceTimeL2NormSq_def,
      lintegral_spaceTime_eq_sum_cells T hh_t (g := fun z ↦ ENNReal.ofReal (q z ^ 2))
        (ENNReal.measurable_ofReal.comp (hq_meas.pow_const 2)),
      T.surfaceMeasure_def, lintegral_sum_measure, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [lintegral_finsetSum _ fun i _ ↦ hg_x_meas i i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [T.lintegral_patchMeasure k (hg_x_meas i i),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_interior_refTriangle.mono fun ξ hξ ↦ ?_)
    have h1 := mul_le_mul_right (temporal_diag_cell T hh_t hClt hc_poly hq_eq hlip_t k i hξ)
      (ENNReal.ofReal (T.jacobian k ξ))
    refine h1.trans_eq ?_; ring
  have hoff_total :
      ∫⁻ x, (∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ)
          ∂T.surfaceMeasure ≤
        ENNReal.ofReal (32 * Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ))) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
    have h1 : ∫⁻ x, (∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
          ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
            ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ)
          ∂T.surfaceMeasure ≤
        ENNReal.ofReal (32 * Real.sqrt 6 * h_t ^ (-(1 / 2 : ℝ))) *
          eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) v := by
      refine (lintegral_mono (temporal_offdiag_slice T hh_t hc_poly)).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eSpaceTimeL2NormSq_def]
      congr 1
      exact (lintegral_prod (fun z ↦ ENNReal.ofReal (v z ^ 2))
        (ENNReal.measurable_ofReal.comp (hv_meas.pow_const 2)).aemeasurable).symm
    exact h1.trans (mul_le_mul_right
      (eSpaceTimeL2NormSq_bubbleTestFun_le T hh_t hq_meas hc_poly hq_eq) _)
  rw [eTimeSlobodeckijH14Sq_def,
    show (fun x ↦ ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t), ∫⁻ τ in Ico 0 ((N_t : ℝ) * h_t),
        ENNReal.ofReal ((v (x, t) - v (x, τ)) ^ 2 / |t - τ| ^ (3 / 2 : ℝ))) =
      fun x ↦ (∑ i : Fin N_t, ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
        ∫⁻ τ in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) +
      (∑ i : Fin N_t, ∑ i' ∈ Finset.univ.erase i,
        ∫⁻ t in Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t),
          ∫⁻ τ in Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t), g x t τ) from
      funext hsplit_x,
    lintegral_add_left (Finset.measurable_sum _ fun i _ ↦ hg_x_meas i i)]
  refine (add_le_add hdiag_total hoff_total).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
end TemporalSlobodeckij

/-! ### 3. Scale-Free and Fixed-Horizon Discrete Inverse Inequalities -/

section MainInverseInequalities

/-- **Scale-free discrete `L^2`--`H^{-1/2, -1/4}` inverse inequality** on shape-regular surface
triangulations: for fixed polynomial bidegree `(p_s, p_t)` and positive shape-regularity bounds
`c_lip, c_J, C_J, c_sep, C_Ahl`, there exists `C_0 > 0` such that every
`q ∈ S_{h_s, h_t}^{p_s, p_t}` satisfies
`‖q‖_{L^2(Γ × I)} ≤ C_0 * (1 + h_s ^ (-1/2) + h_t ^ (-1/4)) * ‖q‖_{H^{-1/2, -1/4}(Γ × I)}`. -/
theorem exists_spaceTime_inverse_inequality_scaleFree (p_s p_t : ℕ)
    {c_lip c_J C_J c_sep C_Ahl : ℝ} (hc_lip : 0 < c_lip) (hc_J : 0 < c_J) (hC_J : 0 < C_J)
    (hc_sep : 0 < c_sep) (hC_Ahl : 0 < C_Ahl) :
    ∃ C_0 > 0, ∀ (N_s N_t : ℕ) (T : SurfaceTriangulation N_s),
      c_lip ≤ T.lipLower → c_J ≤ T.jacLower → T.jacUpper ≤ C_J →
      c_sep ≤ T.collarSep → T.ahlforsUpper ≤ C_Ahl →
      ∀ {h_t : ℝ}, 0 < h_t → ∀ {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        MemSpaceTimePolySpace T N_t h_t p_s p_t q →
        spaceTimeL2Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q ≤
          C_0 * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
            anisotropicHNeg12Neg14Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  classical
  obtain ⟨C_bub_s, hCs_pos, C_lip_s, hCls_nn, hbub_s_all⟩ :=
    exists_refTriangleBubble_poly_bounds p_s
  obtain ⟨C_bub_t, hCt_pos, C_lip_t, hClt_nn, hbub_t_all⟩ := exists_refTent1D_poly_bounds p_t
  let C₁ : ℝ := C_J * C_bub_s * C_bub_t / c_J
  let C_s : ℝ := 16 * C_J ^ 2 * C_lip_s ^ 2 / (c_J * c_lip ^ 3) + 32 * C_Ahl / c_sep
  let C_t : ℝ := C_lip_t ^ 2 + 32 * Real.sqrt 6
  let M : ℝ := max 1 (max C_s C_t)
  have hC₁_pos : 0 < C₁ := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₁ * Real.sqrt M, by positivity,
    fun N_s N_t T hlip hJl hJu hsep hAhl {h_t} hh_t {q} hq ↦ ?_⟩
  let I : Set ℝ := Ico 0 ((N_t : ℝ) * h_t)
  have hW_pos := T.meshWidth_pos
  rcases eq_or_lt_of_le (spaceTimeL2Norm_nonneg T.surfaceMeasure I q) with hq0 | hq_pos
  · rw [← hq0]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (anisotropicHNeg12Neg14Norm_nonneg T.surfaceMeasure I q)
  · have hq_L2 : MemLp q 2 (T.surfaceMeasure.prod (volume.restrict I)) :=
      memLp_two_of_memSpaceTimePolySpace hh_t hq
    let c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k i ↦ (hq.2.2 k i).choose
    have hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s :=
      fun k i ↦ (hq.2.2 k i).choose_spec.1
    have hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
        q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s :=
      fun k i ↦ (hq.2.2 k i).choose_spec.2
    let v := bubbleTestFun T h_t c
    have hv_meas : Measurable v := measurable_bubbleTestFun T h_t hc_poly
    have hq_fin : eSpaceTimeL2NormSq T.surfaceMeasure I q < ⊤ := by
      rw [eSpaceTimeL2NormSq_def]
      refine lt_of_eq_of_lt (lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm) ?_
      simpa only [hasFiniteIntegral_iff_eNorm] using hq_L2.integrable_sq.2
    have hJu_nn : 0 ≤ T.jacUpper := by
      by_cases hN : N_s = 0
      · exfalso
        have hσ0 : T.surfaceMeasure = 0 := by simp [SurfaceTriangulation.surfaceMeasure_def, hN]
        linarith [show spaceTimeL2Norm T.surfaceMeasure I q = 0 by
          simp [spaceTimeL2Norm_def, eSpaceTimeL2NormSq_def, hσ0]]
      · have h0 := T.jacobian_bounds ⟨0, Nat.pos_of_ne_zero hN⟩ (WithLp.toLp 2 ![0, 0])
          (mem_refTriangle_iff.mpr (by simp))
        exact le_trans T.jacLower_pos.le
          (le_of_mul_le_mul_right (h0.1.trans h0.2) (sq_pos_of_pos T.meshWidth_pos))
    have hC₁_mono : T.jacUpper * C_bub_s * C_bub_t / T.jacLower ≤ C₁ :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJu hCs_pos.le) hCt_pos.le)
        hc_J hJl
    have hCs_mono : 16 * T.jacUpper ^ 2 * C_lip_s ^ 2 / (T.jacLower * T.lipLower ^ 3) +
        32 * T.ahlforsUpper / T.collarSep ≤ C_s :=
      add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJu_nn hJu 2) (by norm_num)) (sq_nonneg _))
        (by positivity) (mul_le_mul hJl (pow_le_pow_left₀ hc_lip.le hlip 3) (by positivity)
          T.jacLower_pos.le))
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hAhl (by norm_num)) hc_sep hsep)
    have hstep1 := eSpaceTimeL2NormSq_bubbleTestFun_le T hh_t hq.1 hc_poly hq_eq
    have hstep3 : eSurfaceSlobodeckijH12Sq T.surfaceMeasure I v ≤
        ENNReal.ofReal (C_s * T.meshWidth⁻¹) * eSpaceTimeL2NormSq T.surfaceMeasure I q :=
      (step3_spatial_slobodeckij T hh_t hCls_nn hq.1 hc_poly hq_eq
        (fun p hp ↦ (hbub_s_all p hp).2)).trans <|
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCs_mono
          (inv_nonneg.mpr T.meshWidth_pos.le))) _
    have hstep4 := step4_temporal_slobodeckij T hh_t hClt_nn hq.1 hc_poly hq_eq
      (fun P hP ↦ (hbub_t_all P hP).2)
    have hv_eH_le : eAnisotropicH1214NormSq T.surfaceMeasure I v ≤
        ENNReal.ofReal (1 + C_s * T.meshWidth⁻¹ + C_t * h_t ^ (-(1 / 2 : ℝ))) *
          eSpaceTimeL2NormSq T.surfaceMeasure I q := by
      rw [eAnisotropicH1214NormSq_def]
      refine (add_le_add (add_le_add hstep1 hstep3) hstep4).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      change eSpaceTimeL2NormSq T.surfaceMeasure I q + _ + _ = _; ring
    have hv_mem : MemAnisotropicH1214 T.surfaceMeasure I v :=
      ⟨hv_meas, lt_of_le_of_lt hv_eH_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_fin)⟩
    have hv_L2 := memLp_two_of_memAnisotropicH1214 hv_mem
    have hqv_int := hq_L2.integrable_mul hv_L2
    have hstep2_enn : eSpaceTimeL2NormSq T.surfaceMeasure I q ≤
        ENNReal.ofReal C₁ *
          ∫⁻ z, ENNReal.ofReal (q z * v z) ∂(T.surfaceMeasure.prod (volume.restrict I)) :=
      (eSpaceTimeL2NormSq_le_bubbleTestFun_pairing T hh_t hCs_pos hCt_pos hq hc_poly hq_eq
        (fun p hp ↦ (hbub_s_all p hp).1) (fun P hP ↦ (hbub_t_all P hP).1)).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₁_mono) _)
    have hqv_ae_nn : ∀ᵐ z ∂(T.surfaceMeasure.prod (volume.restrict I)), 0 ≤ q z * v z := by
      have hneg_meas : Measurable fun z ↦ ENNReal.ofReal (-(q z * v z)) :=
        ENNReal.measurable_ofReal.comp ((hq.1.mul hv_meas).neg)
      have hzero : ∫⁻ z, ENNReal.ofReal (-(q z * v z))
          ∂(T.surfaceMeasure.prod (volume.restrict I)) = 0 := by
        rw [show I = Ico 0 ((N_t : ℝ) * h_t) from rfl,
          lintegral_spaceTime_eq_sum_cells T hh_t (g := fun z ↦ ENNReal.ofReal (-(q z * v z)))
            hneg_meas]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have hzero_cell : ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
            ∫⁻ s in Ico (0 : ℝ) 1,
              ENNReal.ofReal (-(q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
                v (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s))) = 0 := by
          have hm_cell : Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
              ENNReal.ofReal (T.jacobian k ξ) * ∫⁻ s in Ico (0 : ℝ) 1,
                ENNReal.ofReal (-(q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
                  v (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s))) :=
            (ENNReal.measurable_ofReal.comp (T.measurable_jacobian k)).mul
              ((hneg_meas.comp (((T.continuous_chart k).measurable.comp measurable_fst).prodMk
                (measurable_const.add
                  (measurable_const.mul measurable_snd)))).lintegral_prod_right')
          refine (lintegral_eq_zero_iff' hm_cell.aemeasurable).mpr ?_
          refine ae_interior_refTriangle.mono fun ξ hξ ↦ ?_
          have hinner0 : ∫⁻ s in Ico (0 : ℝ) 1,
              ENNReal.ofReal (-(q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
                v (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s))) = 0 := by
            have hpt : ∀ s ∈ Ico (0 : ℝ) 1,
                ENNReal.ofReal (-(q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
                  v (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s))) = 0 := fun s hs ↦ by
              rw [hq_eq k i ξ hξ s hs,
                show v (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) =
                    refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s from
                  bubbleTestFun_chart_apply T hh_t c k (interior_subset hξ) i hs,
                ENNReal.ofReal_eq_zero]
              have hnn : 0 ≤ refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2 :=
                mul_nonneg (mul_nonneg (refTriangleBubble_nonneg _) (refTent1D_nonneg _))
                  (sq_nonneg _)
              nlinarith
            rw [setLIntegral_congr_fun measurableSet_Ico hpt]; simp
          dsimp only; rw [hinner0, mul_zero]; rfl
        rw [hzero_cell, mul_zero]
      have hae0 := (lintegral_eq_zero_iff hneg_meas).mp hzero
      refine hae0.mono fun z hz ↦ ?_
      have hle0 : -(q z * v z) ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
      linarith
    have hqv_lint_eq :
        ∫⁻ z, ENNReal.ofReal (q z * v z) ∂(T.surfaceMeasure.prod (volume.restrict I)) =
        ENNReal.ofReal (∫ z, q z * v z ∂(T.surfaceMeasure.prod (volume.restrict I))) :=
      (ofReal_integral_eq_lintegral_ofReal hqv_int hqv_ae_nn).symm
    have hstep2_real : spaceTimeL2Norm T.surfaceMeasure I q ^ 2 ≤
        C₁ * |∫ z, q z * v z ∂(T.surfaceMeasure.prod (volume.restrict I))| := by
      rw [hqv_lint_eq, ← ENNReal.ofReal_mul hC₁_pos.le] at hstep2_enn
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep2_enn
      rw [ENNReal.toReal_ofReal (mul_nonneg hC₁_pos.le (integral_nonneg_of_ae hqv_ae_nn)),
        ← Real.sq_sqrt ENNReal.toReal_nonneg] at hreal
      rw [spaceTimeL2Norm_def]
      exact hreal.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC₁_pos.le)
    have hv_norm_le : anisotropicH1214Norm T.surfaceMeasure I v ≤
        Real.sqrt M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
          spaceTimeL2Norm T.surfaceMeasure I q := by
      have hfactor : 1 + C_s * T.meshWidth⁻¹ + C_t * h_t ^ (-(1 / 2 : ℝ)) ≤
          M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) ^ 2 := by
        have hM1 : 1 ≤ M := le_max_left _ _
        have hMs : C_s ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have hMt : C_t ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        have hsq_s : (T.meshWidth ^ (-(1 / 2 : ℝ))) ^ 2 = T.meshWidth⁻¹ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hW_pos.le,
            show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        have hsq_t : (h_t ^ (-(1 / 4 : ℝ))) ^ 2 = h_t ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_t.le]; norm_num
        have h1 : 1 + T.meshWidth⁻¹ + h_t ^ (-(1 / 2 : ℝ)) ≤
            (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) ^ 2 := by
          have ha : 0 ≤ T.meshWidth ^ (-(1 / 2 : ℝ)) := by positivity
          have hb : 0 ≤ h_t ^ (-(1 / 4 : ℝ)) := by positivity
          nlinarith [hsq_s, hsq_t]
        have h2 : 1 + C_s * T.meshWidth⁻¹ + C_t * h_t ^ (-(1 / 2 : ℝ)) ≤
            M * (1 + T.meshWidth⁻¹ + h_t ^ (-(1 / 2 : ℝ))) := by
          have hs_nn : 0 ≤ T.meshWidth⁻¹ := by positivity
          have ht_nn : 0 ≤ h_t ^ (-(1 / 2 : ℝ)) := by positivity
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 hM_pos.le)
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_fin.ne) hv_eH_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
      rw [anisotropicH1214Norm_def, spaceTimeL2Norm_def]
      calc Real.sqrt (eAnisotropicH1214NormSq T.surfaceMeasure I v).toReal
          ≤ Real.sqrt ((1 + C_s * T.meshWidth⁻¹ + C_t * h_t ^ (-(1 / 2 : ℝ))) *
              (eSpaceTimeL2NormSq T.surfaceMeasure I q).toReal) := Real.sqrt_le_sqrt hreal
        _ ≤ Real.sqrt (M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) ^ 2 *
              (eSpaceTimeL2NormSq T.surfaceMeasure I q).toReal) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg)
        _ = Real.sqrt M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
              Real.sqrt (eSpaceTimeL2NormSq T.surfaceMeasure I q).toReal := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hM_pos.le,
              Real.sqrt_sq (by positivity)]
    have hcomb : spaceTimeL2Norm T.surfaceMeasure I q * spaceTimeL2Norm T.surfaceMeasure I q ≤
        (C₁ * Real.sqrt M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
          anisotropicHNeg12Neg14Norm T.surfaceMeasure I q) *
          spaceTimeL2Norm T.surfaceMeasure I q :=
      calc spaceTimeL2Norm T.surfaceMeasure I q * spaceTimeL2Norm T.surfaceMeasure I q
          = spaceTimeL2Norm T.surfaceMeasure I q ^ 2 := (sq _).symm
        _ ≤ C₁ * |∫ z, q z * v z ∂(T.surfaceMeasure.prod (volume.restrict I))| := hstep2_real
        _ ≤ C₁ * (anisotropicHNeg12Neg14Norm T.surfaceMeasure I q *
              anisotropicH1214Norm T.surfaceMeasure I v) :=
            mul_le_mul_of_nonneg_left
              (abs_integral_mul_le_anisotropicHNeg12Neg14Norm hq_L2 hv_mem) hC₁_pos.le
        _ ≤ C₁ * (anisotropicHNeg12Neg14Norm T.surfaceMeasure I q *
              (Real.sqrt M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
                spaceTimeL2Norm T.surfaceMeasure I q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm_le
              (anisotropicHNeg12Neg14Norm_nonneg _ _ _)) hC₁_pos.le
        _ = (C₁ * Real.sqrt M * (1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
              anisotropicHNeg12Neg14Norm T.surfaceMeasure I q) *
              spaceTimeL2Norm T.surfaceMeasure I q := by ring
    exact le_of_mul_le_mul_right hcomb hq_pos

/-- **Fixed-horizon discrete `L^2`--`H^{-1/2, -1/4}` inverse inequality** on shape-regular surface
triangulations: whenever `0 < h_t ≤ T_max`, the `+ 1` term is absorbed via
`1 ≤ T_max ^ (1/4) * h_t ^ (-1/4)`, yielding
`‖q‖_{L^2(Γ × I)} ≤ C_inv * (h_s ^ (-1/2) + h_t ^ (-1/4)) * ‖q‖_{H^{-1/2, -1/4}(Γ × I)}`. -/
theorem exists_spaceTime_inverse_inequality_fixedHorizon (p_s p_t : ℕ)
    {c_lip c_J C_J c_sep C_Ahl T_max : ℝ} (hc_lip : 0 < c_lip) (hc_J : 0 < c_J) (hC_J : 0 < C_J)
    (hc_sep : 0 < c_sep) (hC_Ahl : 0 < C_Ahl) (hT_max : 0 < T_max) :
    ∃ C_inv > 0, ∀ (N_s N_t : ℕ) (T : SurfaceTriangulation N_s),
      c_lip ≤ T.lipLower → c_J ≤ T.jacLower → T.jacUpper ≤ C_J →
      c_sep ≤ T.collarSep → T.ahlforsUpper ≤ C_Ahl →
      ∀ {h_t : ℝ}, 0 < h_t → h_t ≤ T_max → ∀ {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        MemSpaceTimePolySpace T N_t h_t p_s p_t q →
        spaceTimeL2Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q ≤
          C_inv * (T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
            anisotropicHNeg12Neg14Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  obtain ⟨C_0, hC_0, hscale⟩ :=
    exists_spaceTime_inverse_inequality_scaleFree p_s p_t hc_lip hc_J hC_J hc_sep hC_Ahl
  refine ⟨C_0 * (1 + T_max ^ (1 / 4 : ℝ)), by positivity,
    fun N_s N_t T hlip hJl hJu hsep hAhl {h_t} hh_t hht_max {q} hq ↦ ?_⟩
  have hW_pos := T.meshWidth_pos
  have h1_le : (1 : ℝ) ≤ T_max ^ (1 / 4 : ℝ) * h_t ^ (-(1 / 4 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hh_t.le hht_max (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (by positivity : 0 ≤ h_t ^ (-(1 / 4 : ℝ)))
    rwa [← Real.rpow_add hh_t, add_neg_cancel, Real.rpow_zero] at hmul
  have hsum : 1 + T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ)) ≤
      (1 + T_max ^ (1 / 4 : ℝ)) * (T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) := by
    have : 0 ≤ T.meshWidth ^ (-(1 / 2 : ℝ)) := by positivity
    have : 0 ≤ T_max ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  exact (hscale N_s N_t T hlip hJl hJu hsep hAhl hh_t hq).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC_0.le)
      (anisotropicHNeg12Neg14Norm_nonneg _ _ _)).trans_eq (by ring)

end MainInverseInequalities

/-! ### 4. Rescaled Unit-Cube Triangulation and Sharpness of the Horizon Bound -/

section Sharpness

/-- Rescaled 12-triangle surface triangulation of `∂([0, R]^3)` (`R > 0`) obtained by dilating
`unitCubeSurfaceTriangulation 1 le_rfl` by `R`, preserving all dimensionless shape-regularity
constants (`lipLower = lipUpper = jacLower = jacUpper = 1`, `collarSep = 1 / 6`,
`ahlforsUpper = 24`) with `meshWidth = R`. -/
noncomputable def scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    SurfaceTriangulation 12 :=
  let T₁ := unitCubeSurfaceTriangulation 1 (le_refl 1)
  { meshWidth := R, meshWidth_pos := hR, chart := fun k ξ ↦ R • T₁.chart k ξ
    continuous_chart := fun k ↦ (T₁.continuous_chart k).const_smul R
    jacobian := fun _ _ ↦ R ^ 2, measurable_jacobian := fun _ ↦ measurable_const
    lipLower := 1, lipUpper := 1, lipLower_pos := zero_lt_one
    chart_biLipschitz := fun k ξ hξ η hη ↦ by
      have hbi := T₁.chart_biLipschitz k ξ hξ η hη
      simp only [T₁, lipLower_unitCubeSurfaceTriangulation, lipUpper_unitCubeSurfaceTriangulation,
        meshWidth_unitCubeSurfaceTriangulation, Nat.cast_one, div_one, one_mul] at hbi
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, le_antisymm hbi.2 hbi.1, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    jacLower := 1, jacUpper := 1, jacLower_pos := zero_lt_one
    jacobian_bounds := fun _ _ _ ↦ by simp
    patch_interior_disjoint := fun {k k'} hne ↦ by
      rw [Set.disjoint_left]; rintro _ ⟨ξ, hξ, rfl⟩ ⟨η, hη, heq⟩
      exact Set.disjoint_left.mp (T₁.patch_interior_disjoint hne) ⟨ξ, hξ, rfl⟩
        ⟨η, hη, (smul_right_injective _ hR.ne' heq.symm).symm⟩
    collarSep := 1 / 6, collarSep_pos := by positivity
    collar_separation := fun {k k'} hne ξ hξ η hη ↦ by
      have hsep := T₁.collar_separation hne ξ hξ η hη
      simp only [T₁, collarSep_unitCubeSurfaceTriangulation, meshWidth_unitCubeSurfaceTriangulation,
        Nat.cast_one, div_one, mul_one] at hsep
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
    ahlforsUpper := 24, ahlforsUpper_pos := by positivity
    ahlfors_upper := fun x {r} hr ↦ by
      have hpre (k : Fin 12) :
          trianglePatchMeasure (fun ξ ↦ R • T₁.chart k ξ) (fun _ ↦ R ^ 2) (Metric.ball x r) =
            ENNReal.ofReal (R ^ 2) * T₁.patchMeasure k (Metric.ball (R⁻¹ • x) (r / R)) := by
        have hm : Measurable fun ξ ↦ R • T₁.chart k ξ :=
          ((T₁.continuous_chart k).const_smul R).measurable
        rw [trianglePatchMeasure_def, Measure.map_apply hm Metric.isOpen_ball.measurableSet,
          withDensity_apply _ (Metric.isOpen_ball.measurableSet.preimage hm),
          Measure.restrict_restrict (Metric.isOpen_ball.measurableSet.preimage hm), inter_comm,
          setLIntegral_const, T₁.patchMeasure_apply k Metric.isOpen_ball.measurableSet]
        simp only [T₁, jacobian_unitCubeSurfaceTriangulation, Nat.cast_one, div_one, one_pow,
          ENNReal.ofReal_one, setLIntegral_const, one_mul]
        congr 2; ext ξ; simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_eq_norm]
        refine and_congr_right fun _ ↦ ?_
        have hnorm : ‖R • T₁.chart k ξ - x‖ = R * ‖T₁.chart k ξ - R⁻¹ • x‖ := by
          rw [show R • T₁.chart k ξ - x = R • (T₁.chart k ξ - R⁻¹ • x) by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul],
            norm_smul, Real.norm_of_nonneg hR.le]
        rw [hnorm, lt_div_iff₀ hR, mul_comm]
      rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet, tsum_fintype]
      simp_rw [hpre, ← Finset.mul_sum]
      have hsum1 : ∑ k : Fin 12, T₁.patchMeasure k (Metric.ball (R⁻¹ • x) (r / R)) ≤
          ENNReal.ofReal (24 * (r / R) ^ 2) := by
        have h := T₁.surfaceMeasure_ball_le (R⁻¹ • x) (div_pos hr hR)
        rwa [T₁.surfaceMeasure_def, Measure.sum_apply _ Metric.isOpen_ball.measurableSet,
          tsum_fintype, ahlforsUpper_unitCubeSurfaceTriangulation 1 (le_refl 1)] at h
      calc ENNReal.ofReal (R ^ 2) * ∑ k : Fin 12, T₁.patchMeasure k (Metric.ball (R⁻¹ • x) (r / R))
          ≤ ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (24 * (r / R) ^ 2) := mul_le_mul_right hsum1 _
        _ = ENNReal.ofReal (24 * r ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg R)]; congr 1; field_simp [hR.ne'] }

@[simp, grind =] theorem meshWidth_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).meshWidth = R := rfl

@[simp, grind =] theorem lipLower_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).lipLower = 1 := rfl

@[simp, grind =] theorem lipUpper_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).lipUpper = 1 := rfl

@[simp, grind =] theorem jacLower_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).jacLower = 1 := rfl

@[simp, grind =] theorem jacUpper_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).jacUpper = 1 := rfl

@[simp, grind =] theorem collarSep_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).collarSep = 1 / 6 := rfl

@[simp, grind =] theorem ahlforsUpper_scaledUnitCubeSurfaceTriangulation {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).ahlforsUpper = 24 := rfl

@[simp, grind =] theorem surfaceMeasure_real_univ_scaledUnitCubeSurfaceTriangulation
    {R : ℝ} (hR : 0 < R) :
    (scaledUnitCubeSurfaceTriangulation hR).surfaceMeasure.real univ = 6 * R ^ 2 := by
  let T := scaledUnitCubeSurfaceTriangulation hR
  have hpatch (k : Fin 12) : T.patchMeasure k univ = ENNReal.ofReal (R ^ 2 / 2) := by
    rw [T.patchMeasure_apply k MeasurableSet.univ, preimage_univ, inter_univ]
    change ∫⁻ _ in refTriangle, ENNReal.ofReal (R ^ 2) = _
    rw [setLIntegral_const, volume_refTriangle, ← ENNReal.ofReal_mul (sq_nonneg R)]; congr 1; ring
  have hsurf : T.surfaceMeasure univ = ENNReal.ofReal (6 * R ^ 2) := by
    rw [T.surfaceMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp_rw [hpatch]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
  rw [Measure.real, hsurf, ENNReal.toReal_ofReal (by positivity)]

/-- **Sharpness counterexample**: without a finite upper bound on `h_t` (or the `+ 1` term in
`exists_spaceTime_inverse_inequality_scaleFree`), NO uniform constant `C_inv` satisfies
`‖q‖_{L^2} ≤ C_inv * (h_s ^ (-1/2) + h_t ^ (-1/4)) * ‖q‖_{H^{-1/2, -1/4}}` across all
shape-regular triangulations with fixed constants `lipLower = 1`, `jacLower = jacUpper = 1`,
`collarSep = 1 / 6`, `ahlforsUpper = 24`. -/
theorem not_exists_uniform_spaceTime_inverse_without_horizon (p_s p_t : ℕ) :
    ¬ ∃ C_inv : ℝ, ∀ (N_s N_t : ℕ) (T : SurfaceTriangulation N_s),
      1 ≤ T.lipLower → 1 ≤ T.jacLower → T.jacUpper ≤ 1 →
      (1 / 6 : ℝ) ≤ T.collarSep → T.ahlforsUpper ≤ 24 →
      ∀ {h_t : ℝ}, 0 < h_t → ∀ {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        MemSpaceTimePolySpace T N_t h_t p_s p_t q →
        spaceTimeL2Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q ≤
          C_inv * (T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) *
            anisotropicHNeg12Neg14Norm T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  rintro ⟨C_inv, hC⟩
  let M : ℝ := max C_inv 0; let R : ℝ := (2 * M + 1) ^ 2
  have hM_nn : 0 ≤ M := le_max_right C_inv 0; have hR_pos : 0 < R := by positivity
  let T := scaledUnitCubeSurfaceTriangulation hR_pos
  let h_t : ℝ := R ^ 2; have hh_t : 0 < h_t := sq_pos_of_pos hR_pos
  let S_surf : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ k : Fin 12, T.chart k '' refTriangle
  have hS_meas : MeasurableSet S_surf :=
    MeasurableSet.iUnion fun k ↦
      (isCompact_refTriangle.image (T.continuous_chart k)).isClosed.measurableSet
  let q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ :=
    (S_surf ×ˢ Ico 0 ((1 : ℕ) * h_t)).indicator (fun _ ↦ (1 : ℝ))
  have h1_poly : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.C 1, by simp [MvPolynomial.mem_restrictTotalDegree], fun _ ↦ by simp⟩
  have hq_mem : MemSpaceTimePolySpace T 1 h_t p_s p_t q := by
    refine ⟨measurable_const.indicator (hS_meas.prod measurableSet_Ico),
      fun x t hxt ↦ indicator_of_notMem (fun h ↦ by
        rw [mem_prod] at h; exact hxt.elim (fun hx ↦ hx h.1) (fun ht ↦ ht h.2)) _,
      fun k i ↦ ?_⟩
    let c : Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun d _ ↦ if d.1 = 0 then 1 else 0
    refine ⟨c, fun d ↦ by
        by_cases hd : d.1 = 0
        · simp only [c, hd, ↓reduceIte]; exact h1_poly
        · simp only [c, hd, ↓reduceIte]; exact Submodule.zero_mem _,
      fun ξ hξ s hs ↦ ?_⟩
    have hi0 : i.1 = 0 := by omega
    have ht_mem : (i.1 : ℝ) * h_t + h_t * s ∈ Ico 0 ((1 : ℕ) * h_t) := by
      rw [hi0]; simp only [Nat.cast_one, one_mul, CharP.cast_eq_zero, zero_mul, zero_add, mem_Ico]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hx_mem : T.chart k ξ ∈ S_surf := mem_iUnion.mpr ⟨k, ξ, interior_subset hξ, rfl⟩
    rw [show q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = 1 from
      indicator_of_mem (mk_mem_prod hx_mem ht_mem) _,
      Finset.sum_eq_single (⟨0, Nat.zero_lt_succ p_t⟩ : Fin (p_t + 1))]
    · simp [c]
    · intro d _ hd
      simp only [c, show d.1 ≠ 0 from fun h ↦ hd (Fin.ext h), ↓reduceIte, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hq_ae_one : q =ᵐ[T.surfaceMeasure.prod (volume.restrict (Ico 0 ((1 : ℕ) * h_t)))]
      fun _ ↦ (1 : ℝ) := by
    have hsurf_ae : ∀ᵐ x ∂T.surfaceMeasure, x ∈ S_surf := by
      rw [T.surfaceMeasure_def, Measure.ae_sum_iff]
      exact fun k ↦ (ae_iff.mpr (T.patchMeasure_compl_image_eq_zero k)).mono fun x hx ↦
        mem_iUnion.mpr ⟨k, hx⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsurf_ae,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)] with z hzx hzt
    exact indicator_of_mem (mk_mem_prod hzx hzt) _
  have hL2_eq : spaceTimeL2Norm T.surfaceMeasure (Ico 0 ((1 : ℕ) * h_t)) q =
      Real.sqrt (6 * R ^ 2 * h_t) := by
    have h1 : eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((1 : ℕ) * h_t)) q =
        eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((1 : ℕ) * h_t)) (fun _ ↦ (1 : ℝ)) :=
      lintegral_congr_ae (hq_ae_one.mono fun z hz ↦ by dsimp; rw [hz])
    rw [spaceTimeL2Norm_def, h1, ← spaceTimeL2Norm_def,
      spaceTimeL2Norm_const T.surfaceMeasure (by positivity) 1,
      surfaceMeasure_real_univ_scaledUnitCubeSurfaceTriangulation hR_pos]; simp
  have hdual_eq : anisotropicHNeg12Neg14Norm T.surfaceMeasure (Ico 0 ((1 : ℕ) * h_t)) q =
      Real.sqrt (6 * R ^ 2 * h_t) := by
    rw [anisotropicHNeg12Neg14Norm_congr_ae hq_ae_one,
      anisotropicHNeg12Neg14Norm_const T.surfaceMeasure (by positivity) 1,
      surfaceMeasure_real_univ_scaledUnitCubeSurfaceTriangulation hR_pos]; simp
  have hbd := hC 12 1 T le_rfl le_rfl le_rfl le_rfl le_rfl hh_t hq_mem
  rw [hL2_eq, hdual_eq] at hbd
  have h1 : (1 : ℝ) ≤ C_inv * (T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ))) :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) (Real.sqrt_pos.mpr (by positivity))
  have hpow_eq : T.meshWidth ^ (-(1 / 2 : ℝ)) + h_t ^ (-(1 / 4 : ℝ)) = 2 / (2 * M + 1) := by
    have hM1 : 0 < 2 * M + 1 := by positivity
    have hR_half : R ^ (-(1 / 2 : ℝ)) = (2 * M + 1)⁻¹ := by
      dsimp only [R]; rw [← Real.rpow_natCast (2 * M + 1) 2, ← Real.rpow_mul hM1.le,
        show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hht_quart : h_t ^ (-(1 / 4 : ℝ)) = (2 * M + 1)⁻¹ := by
      dsimp only [h_t, R]; rw [← pow_mul, ← Real.rpow_natCast (2 * M + 1) (2 * 2),
        ← Real.rpow_mul hM1.le, show ((2 * 2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [meshWidth_scaledUnitCubeSurfaceTriangulation hR_pos, hR_half, hht_quart]; ring
  rw [hpow_eq] at h1
  have h2 : C_inv * (2 / (2 * M + 1)) ≤ M * (2 / (2 * M + 1)) :=
    mul_le_mul_of_nonneg_right (le_max_left C_inv 0) (by positivity)
  have h3 : M * (2 / (2 * M + 1)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
  linarith
end Sharpness
end BoundaryElement
end
