module

public import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.CayleyTransfer
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Green.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# The Sharp Poincaré Isoperimetric Inequality

Proof of the sharp curvature-`-κ` ($\kappa > 0$) hyperbolic isoperimetric inequality
$4 \pi A + \kappa A^2 \le L^2$ for Jordan domains bounded by simple closed absolutely continuous
curves in both the Poincaré upper half-plane model $\mathbb{H}$ and the Poincaré unit disc model
$\mathbb{D}$, together with the finite multi-component boundary generalization.

## Main declarations

* `UpperHalfPlane.poincareAreaMeasure_filledHull_sdiff_lt_top`
* `UpperHalfPlane.poincare_isoperimetric`
* `Complex.poincareAreaMeasure_filledHull_sdiff_lt_top`
* `Complex.poincare_isoperimetric_disc`
* `UpperHalfPlane.poincare_isoperimetric_of_measure_le_sum`
* `UpperHalfPlane.poincare_isoperimetric_of_subset_iUnion`
* `Complex.poincare_isoperimetric_disc_of_measure_le_sum`
* `Complex.poincare_isoperimetric_disc_of_subset_iUnion`

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped NNReal ENNReal

/-! ### Exact vertical trigonometric integral -/

section VerticalIntegral

private lemma integral_one_div_sub_cos {k : ℝ} (hk : 1 < k) :
    ∫ θ in (0 : ℝ)..Real.pi, (k - Real.cos θ)⁻¹ = Real.pi / Real.sqrt (k ^ 2 - 1) := by
  set s := Real.sqrt (k ^ 2 - 1)
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr hk2
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hk1' : 0 < k + 1 := by linarith
  set a₁ := Real.sqrt ((k + 1) / (k - 1))
  set a₂ := Real.sqrt ((k - 1) / (k + 1))
  have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr (div_pos hk1' hk1)
  have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr (div_pos hk1 hk1')
  have ha₁_sq : a₁ ^ 2 = (k + 1) / (k - 1) := Real.sq_sqrt (div_nonneg hk1'.le hk1.le)
  have ha₂_sq : a₂ ^ 2 = (k - 1) / (k + 1) := Real.sq_sqrt (div_nonneg hk1.le hk1'.le)
  have ha₁s : a₁ / s = (k - 1)⁻¹ := by
    have hsq : (a₁ / s) ^ 2 = ((k - 1)⁻¹) ^ 2 := by
      rw [div_pow, ha₁_sq, Real.sq_sqrt hk2.le]
      field_simp
      ring
    exact (sq_eq_sq₀ (div_nonneg ha₁.le hs.le) (inv_nonneg.mpr hk1.le)).mp hsq
  have ha₂s : a₂ / s = (k + 1)⁻¹ := by
    have hsq : (a₂ / s) ^ 2 = ((k + 1)⁻¹) ^ 2 := by
      rw [div_pow, ha₂_sq, Real.sq_sqrt hk2.le]
      field_simp
      ring
    exact (sq_eq_sq₀ (div_nonneg ha₂.le hs.le) (inv_nonneg.mpr hk1'.le)).mp hsq
  have hcos_ne_zero : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), Real.cos (φ / 2) ≠ 0 := by
    intro φ hφ
    rw [uIcc_of_le (by positivity)] at hφ
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> linarith [Real.pi_pos, hφ.1, hφ.2]
  have hcont_sub : Continuous fun θ : ℝ ↦ (k - Real.cos θ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ ↦ (sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one θ) hk)).ne'
  have hcont_add : Continuous fun θ : ℝ ↦ (k + Real.cos θ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hder₁ : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ (2 / s) * Real.arctan (a₁ * Real.tan (t / 2)))
        (k - Real.cos φ)⁻¹ φ := by
    intro φ hφ
    have hcos := hcos_ne_zero φ hφ
    have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2))
        ((Real.cos (φ / 2) ^ 2)⁻¹ * (1 / 2)) φ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_tan hcos).comp φ ((hasDerivAt_id φ).div_const 2)
    have hcomp := ((Real.hasDerivAt_arctan (a₁ * Real.tan (φ / 2))).comp φ
      (htan.const_mul a₁)).const_mul (2 / s)
    refine hcomp.congr_deriv ?_
    have hkcos : k - Real.cos φ ≠ 0 :=
      (sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one φ) hk)).ne'
    have hcos_two : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      linarith [Real.cos_sq_add_sin_sq (φ / 2)]
    have hcs1 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (φ / 2)
    have h2s : (2 / s) * (1 / (1 + (a₁ * Real.tan (φ / 2)) ^ 2) *
        (a₁ * ((Real.cos (φ / 2) ^ 2)⁻¹ * (1 / 2)))) =
        (a₁ / s) / ((1 + (a₁ * Real.tan (φ / 2)) ^ 2) * Real.cos (φ / 2) ^ 2) := by
      field_simp [hcos, hs.ne']
    have hden_eq : (1 + (a₁ * Real.tan (φ / 2)) ^ 2) * Real.cos (φ / 2) ^ 2 =
        (k - Real.cos φ) / (k - 1) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos, hk1.ne']
      rw [ha₁_sq]
      field_simp [hk1.ne']
      nlinarith [hcos_two, hcs1]
    rw [h2s, hden_eq, ha₁s]
    field_simp [hk1.ne', hkcos]
  have hder₂ : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ (2 / s) * Real.arctan (a₂ * Real.tan (t / 2)))
        (k + Real.cos φ)⁻¹ φ := by
    intro φ hφ
    have hcos := hcos_ne_zero φ hφ
    have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2))
        ((Real.cos (φ / 2) ^ 2)⁻¹ * (1 / 2)) φ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_tan hcos).comp φ ((hasDerivAt_id φ).div_const 2)
    have hcomp := ((Real.hasDerivAt_arctan (a₂ * Real.tan (φ / 2))).comp φ
      (htan.const_mul a₂)).const_mul (2 / s)
    refine hcomp.congr_deriv ?_
    have hkcos : k + Real.cos φ ≠ 0 := by linarith [Real.neg_one_le_cos φ]
    have hcos_two : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      linarith [Real.cos_sq_add_sin_sq (φ / 2)]
    have hcs1 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (φ / 2)
    have h2s : (2 / s) * (1 / (1 + (a₂ * Real.tan (φ / 2)) ^ 2) *
        (a₂ * ((Real.cos (φ / 2) ^ 2)⁻¹ * (1 / 2)))) =
        (a₂ / s) / ((1 + (a₂ * Real.tan (φ / 2)) ^ 2) * Real.cos (φ / 2) ^ 2) := by
      field_simp [hcos, hs.ne']
    have hden_eq : (1 + (a₂ * Real.tan (φ / 2)) ^ 2) * Real.cos (φ / 2) ^ 2 =
        (k + Real.cos φ) / (k + 1) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos, hk1'.ne']
      rw [ha₂_sq]
      field_simp [hk1'.ne']
      nlinarith [hcos_two, hcs1]
    rw [h2s, hden_eq, ha₂s]
    field_simp [hk1'.ne', hkcos]
  have hI₁ : ∫ θ in (0 : ℝ)..(Real.pi / 2), (k - Real.cos θ)⁻¹ = (2 / s) * Real.arctan a₁ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder₁ (hcont_sub.intervalIntegrable _ _),
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one, zero_div,
      Real.tan_zero, mul_zero, Real.arctan_zero, mul_zero, sub_zero]
  have hI₂ : ∫ θ in (Real.pi / 2)..Real.pi, (k - Real.cos θ)⁻¹ = (2 / s) * Real.arctan a₂ := by
    have hsub : ∫ θ in (Real.pi / 2)..Real.pi, (k - Real.cos θ)⁻¹ =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (k + Real.cos φ)⁻¹ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun θ ↦ (k - Real.cos θ)⁻¹) Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        Real.cos_pi_sub, sub_neg_eq_add] at hc
      exact hc.symm
    rw [hsub,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder₂ (hcont_add.intervalIntegrable _ _),
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one, zero_div,
      Real.tan_zero, mul_zero, Real.arctan_zero, mul_zero, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_sub.intervalIntegrable 0 (Real.pi / 2))
    (hcont_sub.intervalIntegrable (Real.pi / 2) Real.pi), hI₁, hI₂]
  have ha₂_inv : a₂ = a₁⁻¹ := by
    rw [← Real.sqrt_inv ((k + 1) / (k - 1)), inv_div]
  rw [ha₂_inv, Real.arctan_inv_of_pos ha₁]
  ring

private lemma integral_sin_sq_div_sub_cos {k : ℝ} (hk : 1 < k) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (k - Real.cos θ) =
      Real.pi * (k - Real.sqrt (k ^ 2 - 1)) := by
  have hcont_inv : Continuous fun θ : ℝ ↦ (k - Real.cos θ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ ↦ (sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one θ) hk)).ne'
  have hsplit : (fun θ : ℝ ↦ Real.sin θ ^ 2 / (k - Real.cos θ)) =
      fun θ ↦ (k + Real.cos θ) - (k ^ 2 - 1) * (k - Real.cos θ)⁻¹ := by
    ext θ
    have hkcos : k - Real.cos θ ≠ 0 :=
      (sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one θ) hk)).ne'
    have hcs := Real.cos_sq_add_sin_sq θ
    field_simp
    linarith
  rw [hsplit, intervalIntegral.integral_sub
    (f := fun θ ↦ k + Real.cos θ) (g := fun θ ↦ (k ^ 2 - 1) * (k - Real.cos θ)⁻¹)
    ((continuous_const.add Real.continuous_cos).intervalIntegrable _ _)
    ((hcont_inv.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun _ ↦ k) (g := Real.cos)
      (continuous_const.intervalIntegrable _ _) (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    integral_cos, Real.sin_pi, Real.sin_zero, sub_self, add_zero,
    intervalIntegral.integral_const_mul, integral_one_div_sub_cos hk]
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (k ^ 2 - 1) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt hk2.le
  have hne : Real.sqrt (k ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hk2).ne'
  have hdiv : (k ^ 2 - 1) / Real.sqrt (k ^ 2 - 1) = Real.sqrt (k ^ 2 - 1) :=
    (div_eq_iff hne).mpr (by rw [← sq, hsq])
  calc Real.pi * k - (k ^ 2 - 1) * (Real.pi / Real.sqrt (k ^ 2 - 1))
      = Real.pi * (k - (k ^ 2 - 1) / Real.sqrt (k ^ 2 - 1)) := by ring
    _ = Real.pi * (k - Real.sqrt (k ^ 2 - 1)) := by rw [hdiv]

private lemma integral_vertical_profile {c R : ℝ} (hR : 0 < R) (hRc : R < c) :
    ∫ s in (c - R)..(c + R), Real.sqrt (1 - ((c - s) / R) ^ 2) / s =
      Real.pi * (c / R - Real.sqrt ((c / R) ^ 2 - 1)) := by
  have hφ_cont : ContinuousOn (fun θ : ℝ ↦ c - R * Real.cos θ) (uIcc 0 Real.pi) := by
    fun_prop
  have hφ_der : ∀ θ ∈ Ioo (min 0 Real.pi) (max 0 Real.pi),
      HasDerivAt (fun t : ℝ ↦ c - R * Real.cos t) (R * Real.sin θ) θ := by
    intro θ _
    simpa [Pi.sub_def] using (hasDerivAt_const θ c).sub ((Real.hasDerivAt_cos θ).const_mul R)
  have hφ_nn : ∀ θ ∈ Ioo (min 0 Real.pi) (max 0 Real.pi), 0 ≤ R * Real.sin θ := by
    intro θ hθ
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
    exact mul_nonneg hR.le (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩)
  have hch := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := fun θ : ℝ ↦ c - R * Real.cos θ) (f' := fun θ : ℝ ↦ R * Real.sin θ)
    (g := fun s : ℝ ↦ Real.sqrt (1 - ((c - s) / R) ^ 2) / s)
    hφ_cont hφ_der hφ_nn
  simp only [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one, sub_neg_eq_add] at hch
  rw [← hch]
  have hk : 1 < c / R := (one_lt_div hR).mpr hRc
  rw [← integral_sin_sq_div_sub_cos hk]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsub : (c - (c - R * Real.cos θ)) / R = Real.cos θ := by
    field_simp [hR.ne']
    ring
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  have hden : c - R * Real.cos θ = R * (c / R - Real.cos θ) := by
    field_simp [hR.ne']
  rw [Function.comp_apply, smul_eq_mul, hsub, h1c, Real.sqrt_sq hsin_nn, hden]
  have hne : c / R - Real.cos θ ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one θ) hk)).ne'
  field_simp [hR.ne', hne]

end VerticalIntegral

/-! ### Single-curve sharp Poincaré isoperimetric inequality -/

section SingleCurve

private lemma poincare_isoperimetric_one_aux {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b))
    (hUHP : ∀ t ∈ uIcc a b, γ t ∈ UpperHalfPlane.upperHalfPlaneSet) :
    let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    UpperHalfPlane.poincareAreaMeasure 1 D < ⊤ ∧
      4 * Real.pi * (UpperHalfPlane.poincareAreaMeasure 1 D).toReal +
          (UpperHalfPlane.poincareAreaMeasure 1 D).toReal ^ 2 ≤
        UpperHalfPlane.poincareLength 1 γ a b ^ 2 := by
  intro D
  set C := γ '' uIcc a b
  have hCc : IsCompact C := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hCne : C.Nonempty := ⟨γ a, mem_image_of_mem γ left_mem_uIcc⟩
  have hC_sub : C ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    rintro _ ⟨t, ht, rfl⟩
    exact hUHP t ht
  obtain ⟨z_min, hz_min, hmin⟩ := hCc.exists_isMinOn hCne Complex.continuous_im.continuousOn
  obtain ⟨z_max, hz_max, hmax⟩ := hCc.exists_isMaxOn hCne Complex.continuous_im.continuousOn
  set m := z_min.im
  set M := z_max.im
  have hm_pos : 0 < m := hC_sub hz_min
  have hmM : m ≤ M := hmin hz_max
  have hC_slab : C ⊆ {z : ℂ | m ≤ z.im ∧ z.im ≤ M} :=
    fun z hz ↦ ⟨hmin hz, hmax hz⟩
  have hconv_slab : closedConvexHull ℝ C ⊆ {z : ℂ | m ≤ z.im ∧ z.im ≤ M} :=
    closedConvexHull_min hC_slab
      ((convex_halfSpace_im_ge m).inter (convex_halfSpace_im_le M))
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  have hfilled_slab : TauCeti.filledHull C ⊆ {z : ℂ | m ≤ z.im ∧ z.im ≤ M} :=
    (TauCeti.filledHull_subset_closedConvexHull hCne).trans hconv_slab
  have hfilled_uhp : TauCeti.filledHull C ⊆ UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz ↦ hm_pos.trans_le (hfilled_slab hz).1
  rcases hmM.eq_or_lt with hm_eq | hm_lt
  · have hD_empty : D = ∅ := by
      ext z
      simp only [mem_empty_iff_false, iff_false]
      intro hzD
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCc.isClosed.isOpen_filledHull_sdiff z hzD
      have hmem : z + (r / 2 : ℝ) * Complex.I ∈ Metric.ball z r := by
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos hr)]
        linarith
      have hslab := hfilled_slab (hball hmem).1
      have hz_slab := hfilled_slab hzD.1
      have him : (z + (r / 2 : ℝ) * Complex.I).im = z.im + r / 2 := by simp
      linarith [hslab.2, hz_slab.1]
    rw [hD_empty, measure_empty]
    refine ⟨by simp, ?_⟩
    simp only [ENNReal.toReal_zero, mul_zero, sq, add_zero]
    exact mul_self_nonneg _
  · rcases hz_min with ⟨t_min, ht_min, ht_min_eq⟩
    rcases hz_max with ⟨t_max, ht_max, ht_max_eq⟩
    rw [uIcc_of_le hab.le] at ht_min ht_max
    set c := (M + m) / 2
    set R := (M - m) / 2
    set k := c / R
    have hR : 0 < R := by dsimp [R]; linarith
    have hRc : R < c := by dsimp [c, R]; linarith
    have hk : 1 < k := (one_lt_div hR).mpr hRc
    have hm_eq : c - R = m := by dsimp [c, R]; ring
    have hM_eq : c + R = M := by dsimp [c, R]; ring
    set P : ℂ → ℝ := fun z ↦ (c - z.im) / (R * z.im)
    set Q : ℂ → ℝ := fun _ ↦ 0
    have hP_cd : ContDiffOn ℝ 1 P UpperHalfPlane.upperHalfPlaneSet := by
      refine ContDiffOn.div (contDiff_const.sub Complex.imCLM.contDiff).contDiffOn
        (contDiff_const.mul Complex.imCLM.contDiff).contDiffOn fun z hz ↦ ?_
      exact mul_ne_zero hR.ne' (ne_of_gt hz)
    have hQ_cd : ContDiffOn ℝ 1 Q UpperHalfPlane.upperHalfPlaneSet := contDiffOn_const
    have hgreen := TauCeti.Green.green_ac_jordan hab hγ hclosed hinj
      UpperHalfPlane.isOpen_upperHalfPlaneSet hfilled_uhp hP_cd hQ_cd
    have hcurl_eq : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        TauCeti.Green.curl P Q z = k * (z.im ^ 2)⁻¹ := by
      intro z hz
      have hz_pos : 0 < z.im := hz
      have hPd : DifferentiableAt ℝ P z :=
        hP_cd.differentiableOn one_ne_zero |>.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
      have hQd : DifferentiableAt ℝ Q z := differentiableAt_const _
      rw [TauCeti.Green.curl_eq_deriv_slices hPd hQd]
      have hQ_der : deriv (fun x : ℝ ↦ Q ⟨x, z.im⟩) z.re = 0 := by simp [Q]
      have hP_der : HasDerivAt (fun y : ℝ ↦ P ⟨z.re, y⟩) (-k * (z.im ^ 2)⁻¹) z.im := by
        have h1 : HasDerivAt (fun y : ℝ ↦ c - y) (-1) z.im := by
          simpa [Pi.sub_def] using (hasDerivAt_const z.im c).sub (hasDerivAt_id z.im)
        have h2 : HasDerivAt (fun y : ℝ ↦ R * y) R z.im := by
          simpa using (hasDerivAt_id z.im).const_mul R
        have hne : R * z.im ≠ 0 := mul_ne_zero hR.ne' hz_pos.ne'
        refine (h1.div h2 hne).congr_deriv ?_
        dsimp only [k]
        field_simp [hR.ne', hz_pos.ne']
        ring
      rw [hQ_der, hP_der.deriv, zero_sub, neg_mul, neg_neg]
    have hD_meas : MeasurableSet D := hCc.isClosed.isOpen_filledHull_sdiff.measurableSet
    have hD_uhp : D ⊆ UpperHalfPlane.upperHalfPlaneSet := sdiff_subset.trans hfilled_uhp
    have hinv_int : IntegrableOn (fun z : ℂ ↦ (z.im ^ 2)⁻¹) D := by
      have hk0 : k ≠ 0 := (zero_lt_one.trans hk).ne'
      have h : IntegrableOn (fun z : ℂ ↦ k⁻¹ * TauCeti.Green.curl P Q z) D :=
        Integrable.const_mul hgreen.2.1 k⁻¹
      refine h.congr_fun (fun z hz ↦ ?_) hD_meas
      dsimp only
      rw [hcurl_eq z (hD_uhp hz), ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
    have hinv_nn : ∀ᵐ z ∂(volume.restrict D), 0 ≤ (z.im ^ 2)⁻¹ := by
      refine (ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall fun z _ ↦ ?_)
      exact inv_nonneg.mpr (sq_nonneg _)
    have hArea_eq : UpperHalfPlane.poincareAreaMeasure 1 D =
        ENNReal.ofReal (∫ z in D, (z.im ^ 2)⁻¹) := by
      rw [UpperHalfPlane.poincareAreaMeasure_apply 1 hD_meas, inter_eq_left.mpr hD_uhp]
      simp_rw [one_mul]
      rw [← ofReal_integral_eq_lintegral_ofReal hinv_int hinv_nn]
    have hA_lt_top : UpperHalfPlane.poincareAreaMeasure 1 D < ⊤ := by
      rw [hArea_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hA_lt_top, ?_⟩
    set A := (UpperHalfPlane.poincareAreaMeasure 1 D).toReal
    set L := UpperHalfPlane.poincareLength 1 γ a b
    have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
    have hA_int : A = ∫ z in D, (z.im ^ 2)⁻¹ := by
      have hint_nn : 0 ≤ ∫ z in D, (z.im ^ 2)⁻¹ :=
        setIntegral_nonneg hD_meas fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
      rw [show A = (UpperHalfPlane.poincareAreaMeasure 1 D).toReal from rfl, hArea_eq,
        ENNReal.toReal_ofReal hint_nn]
    set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h | h <;> simp [σ, h]
    have hσ_sq : σ ^ 2 = 1 := by rcases hσ_cases with h | h <;> simp [h]
    have hkA_eq : k * A = ∫ t in a..b, σ * (P (γ t) * (deriv γ t).re) := by
      have hcurl_int : ∫ z in D, TauCeti.Green.curl P Q z = k * A := by
        rw [setIntegral_congr_fun hD_meas fun z hz ↦ hcurl_eq z (hD_uhp hz),
          integral_const_mul, hA_int]
      have hcirc_eq : (fun t ↦ TauCeti.Green.circulationFun P Q γ t) =
          fun t ↦ P (γ t) * (deriv γ t).re := by
        ext t
        rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply]
        simp [Q]
      have hG := hgreen.2.2
      rw [hcurl_int, hcirc_eq] at hG
      calc k * A = (σ * σ) * (k * A) := by rw [← sq, hσ_sq, one_mul]
        _ = σ * (σ * (k * A)) := by rw [mul_assoc]
        _ = σ * ∫ t in a..b, P (γ t) * (deriv γ t).re := by rw [← hG]
        _ = ∫ t in a..b, σ * (P (γ t) * (deriv γ t).re) :=
            (intervalIntegral.integral_const_mul σ _).symm
    set g_tilde : ℝ → ℝ := fun s ↦ Real.sqrt (1 - ((c - s) / R) ^ 2) / max (m / 2) s
    set F : ℝ → ℝ := fun y ↦ ∫ s in m..y, g_tilde s
    have hg_cont : Continuous g_tilde := by
      refine Continuous.div ?_ ?_ fun s ↦ ?_
      · fun_prop
      · fun_prop
      · exact (lt_of_lt_of_le (half_pos hm_pos) (le_max_left _ _)).ne'
    have hF_der : ∀ y : ℝ, HasDerivAt F (g_tilde y) y := fun y ↦
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hF_cd : ContDiff ℝ 1 F := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun y ↦ (hF_der y).differentiableAt, ?_⟩
      simpa only [funext fun y ↦ (hF_der y).deriv] using hg_cont
    have hy_ac : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).im) a b :=
      hγ.comp_of_contDiffAt fun _ _ ↦ Complex.imCLM.contDiff.contDiffAt
    have hy_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun s ↦ (γ s).im) ((deriv γ t).im) t := by
      filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
      have hd := ht (uIoc_subset_uIcc hmem)
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hderiv_int : IntervalIntegrable (deriv γ) volume a b :=
      hγ.intervalIntegrable_deriv_of_finiteDimensional
    have hL_int : IntervalIntegrable (fun t ↦ ‖deriv γ t‖ / (γ t).im) volume a b := by
      have hnorm : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume a b := hderiv_int.norm
      have him_cont : ContinuousOn (fun t ↦ ((γ t).im)⁻¹) (uIcc a b) := by
        refine (Complex.continuous_im.continuousOn.comp hγ.continuousOn (mapsTo_image _ _)).inv₀
          fun t ht ↦ ?_
        have := hUHP t ht
        exact ne_of_gt this
      simpa [div_eq_inv_mul, mul_comm] using hnorm.continuousOn_mul him_cont
    have hP_int : IntervalIntegrable (fun t ↦ σ * (P (γ t) * (deriv γ t).re)) volume a b := by
      have hcirc_eq : (fun t ↦ TauCeti.Green.circulationFun P Q γ t) =
          fun t ↦ P (γ t) * (deriv γ t).re := by
        ext t
        rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply]
        simp [Q]
      simpa only [hcirc_eq] using hgreen.1.const_mul σ
    have hg_int : IntervalIntegrable (fun t ↦ g_tilde ((γ t).im) * (deriv γ t).im) volume a b := by
      have him_vel : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
        ⟨Complex.imCLM.integrable_comp hderiv_int.1,
          Complex.imCLM.integrable_comp hderiv_int.2⟩
      have hgc : ContinuousOn (fun t ↦ g_tilde ((γ t).im)) (uIcc a b) :=
        hg_cont.continuousOn.comp (Complex.continuous_im.continuousOn.comp hγ.continuousOn
          (mapsTo_image _ _)) (mapsTo_image _ _)
      simpa [mul_comm] using him_vel.continuousOn_mul hgc
    have hsub_bound : ∀ {u v ε : ℝ}, a ≤ u → u ≤ v → v ≤ b → ε ^ 2 = 1 →
        (∫ t in u..v, σ * (P (γ t) * (deriv γ t).re)) +
            ε * (F ((γ v).im) - F ((γ u).im)) ≤
          ∫ t in u..v, ‖deriv γ t‖ / (γ t).im := by
      intro u v ε hau huv hvb hε
      have hsub_u : u ∈ Icc a b := ⟨hau, huv.trans hvb⟩
      have hsub_v : v ∈ Icc a b := ⟨hau.trans huv, hvb⟩
      have huy_ac : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).im) u v :=
        hy_ac.mono (uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
      have huy_ae : ∀ᵐ t, t ∈ uIoc u v → HasDerivAt (fun s ↦ (γ s).im) ((deriv γ t).im) t := by
        filter_upwards [hy_ae] with t ht hmem
        rw [uIoc_of_le huv] at hmem
        exact ht (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Ioc hau hvb hmem)
      have hFTC_uv : ∫ t in u..v, g_tilde ((γ t).im) * (deriv γ t).im =
          F ((γ v).im) - F ((γ u).im) := by
        have h := huy_ac.integral_fderiv_apply_eq_sub huy_ae hF_cd
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans h
        rw [(hF_der ((γ t).im)).hasFDerivAt.fderiv]
        simp [smul_eq_mul, mul_comm]
      have huv_sub : uIcc u v ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le])
      have hP_uv := hP_int.mono_set huv_sub
      have hg_uv := (hg_int.mono_set huv_sub).const_mul ε
      have hL_uv := hL_int.mono_set huv_sub
      rw [← hFTC_uv, ← intervalIntegral.integral_const_mul ε,
        ← intervalIntegral.integral_add hP_uv hg_uv]
      refine intervalIntegral.integral_mono_on huv (hP_uv.add hg_uv) hL_uv fun t ht ↦ ?_
      have ht_ab : t ∈ uIcc a b := huv_sub (by rwa [uIcc_of_le huv])
      have hy_mem : m ≤ (γ t).im ∧ (γ t).im ≤ M := hC_slab (mem_image_of_mem γ ht_ab)
      have hy_pos : 0 < (γ t).im := hm_pos.trans_le hy_mem.1
      have hmax_y : max (m / 2) (γ t).im = (γ t).im :=
        max_eq_right (by linarith [hm_pos, hy_mem.1])
      have hrad : 0 ≤ 1 - ((c - (γ t).im) / R) ^ 2 := by
        have h1 : -1 ≤ (c - (γ t).im) / R := by rw [le_div_iff₀ hR]; linarith [hy_mem.2, hM_eq]
        have h2 : (c - (γ t).im) / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith [hy_mem.1, hm_eq]
        nlinarith
      set u₁ := σ * ((c - (γ t).im) / R)
      set u₂ := ε * Real.sqrt (1 - ((c - (γ t).im) / R) ^ 2)
      have hu_sq : u₁ ^ 2 + u₂ ^ 2 = 1 := by
        dsimp only [u₁, u₂]
        rw [mul_pow, mul_pow, hσ_sq, hε, one_mul, one_mul, Real.sq_sqrt hrad]
        ring
      have hcs : (u₁ * (deriv γ t).re + u₂ * (deriv γ t).im) ^ 2 ≤ ‖deriv γ t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hu12 : (u₁ * (deriv γ t).re + u₂ * (deriv γ t).im) ^ 2 ≤
            (u₁ ^ 2 + u₂ ^ 2) * ((deriv γ t).re * (deriv γ t).re +
              (deriv γ t).im * (deriv γ t).im) := by
          nlinarith [sq_nonneg (u₁ * (deriv γ t).im - u₂ * (deriv γ t).re)]
        nlinarith [hu_sq]
      have hcs_le : u₁ * (deriv γ t).re + u₂ * (deriv γ t).im ≤ ‖deriv γ t‖ :=
        (abs_le_of_sq_le_sq' hcs (norm_nonneg _)).2
      have hlhs : σ * (P (γ t) * (deriv γ t).re) + ε * (g_tilde ((γ t).im) * (deriv γ t).im) =
          (u₁ * (deriv γ t).re + u₂ * (deriv γ t).im) / (γ t).im := by
        dsimp only [P, g_tilde, u₁, u₂]
        rw [hmax_y]
        field_simp [hR.ne', hy_pos.ne']
      rw [hlhs]
      exact div_le_div_of_nonneg_right hcs_le hy_pos.le
    have hL_eq : L = ∫ t in a..b, ‖deriv γ t‖ / (γ t).im := by
      rw [show L = UpperHalfPlane.poincareLength 1 γ a b from rfl,
        UpperHalfPlane.poincareLength_eq_intervalIntegral 1 γ hab.le]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.sqrt_one, one_mul, div_eq_inv_mul, mul_comm]
    have hgap : k * A + 2 * (F M - F m) ≤ L := by
      have huIcc : ∀ x ∈ Icc a b, x ∈ uIcc a b := fun x hx ↦ by rwa [uIcc_of_le hab.le]
      rcases le_total t_min t_max with hord | hord
      · have h1 := hsub_bound le_rfl ht_min.1 ht_min.2 (ε := -1) (by norm_num)
        have h2 := hsub_bound ht_min.1 hord ht_max.2 (ε := 1) (by norm_num)
        have h3 := hsub_bound ht_max.1 ht_max.2 le_rfl (ε := -1) (by norm_num)
        have hP_split : (∫ t in a..t_min, σ * (P (γ t) * (deriv γ t).re)) +
              (∫ t in t_min..t_max, σ * (P (γ t) * (deriv γ t).re)) +
              (∫ t in t_max..b, σ * (P (γ t) * (deriv γ t).re)) = k * A := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hP_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_min)))
            (hP_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_min) (huIcc _ ht_max))),
            intervalIntegral.integral_add_adjacent_intervals
              (hP_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_max)))
              (hP_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_max) right_mem_uIcc)), hkA_eq]
        have hL_split : (∫ t in a..t_min, ‖deriv γ t‖ / (γ t).im) +
              (∫ t in t_min..t_max, ‖deriv γ t‖ / (γ t).im) +
              (∫ t in t_max..b, ‖deriv γ t‖ / (γ t).im) = L := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_min)))
            (hL_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_min) (huIcc _ ht_max))),
            intervalIntegral.integral_add_adjacent_intervals
              (hL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_max)))
              (hL_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_max) right_mem_uIcc)), hL_eq]
        have hy_min_eq : (γ t_min).im = m := congrArg Complex.im ht_min_eq
        have hy_max_eq : (γ t_max).im = M := congrArg Complex.im ht_max_eq
        have hy_ab : (γ a).im = (γ b).im := congrArg Complex.im hclosed
        rw [hy_min_eq] at h1 h2
        rw [hy_max_eq] at h2 h3
        rw [hy_ab] at h1
        linarith
      · have h1 := hsub_bound le_rfl ht_max.1 ht_max.2 (ε := 1) (by norm_num)
        have h2 := hsub_bound ht_max.1 hord ht_min.2 (ε := -1) (by norm_num)
        have h3 := hsub_bound ht_min.1 ht_min.2 le_rfl (ε := 1) (by norm_num)
        have hP_split : (∫ t in a..t_max, σ * (P (γ t) * (deriv γ t).re)) +
              (∫ t in t_max..t_min, σ * (P (γ t) * (deriv γ t).re)) +
              (∫ t in t_min..b, σ * (P (γ t) * (deriv γ t).re)) = k * A := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hP_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_max)))
            (hP_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_max) (huIcc _ ht_min))),
            intervalIntegral.integral_add_adjacent_intervals
              (hP_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_min)))
              (hP_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_min) right_mem_uIcc)), hkA_eq]
        have hL_split : (∫ t in a..t_max, ‖deriv γ t‖ / (γ t).im) +
              (∫ t in t_max..t_min, ‖deriv γ t‖ / (γ t).im) +
              (∫ t in t_min..b, ‖deriv γ t‖ / (γ t).im) = L := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_max)))
            (hL_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_max) (huIcc _ ht_min))),
            intervalIntegral.integral_add_adjacent_intervals
              (hL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc _ ht_min)))
              (hL_int.mono_set (uIcc_subset_uIcc (huIcc _ ht_min) right_mem_uIcc)), hL_eq]
        have hy_min_eq : (γ t_min).im = m := congrArg Complex.im ht_min_eq
        have hy_max_eq : (γ t_max).im = M := congrArg Complex.im ht_max_eq
        have hy_ab : (γ a).im = (γ b).im := congrArg Complex.im hclosed
        rw [hy_max_eq] at h1 h2
        rw [hy_min_eq] at h2 h3
        rw [hy_ab] at h1
        linarith
    have hFM_sub : F M - F m = Real.pi * (k - Real.sqrt (k ^ 2 - 1)) := by
      have hm_zero : F m = 0 := by simp [F]
      rw [hm_zero, sub_zero, show F M = ∫ s in m..M, g_tilde s from rfl, ← hm_eq, ← hM_eq,
        ← integral_vertical_profile hR hRc]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      have hmax_s : max (m / 2) s = s := max_eq_right (by linarith [hm_pos, hs.1])
      dsimp only [g_tilde]
      rw [hmax_s]
    have hlin : k * (A + 2 * Real.pi) - 2 * Real.pi * Real.sqrt (k ^ 2 - 1) ≤ L := by
      linarith
    set S := Real.sqrt (k ^ 2 - 1)
    have hS_sq : S ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_lt : S < k := by
      have : S ^ 2 < k ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have hLHS_nn : 0 ≤ k * (A + 2 * Real.pi) - 2 * Real.pi * S := by
      have h1 : 2 * Real.pi * S ≤ 2 * Real.pi * k := by nlinarith [Real.pi_pos, hS_lt]
      have h2 : 0 ≤ k * A := mul_nonneg (by positivity) hA_nonneg
      linarith
    have hid : (k * (A + 2 * Real.pi) - 2 * Real.pi * S) ^ 2 - (4 * Real.pi * A + A ^ 2) =
        (2 * Real.pi * k - (A + 2 * Real.pi) * S) ^ 2 := by
      linear_combination (4 * Real.pi * A + A ^ 2) * (by linarith [hS_sq] :
        k ^ 2 - 1 - S ^ 2 = 0)
    have hsq_bound : 4 * Real.pi * A + A ^ 2 ≤
        (k * (A + 2 * Real.pi) - 2 * Real.pi * S) ^ 2 := by
      linarith [sq_nonneg (2 * Real.pi * k - (A + 2 * Real.pi) * S), hid]
    have hL_sq : (k * (A + 2 * Real.pi) - 2 * Real.pi * S) ^ 2 ≤ L ^ 2 :=
      sq_le_sq' (by linarith) hlin
    exact hsq_bound.trans hL_sq

/-- Finiteness of `UpperHalfPlane.poincareAreaMeasure` on the bounded Jordan inside
`TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of any simple closed AC curve `γ` in
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem UpperHalfPlane.poincareAreaMeasure_filledHull_sdiff_lt_top {κ : ℝ} (hκ : 0 < κ)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Set.Ico a b))
    (hUHP : ∀ t ∈ uIcc a b, γ t ∈ UpperHalfPlane.upperHalfPlaneSet) :
    UpperHalfPlane.poincareAreaMeasure κ
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) < ⊤ :=
  (UpperHalfPlane.poincareAreaMeasure_lt_top_iff_one hκ _).mpr
    (poincare_isoperimetric_one_aux hab hγ hclosed hinj hUHP).1

/-- **Sharp hyperbolic isoperimetric inequality in the upper half-plane**: for any curvature
`κ > 0` and simple closed absolutely continuous curve `γ` on `[a, b]` (`a < b`) in
`UpperHalfPlane.upperHalfPlaneSet`, the hyperbolic area `A` of the bounded Jordan inside and
hyperbolic length `L` satisfy `4 * π * A + κ * A ^ 2 ≤ L ^ 2`. -/
theorem UpperHalfPlane.poincare_isoperimetric {κ : ℝ} (hκ : 0 < κ) {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b))
    (hUHP : ∀ t ∈ uIcc a b, γ t ∈ UpperHalfPlane.upperHalfPlaneSet) :
    let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    let A := (UpperHalfPlane.poincareAreaMeasure κ D).toReal
    let L := UpperHalfPlane.poincareLength κ γ a b
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 := by
  intro D A L
  have h1 := (poincare_isoperimetric_one_aux hab hγ hclosed hinj hUHP).2
  have hA : A = κ⁻¹ * (UpperHalfPlane.poincareAreaMeasure 1 D).toReal :=
    UpperHalfPlane.poincareAreaMeasure_toReal_eq_inv_mul_one hκ D
  have hL : L = UpperHalfPlane.poincareLength 1 γ a b / Real.sqrt κ :=
    UpperHalfPlane.poincareLength_eq_div_sqrt κ γ a b
  rw [hA, hL, div_pow, Real.sq_sqrt hκ.le]
  have hcalc : 4 * Real.pi * (κ⁻¹ * (UpperHalfPlane.poincareAreaMeasure 1 D).toReal) +
        κ * (κ⁻¹ * (UpperHalfPlane.poincareAreaMeasure 1 D).toReal) ^ 2 =
      (4 * Real.pi * (UpperHalfPlane.poincareAreaMeasure 1 D).toReal +
        (UpperHalfPlane.poincareAreaMeasure 1 D).toReal ^ 2) / κ := by
    field_simp [hκ.ne']
  rw [hcalc]
  exact div_le_div_of_nonneg_right h1 hκ.le

private lemma ac_comp_cayley {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hball : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball (0 : ℂ) 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ Complex.I * (1 + γ t) / (1 - γ t)) a b := by
  refine hγ.comp_of_contDiffAt (φ := fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) ?_
  intro z hz
  rcases hz with ⟨t, ht, rfl⟩
  have hwB : γ t ∈ Metric.ball (0 : ℂ) 1 := hball t ht
  have hw1 : γ t ≠ 1 := by
    rintro h
    rw [h] at hwB
    simp at hwB
  have hden : (1 : ℂ) - γ t ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hc_I : ContDiffAt ℂ 1 (fun _ : ℂ ↦ Complex.I) (γ t) := contDiffAt_const
  have hc_1 : ContDiffAt ℂ 1 (fun _ : ℂ ↦ (1 : ℂ)) (γ t) := contDiffAt_const
  have hc_id : ContDiffAt ℂ 1 (fun w : ℂ ↦ w) (γ t) := contDiffAt_id
  exact ((hc_I.mul (hc_1.add hc_id)).div (hc_1.sub hc_id) hden).restrict_scalars ℝ

/-- Finiteness of `Complex.poincareAreaMeasure` on the bounded Jordan inside
`TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of any simple closed AC curve `γ` in
`Metric.ball 0 1`. -/
theorem Complex.poincareAreaMeasure_filledHull_sdiff_lt_top {κ : ℝ} (hκ : 0 < κ) {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b)) (hball : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball (0 : ℂ) 1) :
    Complex.poincareAreaMeasure κ
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) < ⊤ := by
  let f : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  set C := γ '' uIcc a b
  have hCc : IsCompact C := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hC_sub : C ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hball t ht
  have hD_sub : TauCeti.filledHull C \ C ⊆ Metric.ball (0 : ℂ) 1 :=
    sdiff_subset.trans (Complex.filledHull_subset_ball_of_isCompact hCc hC_sub)
  have hD_meas : MeasurableSet (TauCeti.filledHull C \ C) :=
    hCc.isClosed.isOpen_filledHull_sdiff.measurableSet
  rw [Complex.poincareAreaMeasure_eq_upperHalfPlane_image_cayley κ hD_meas hD_sub,
    Complex.image_I_mul_one_add_div_one_sub_filledHull_sdiff hCc hC_sub]
  have him_eq : (f ∘ γ) '' uIcc a b = f '' C := by
    ext z
    simp [f, C, Set.image_image]
  rw [← him_eq]
  have hδ_ac := ac_comp_cayley hγ hball
  have hδ_closed : (f ∘ γ) a = (f ∘ γ) b := by simp [f, hclosed]
  have hδ_inj : InjOn (f ∘ γ) (Set.Ico a b) := by
    intro s hs t ht heq
    have hsB : γ s ∈ Metric.ball (0 : ℂ) 1 :=
      hball s (by rw [uIcc_of_le hab.le]; exact Ico_subset_Icc_self hs)
    have htB : γ t ∈ Metric.ball (0 : ℂ) 1 :=
      hball t (by rw [uIcc_of_le hab.le]; exact Ico_subset_Icc_self ht)
    exact hinj hs ht ((TauCeti.bijOn_I_mul_one_add_div_one_sub_ball).injOn hsB htB heq)
  have hδ_uhp : ∀ t ∈ uIcc a b, (f ∘ γ) t ∈ UpperHalfPlane.upperHalfPlaneSet := fun t ht ↦
    (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball).mapsTo (hball t ht)
  exact UpperHalfPlane.poincareAreaMeasure_filledHull_sdiff_lt_top hκ hab hδ_ac hδ_closed
    hδ_inj hδ_uhp

/-- **Sharp hyperbolic isoperimetric inequality in the Poincaré unit disc**: for any curvature
`κ > 0` and simple closed absolutely continuous curve `γ` on `[a, b]` (`a < b`) in
`Metric.ball 0 1`, the hyperbolic area `A` of the bounded Jordan inside and hyperbolic length `L`
satisfy `4 * π * A + κ * A ^ 2 ≤ L ^ 2`. -/
theorem Complex.poincare_isoperimetric_disc {κ : ℝ} (hκ : 0 < κ) {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b)) (hball : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball (0 : ℂ) 1) :
    let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    let A := (Complex.poincareAreaMeasure κ D).toReal
    let L := Complex.poincareLength κ γ a b
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 := by
  intro D A L
  let f : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  set C := γ '' uIcc a b
  have hCc : IsCompact C := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hC_sub : C ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hball t ht
  have hD_sub : D ⊆ Metric.ball (0 : ℂ) 1 :=
    sdiff_subset.trans (Complex.filledHull_subset_ball_of_isCompact hCc hC_sub)
  have hD_meas : MeasurableSet D := hCc.isClosed.isOpen_filledHull_sdiff.measurableSet
  have hA_eq : Complex.poincareAreaMeasure κ D =
      UpperHalfPlane.poincareAreaMeasure κ
        (TauCeti.filledHull ((f ∘ γ) '' uIcc a b) \ ((f ∘ γ) '' uIcc a b)) := by
    rw [Complex.poincareAreaMeasure_eq_upperHalfPlane_image_cayley κ hD_meas hD_sub,
      Complex.image_I_mul_one_add_div_one_sub_filledHull_sdiff hCc hC_sub]
    have him_eq : (f ∘ γ) '' uIcc a b = f '' C := by
      ext z
      simp [f, C, Set.image_image]
    rw [him_eq]
  have hL_eq : L = UpperHalfPlane.poincareLength κ (f ∘ γ) a b :=
    (UpperHalfPlane.poincareLength_comp_cayley κ hγ.continuousOn
      fun t ht ↦ hball t (uIoo_subset_uIcc_self ht)).symm
  have hδ_ac := ac_comp_cayley hγ hball
  have hδ_closed : (f ∘ γ) a = (f ∘ γ) b := by simp [f, hclosed]
  have hδ_inj : InjOn (f ∘ γ) (Set.Ico a b) := by
    intro s hs t ht heq
    have hsB : γ s ∈ Metric.ball (0 : ℂ) 1 :=
      hball s (by rw [uIcc_of_le hab.le]; exact Ico_subset_Icc_self hs)
    have htB : γ t ∈ Metric.ball (0 : ℂ) 1 :=
      hball t (by rw [uIcc_of_le hab.le]; exact Ico_subset_Icc_self ht)
    exact hinj hs ht ((TauCeti.bijOn_I_mul_one_add_div_one_sub_ball).injOn hsB htB heq)
  have hδ_uhp : ∀ t ∈ uIcc a b, (f ∘ γ) t ∈ UpperHalfPlane.upperHalfPlaneSet := fun t ht ↦
    (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball).mapsTo (hball t ht)
  have hUHP := UpperHalfPlane.poincare_isoperimetric (γ := f ∘ γ) hκ hab hδ_ac hδ_closed hδ_inj
    hδ_uhp
  simpa only [A, hA_eq, hL_eq] using hUHP

end SingleCurve

/-! ### Multi-component finite AC boundary generalization -/

section MultiComponent

private lemma sqrt_isoperimetric_mono {κ x y : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt (4 * Real.pi * x + κ * x ^ 2) ≤ Real.sqrt (4 * Real.pi * y + κ * y ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : 4 * Real.pi * x ≤ 4 * Real.pi * y := by nlinarith [Real.pi_pos, hxy]
  have h2 : κ * x ^ 2 ≤ κ * y ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) hκ
  linarith

private lemma sqrt_isoperimetric_add_le {κ x y : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (4 * Real.pi * (x + y) + κ * (x + y) ^ 2) ≤
      Real.sqrt (4 * Real.pi * x + κ * x ^ 2) + Real.sqrt (4 * Real.pi * y + κ * y ^ 2) := by
  have hpx : 0 ≤ 4 * Real.pi * x + κ * x ^ 2 := by positivity
  have hpy : 0 ≤ 4 * Real.pi * y + κ * y ^ 2 := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  have hdiff : 0 ≤ (4 * Real.pi * x + κ * x ^ 2) * (4 * Real.pi * y + κ * y ^ 2) -
      (κ * x * y) ^ 2 := by
    rw [show (4 * Real.pi * x + κ * x ^ 2) * (4 * Real.pi * y + κ * y ^ 2) - (κ * x * y) ^ 2 =
      16 * Real.pi ^ 2 * x * y + 4 * Real.pi * κ * x * y * (x + y) by ring]
    positivity
  have hsq : (κ * x * y) ^ 2 ≤ (4 * Real.pi * x + κ * x ^ 2) * (4 * Real.pi * y + κ * y ^ 2) :=
    sub_nonneg.mp hdiff
  have hprod : κ * x * y ≤
      Real.sqrt (4 * Real.pi * x + κ * x ^ 2) * Real.sqrt (4 * Real.pi * y + κ * y ^ 2) := by
    rw [← Real.sqrt_mul hpx]
    exact Real.le_sqrt_of_sq_le hsq
  have hx_sq : Real.sqrt (4 * Real.pi * x + κ * x ^ 2) ^ 2 = 4 * Real.pi * x + κ * x ^ 2 :=
    Real.sq_sqrt hpx
  have hy_sq : Real.sqrt (4 * Real.pi * y + κ * y ^ 2) ^ 2 = 4 * Real.pi * y + κ * y ^ 2 :=
    Real.sq_sqrt hpy
  nlinarith [hx_sq, hy_sq, hprod]

private lemma sqrt_isoperimetric_sum_le {ι : Type*} (s : Finset ι) {κ : ℝ} (hκ : 0 ≤ κ)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (4 * Real.pi * (∑ i ∈ s, f i) + κ * (∑ i ∈ s, f i) ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (4 * Real.pi * f i + κ * f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nn
    refine (sqrt_isoperimetric_add_le hκ ha_nn hsum_nn).trans ?_
    gcongr
    exact ih hs_nn

private lemma isoperimetric_of_measure_le_sum {ι : Type*} (s : Finset ι) (μ : Measure ℂ)
    {κ : ℝ} (hκ : 0 < κ) {Ω : Set ℂ} {D : ι → Set ℂ} {L : ι → ℝ}
    (hle : μ Ω ≤ ∑ i ∈ s, μ (D i)) (hfin : ∀ i ∈ s, μ (D i) < ⊤)
    (hL_nn : ∀ i ∈ s, 0 ≤ L i)
    (hiso : ∀ i ∈ s, 4 * Real.pi * (μ (D i)).toReal + κ * (μ (D i)).toReal ^ 2 ≤ L i ^ 2) :
    4 * Real.pi * (μ Ω).toReal + κ * (μ Ω).toReal ^ 2 ≤ (∑ i ∈ s, L i) ^ 2 := by
  have hsum_ne_top : ∑ i ∈ s, μ (D i) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ hfin i hi).ne
  have hΩ_ne_top : μ Ω ≠ ⊤ := (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum_ne_top)).ne
  have htoReal : (μ Ω).toReal ≤ ∑ i ∈ s, (μ (D i)).toReal := by
    rw [← ENNReal.toReal_sum fun i hi ↦ (hfin i hi).ne]
    exact ENNReal.toReal_mono hsum_ne_top hle
  have hsqrt_le : Real.sqrt (4 * Real.pi * (μ Ω).toReal + κ * (μ Ω).toReal ^ 2) ≤
      ∑ i ∈ s, L i := by
    calc Real.sqrt (4 * Real.pi * (μ Ω).toReal + κ * (μ Ω).toReal ^ 2)
        ≤ Real.sqrt (4 * Real.pi * (∑ i ∈ s, (μ (D i)).toReal) +
            κ * (∑ i ∈ s, (μ (D i)).toReal) ^ 2) :=
          sqrt_isoperimetric_mono hκ.le ENNReal.toReal_nonneg htoReal
      _ ≤ ∑ i ∈ s, Real.sqrt (4 * Real.pi * (μ (D i)).toReal + κ * (μ (D i)).toReal ^ 2) :=
          sqrt_isoperimetric_sum_le s hκ.le fun _ _ ↦ ENNReal.toReal_nonneg
      _ ≤ ∑ i ∈ s, L i := Finset.sum_le_sum fun i hi ↦
          Real.sqrt_le_iff.mpr ⟨hL_nn i hi, hiso i hi⟩
  have hrad_nn : 0 ≤ 4 * Real.pi * (μ Ω).toReal + κ * (μ Ω).toReal ^ 2 :=
    by positivity [ENNReal.toReal_nonneg (a := μ Ω)]
  have hL_sum_nn : 0 ≤ ∑ i ∈ s, L i := Finset.sum_nonneg hL_nn
  rw [← Real.sq_sqrt hrad_nn]
  have hrad_sqrt_nn :
      0 ≤ Real.sqrt (4 * Real.pi * (μ Ω).toReal + κ * (μ Ω).toReal ^ 2) := Real.sqrt_nonneg _
  exact sq_le_sq' (by linarith) hsqrt_le

/-- **Multi-component Poincaré isoperimetric inequality in `ℍ` by measure domination**: if
`UpperHalfPlane.poincareAreaMeasure κ Ω` is bounded above by the sum of the areas of the Jordan
insides of finitely many simple closed AC curves in `UpperHalfPlane.upperHalfPlaneSet`, then
`4 * π * A_Ω + κ * A_Ω ^ 2 ≤ (∑ i ∈ s, L_i) ^ 2`. -/
theorem UpperHalfPlane.poincare_isoperimetric_of_measure_le_sum {ι : Type*} (s : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) {Ω : Set ℂ} {γ : ι → ℝ → ℂ} {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i))
    (hinj : ∀ i ∈ s, InjOn (γ i) (Set.Ico (a i) (b i)))
    (hUHP : ∀ i ∈ s, ∀ t ∈ uIcc (a i) (b i), γ i t ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hΩ : UpperHalfPlane.poincareAreaMeasure κ Ω ≤
      ∑ i ∈ s, UpperHalfPlane.poincareAreaMeasure κ
        (TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i)))) :
    let A := (UpperHalfPlane.poincareAreaMeasure κ Ω).toReal
    let L := ∑ i ∈ s, UpperHalfPlane.poincareLength κ (γ i) (a i) (b i)
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 :=
  isoperimetric_of_measure_le_sum s (UpperHalfPlane.poincareAreaMeasure κ) hκ hΩ
    (fun i hi ↦ UpperHalfPlane.poincareAreaMeasure_filledHull_sdiff_lt_top hκ (hab i hi)
      (hγ i hi) (hclosed i hi) (hinj i hi) (hUHP i hi))
    (fun i hi ↦ UpperHalfPlane.poincareLength_nonneg fun t ht ↦
      le_of_lt (hUHP i hi t (uIoo_subset_uIcc_self ht)))
    (fun i hi ↦ UpperHalfPlane.poincare_isoperimetric hκ (hab i hi) (hγ i hi) (hclosed i hi)
      (hinj i hi) (hUHP i hi))

/-- **Multi-component Poincaré isoperimetric inequality in `ℍ` by union containment**: if `Ω` is
covered by the union of the Jordan insides of finitely many simple closed AC curves in
`UpperHalfPlane.upperHalfPlaneSet`, then `4 * π * A_Ω + κ * A_Ω ^ 2 ≤ (∑ i ∈ s, L_i) ^ 2`. -/
theorem UpperHalfPlane.poincare_isoperimetric_of_subset_iUnion {ι : Type*} (s : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) {Ω : Set ℂ} {γ : ι → ℝ → ℂ} {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i))
    (hinj : ∀ i ∈ s, InjOn (γ i) (Set.Ico (a i) (b i)))
    (hUHP : ∀ i ∈ s, ∀ t ∈ uIcc (a i) (b i), γ i t ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hΩ : Ω ⊆ ⋃ i ∈ s,
      TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i))) :
    let A := (UpperHalfPlane.poincareAreaMeasure κ Ω).toReal
    let L := ∑ i ∈ s, UpperHalfPlane.poincareLength κ (γ i) (a i) (b i)
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 := by
  have hle : UpperHalfPlane.poincareAreaMeasure κ Ω ≤
      ∑ i ∈ s, UpperHalfPlane.poincareAreaMeasure κ
        (TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i))) :=
    (measure_mono hΩ).trans (measure_biUnion_finset_le _ _)
  exact UpperHalfPlane.poincare_isoperimetric_of_measure_le_sum s hκ hab hγ hclosed hinj hUHP hle

/-- **Multi-component Poincaré isoperimetric inequality in the unit disc by measure domination**:
if `Complex.poincareAreaMeasure κ Ω` is bounded above by the sum of the areas of the Jordan
insides of finitely many simple closed AC curves in `Metric.ball 0 1`, then
`4 * π * A_Ω + κ * A_Ω ^ 2 ≤ (∑ i ∈ s, L_i) ^ 2`. -/
theorem Complex.poincare_isoperimetric_disc_of_measure_le_sum {ι : Type*} (s : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) {Ω : Set ℂ} {γ : ι → ℝ → ℂ} {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i))
    (hinj : ∀ i ∈ s, InjOn (γ i) (Set.Ico (a i) (b i)))
    (hball : ∀ i ∈ s, ∀ t ∈ uIcc (a i) (b i), γ i t ∈ Metric.ball (0 : ℂ) 1)
    (hΩ : Complex.poincareAreaMeasure κ Ω ≤
      ∑ i ∈ s, Complex.poincareAreaMeasure κ
        (TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i)))) :
    let A := (Complex.poincareAreaMeasure κ Ω).toReal
    let L := ∑ i ∈ s, Complex.poincareLength κ (γ i) (a i) (b i)
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 :=
  isoperimetric_of_measure_le_sum s (Complex.poincareAreaMeasure κ) hκ hΩ
    (fun i hi ↦ Complex.poincareAreaMeasure_filledHull_sdiff_lt_top hκ (hab i hi)
      (hγ i hi) (hclosed i hi) (hinj i hi) (hball i hi))
    (fun i hi ↦ Complex.poincareLength_nonneg fun t ht ↦
      mem_ball_zero_iff.mp (hball i hi t (uIoo_subset_uIcc_self ht)))
    (fun i hi ↦ Complex.poincare_isoperimetric_disc hκ (hab i hi) (hγ i hi) (hclosed i hi)
      (hinj i hi) (hball i hi))

/-- **Multi-component Poincaré isoperimetric inequality in the unit disc by union containment**:
if `Ω` is covered by the union of the Jordan insides of finitely many simple closed AC curves in
`Metric.ball 0 1`, then `4 * π * A_Ω + κ * A_Ω ^ 2 ≤ (∑ i ∈ s, L_i) ^ 2`. -/
theorem Complex.poincare_isoperimetric_disc_of_subset_iUnion {ι : Type*} (s : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) {Ω : Set ℂ} {γ : ι → ℝ → ℂ} {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i))
    (hinj : ∀ i ∈ s, InjOn (γ i) (Set.Ico (a i) (b i)))
    (hball : ∀ i ∈ s, ∀ t ∈ uIcc (a i) (b i), γ i t ∈ Metric.ball (0 : ℂ) 1)
    (hΩ : Ω ⊆ ⋃ i ∈ s,
      TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i))) :
    let A := (Complex.poincareAreaMeasure κ Ω).toReal
    let L := ∑ i ∈ s, Complex.poincareLength κ (γ i) (a i) (b i)
    4 * Real.pi * A + κ * A ^ 2 ≤ L ^ 2 := by
  have hle : Complex.poincareAreaMeasure κ Ω ≤
      ∑ i ∈ s, Complex.poincareAreaMeasure κ
        (TauCeti.filledHull (γ i '' uIcc (a i) (b i)) \ (γ i '' uIcc (a i) (b i))) :=
    (measure_mono hΩ).trans (measure_biUnion_finset_le _ _)
  exact Complex.poincare_isoperimetric_disc_of_measure_le_sum s hκ hab hγ hclosed hinj hball hle

end MultiComponent
