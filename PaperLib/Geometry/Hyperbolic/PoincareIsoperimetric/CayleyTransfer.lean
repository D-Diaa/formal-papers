module

public import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Measure
public import TauCeti.Topology.FilledHull

import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Cayley Transfer Between the Poincaré Disc and Upper Half-Plane

Invariance of the Jordan inside `TauCeti.filledHull C \ C`, the curvature-`-κ` Poincaré area
measure, and the curvature-`-κ` Poincaré curve length under the Cayley biholomorphism
`w ↦ Complex.I * (1 + w) / (1 - w)` from `Metric.ball 0 1` onto `UpperHalfPlane.upperHalfPlaneSet`.

## Main declarations

* `Complex.im_I_mul_one_add_div_one_sub`
* `Complex.filledHull_subset_ball_of_isCompact`
* `Complex.image_I_mul_one_add_div_one_sub_subset_setOf_le_im`
* `Complex.filledHull_image_I_mul_one_add_div_one_sub_subset_upperHalfPlaneSet`
* `Complex.image_I_mul_one_add_div_one_sub_filledHull_sdiff`
* `Complex.poincareAreaMeasure_eq_upperHalfPlane_image_cayley`
* `UpperHalfPlane.poincareLength_comp_cayley`

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped NNReal ENNReal

private noncomputable def cayleyToUHP (w : ℂ) : ℂ :=
  Complex.I * (1 + w) / (1 - w)

private noncomputable def uhpToCayley (z : ℂ) : ℂ :=
  (z - Complex.I) / (z + Complex.I)

/-- Imaginary part of the inverse Cayley transform `w ↦ I * (1 + w) / (1 - w)`. -/
theorem Complex.im_I_mul_one_add_div_one_sub (w : ℂ) :
    (Complex.I * (1 + w) / (1 - w)).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The filled hull of a compact subset of `Metric.ball 0 1` stays inside `Metric.ball 0 1`. -/
theorem Complex.filledHull_subset_ball_of_isCompact {C : Set ℂ} (hCc : IsCompact C)
    (hC : C ⊆ Metric.ball (0 : ℂ) 1) : TauCeti.filledHull C ⊆ Metric.ball (0 : ℂ) 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [TauCeti.filledHull_empty]
  obtain ⟨z₀, hz₀, hmax⟩ := hCc.exists_isMaxOn hCne continuous_norm.continuousOn
  have hr : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hC hz₀)
  have hsub : C ⊆ Metric.closedBall (0 : ℂ) ‖z₀‖ := fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)
  have hconv : closedConvexHull ℝ C ⊆ Metric.closedBall (0 : ℂ) ‖z₀‖ :=
    closedConvexHull_min hsub (convex_closedBall 0 ‖z₀‖) isClosed_closedBall
  exact (TauCeti.filledHull_subset_closedConvexHull hCne).trans
    (hconv.trans (Metric.closedBall_subset_ball hr))

/-- A nonempty compact subset of `Metric.ball 0 1` maps under Cayley to a subset bounded away
from the real boundary `{z | z.im = 0}`. -/
theorem Complex.image_I_mul_one_add_div_one_sub_subset_setOf_le_im {C : Set ℂ} (hCc : IsCompact C)
    (hCne : C.Nonempty) (hC : C ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ m : ℝ, 0 < m ∧ (fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' C ⊆ {z : ℂ | m ≤ z.im} := by
  have hcont : ContinuousOn cayleyToUHP C := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hC hw)
    intro h
    have heq : w = 1 := (sub_eq_zero.mp h).symm
    subst heq
    norm_num at hw1
  have hKc : IsCompact (cayleyToUHP '' C) := hCc.image_of_continuousOn hcont
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn (hCne.image cayleyToUHP)
    Complex.continuous_im.continuousOn
  rcases hz₀ with ⟨w₀, hw₀, rfl⟩
  have hm : 0 < (cayleyToUHP w₀).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hC hw₀)
  exact ⟨(cayleyToUHP w₀).im, hm, fun z hz ↦ hmin hz⟩

/-- The filled hull of the Cayley image of a compact subset of `Metric.ball 0 1` stays inside
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem Complex.filledHull_image_I_mul_one_add_div_one_sub_subset_upperHalfPlaneSet {C : Set ℂ}
    (hCc : IsCompact C) (hC : C ⊆ Metric.ball (0 : ℂ) 1) :
    TauCeti.filledHull ((fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' C) ⊆
      UpperHalfPlane.upperHalfPlaneSet := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [TauCeti.filledHull_empty]
  obtain ⟨m, hm, him⟩ := Complex.image_I_mul_one_add_div_one_sub_subset_setOf_le_im hCc hCne hC
  have hconv : closedConvexHull ℝ (cayleyToUHP '' C) ⊆ {z : ℂ | m ≤ z.im} :=
    closedConvexHull_min him (convex_halfSpace_im_ge m)
      (isClosed_le continuous_const Complex.continuous_im)
  refine (TauCeti.filledHull_subset_closedConvexHull (hCne.image cayleyToUHP)).trans
    (hconv.trans fun z hz ↦ ?_)
  exact hm.trans_le hz

private lemma isOpen_image_of_inverse_on_open {f g : ℂ → ℂ} {U V S : Set ℂ}
    (hV : IsOpen V) (hS : S ⊆ U) (hSo : IsOpen S)
    (hfU : MapsTo f U V) (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ y ∈ V, f (g y) = y)
    (hg_cont : ContinuousOn g V) : IsOpen (f '' S) := by
  have heq : f '' S = V ∩ g ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨hfU (hS hxS), by simpa [hgf x (hS hxS)] using hxS⟩
    · rintro ⟨hyV, hyS⟩
      exact ⟨g y, hyS, hfg y hyV⟩
  rw [heq]
  exact hg_cont.isOpen_inter_preimage hV hSo

private lemma frontier_image_subset_of_inverse_on_open {f g : ℂ → ℂ} {U V D C K : Set ℂ}
    (hV : IsOpen V) (hD_sub : D ⊆ K) (hK_comp : IsCompact K) (hK_sub : K ⊆ U)
    (hDo : IsOpen D) (hfrD : frontier D ⊆ C)
    (hfU : MapsTo f U V) (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ y ∈ V, f (g y) = y)
    (hf_cont : ContinuousOn f U) (hg_cont : ContinuousOn g V) :
    frontier (f '' D) ⊆ f '' C := by
  have hfDo : IsOpen (f '' D) :=
    isOpen_image_of_inverse_on_open hV (hD_sub.trans hK_sub) hDo hfU hgf hfg hg_cont
  have hfK_comp : IsCompact (f '' K) := hK_comp.image_of_continuousOn (hf_cont.mono hK_sub)
  have hcl_sub : closure (f '' D) ⊆ f '' K :=
    closure_minimal (image_mono hD_sub) hfK_comp.isClosed
  intro y hy
  have hy_cl : y ∈ closure (f '' D) := hy.1
  have hy_not_in : y ∉ f '' D := fun h ↦ hy.2 (hfDo.interior_eq.symm ▸ h)
  have hyK : y ∈ f '' K := hcl_sub hy_cl
  have hyV : y ∈ V := by
    rcases hyK with ⟨x, hxK, rfl⟩
    exact hfU (hK_sub hxK)
  have hg_nhds : ContinuousAt g y := (hg_cont y hyV).continuousAt (hV.mem_nhds hyV)
  have hgy_cl : g y ∈ closure D := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨z, hzN, ⟨x, hxD, rfl⟩⟩ :=
      (mem_closure_iff_nhds.mp hy_cl) (g ⁻¹' N) (hg_nhds.preimage_mem_nhds hN)
    rw [mem_preimage, hgf x (hK_sub (hD_sub hxD))] at hzN
    exact ⟨x, hzN, hxD⟩
  have hgy_not_D : g y ∉ D := fun h ↦ hy_not_in ⟨g y, h, hfg y hyV⟩
  have hgy_fr : g y ∈ frontier D := ⟨hgy_cl, by rwa [hDo.interior_eq]⟩
  exact ⟨g y, hfrD hgy_fr, hfg y hyV⟩

/-- Topological invariance of the Jordan inside under the Cayley transform: for any compact
`C ⊆ Metric.ball 0 1`, `cayley '' (filledHull C \ C) = filledHull (cayley '' C) \ (cayley '' C)`. -/
theorem Complex.image_I_mul_one_add_div_one_sub_filledHull_sdiff {C : Set ℂ} (hCc : IsCompact C)
    (hC : C ⊆ Metric.ball (0 : ℂ) 1) :
    (fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' (TauCeti.filledHull C \ C) =
      TauCeti.filledHull ((fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' C) \
        ((fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [TauCeti.filledHull_empty]
  have hbij := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
  have hbij_inv := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hf_cont : ContinuousOn cayleyToUHP (Metric.ball (0 : ℂ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    intro h
    have heq : w = 1 := (sub_eq_zero.mp h).symm
    subst heq
    norm_num at hw1
  have hg_cont : ContinuousOn uhpToCayley UpperHalfPlane.upperHalfPlaneSet := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    exact TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hgf : ∀ w ∈ Metric.ball (0 : ℂ) 1, uhpToCayley (cayleyToUHP w) = w := by
    intro w hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw
    have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hden : cayleyToUHP w + Complex.I = 2 * Complex.I / (1 - w) := by
      dsimp only [cayleyToUHP]
      field_simp
      ring
    have hden0 : cayleyToUHP w + Complex.I ≠ 0 := by
      rw [hden]
      exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1
    dsimp only [uhpToCayley, cayleyToUHP]
    field_simp
    ring
  have hfg : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, cayleyToUHP (uhpToCayley z) = z :=
    fun z hz ↦ TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
  set K := TauCeti.filledHull C
  set D := K \ C
  set C' := cayleyToUHP '' C
  set K' := TauCeti.filledHull C'
  set D' := K' \ C'
  have hK_comp : IsCompact K :=
    isCompact_of_isClosed_isBounded hCc.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hCc.isBounded)
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 :=
    Complex.filledHull_subset_ball_of_isCompact hCc hC
  have hC'_comp : IsCompact C' := hCc.image_of_continuousOn (hf_cont.mono hC)
  have hK'_comp : IsCompact K' :=
    isCompact_of_isClosed_isBounded hC'_comp.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hC'_comp.isBounded)
  have hK'_sub : K' ⊆ UpperHalfPlane.upperHalfPlaneSet :=
    Complex.filledHull_image_I_mul_one_add_div_one_sub_subset_upperHalfPlaneSet hCc hC
  have hfr_fwd : frontier (cayleyToUHP '' D) ⊆ C' :=
    frontier_image_subset_of_inverse_on_open UpperHalfPlane.isOpen_upperHalfPlaneSet
      sdiff_subset hK_comp hK_sub hCc.isClosed.isOpen_filledHull_sdiff
      hCc.isClosed.frontier_filledHull_sdiff_subset hbij.mapsTo hgf hfg hf_cont hg_cont
  have hfD_bdd : Bornology.IsBounded (cayleyToUHP '' D) :=
    (hK_comp.image_of_continuousOn (hf_cont.mono hK_sub)).isBounded.subset
      (image_mono sdiff_subset)
  have h_fwd : cayleyToUHP '' D ⊆ D' := by
    have hsub := TauCeti.subset_filledHull_of_frontier_subset hfD_bdd hfr_fwd
    refine fun z hz ↦ ⟨hsub hz, ?_⟩
    rcases hz with ⟨w, hwD, rfl⟩
    rintro ⟨w', hw'C, heq⟩
    have hw'eq : w' = w := hbij.injOn (hC hw'C) (hK_sub hwD.1) heq
    exact hwD.2 (hw'eq ▸ hw'C)
  have hC_eq : uhpToCayley '' C' = C := by
    ext w
    constructor
    · rintro ⟨z, ⟨x, hxC, rfl⟩, rfl⟩
      rwa [hgf x (hC hxC)]
    · intro hwC
      exact ⟨cayleyToUHP w, mem_image_of_mem _ hwC, hgf w (hC hwC)⟩
  have hfr_bwd : frontier (uhpToCayley '' D') ⊆ C := by
    rw [← hC_eq]
    exact frontier_image_subset_of_inverse_on_open Metric.isOpen_ball sdiff_subset hK'_comp hK'_sub
      hC'_comp.isClosed.isOpen_filledHull_sdiff hC'_comp.isClosed.frontier_filledHull_sdiff_subset
      hbij_inv.mapsTo hfg hgf hg_cont hf_cont
  have hgD'_bdd : Bornology.IsBounded (uhpToCayley '' D') :=
    (hK'_comp.image_of_continuousOn (hg_cont.mono hK'_sub)).isBounded.subset
      (image_mono sdiff_subset)
  have h_bwd : D' ⊆ cayleyToUHP '' D := by
    have hsub := TauCeti.subset_filledHull_of_frontier_subset hgD'_bdd hfr_bwd
    intro z hz
    have hgz_K : uhpToCayley z ∈ K := hsub ⟨z, hz, rfl⟩
    have hgz_not_C : uhpToCayley z ∉ C := by
      intro hCmem
      exact hz.2 ⟨uhpToCayley z, hCmem, hfg z (hK'_sub hz.1)⟩
    exact ⟨uhpToCayley z, ⟨hgz_K, hgz_not_C⟩, hfg z (hK'_sub hz.1)⟩
  exact Subset.antisymm h_fwd h_bwd

/-- Preservation of Poincaré area measure under the Cayley transform for any measurable
`s ⊆ Metric.ball 0 1` and any `κ : ℝ`. -/
theorem Complex.poincareAreaMeasure_eq_upperHalfPlane_image_cayley (κ : ℝ) {s : Set ℂ}
    (hs : MeasurableSet s) (hsb : s ⊆ Metric.ball (0 : ℂ) 1) :
    Complex.poincareAreaMeasure κ s =
      UpperHalfPlane.poincareAreaMeasure κ ((fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' s) := by
  have him_eq : cayleyToUHP '' s = UpperHalfPlane.upperHalfPlaneSet ∩ uhpToCayley ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hz : cayleyToUHP w ∈ UpperHalfPlane.upperHalfPlaneSet :=
        TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hsb hw)
      have hw1 : w ≠ 1 := by
        rintro rfl
        have := hsb hw
        simp at this
      have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
      refine ⟨hz, ?_⟩
      change uhpToCayley (cayleyToUHP w) ∈ s
      have hinv : uhpToCayley (cayleyToUHP w) = w := by
        dsimp only [uhpToCayley, cayleyToUHP]
        field_simp
        ring
      rwa [hinv]
    · rintro ⟨hz, hzs⟩
      exact ⟨uhpToCayley z, hzs, TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))⟩
  have hmeas_uhp : Measurable uhpToCayley := by
    rw [show uhpToCayley = fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I) from rfl]
    fun_prop
  have him_meas : MeasurableSet (cayleyToUHP '' s) := by
    rw [him_eq]
    exact UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet.inter (hmeas_uhp hs)
  have him_uhp : cayleyToUHP '' s ∩ UpperHalfPlane.upperHalfPlaneSet = cayleyToUHP '' s := by
    refine inter_eq_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hsb hw)
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ cayleyToUHP w := fun w hw ↦ by
    have hw1 : w ≠ 1 := by
      rintro rfl
      have := hsb hw
      simp at this
    exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).differentiableAt
  have hinj : InjOn cayleyToUHP s :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn.mono hsb
  rw [Complex.poincareAreaMeasure_apply κ hs, inter_eq_left.mpr hsb,
    show (fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w)) '' s = cayleyToUHP '' s from rfl,
    UpperHalfPlane.poincareAreaMeasure_apply κ him_meas, him_uhp,
    TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff hs hinj]
  refine setLIntegral_congr_fun hs fun w hw ↦ ?_
  have hwB : w ∈ Metric.ball (0 : ℂ) 1 := hsb hw
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hwB
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hder : deriv cayleyToUHP w = 2 * Complex.I / (1 - w) ^ 2 :=
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).deriv
  have hen : ‖deriv cayleyToUHP w‖ₑ ^ 2 = ENNReal.ofReal (4 / ‖1 - w‖ ^ 4) := by
    rw [hder, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_div, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, norm_pow, div_pow]
    congr 1
    ring
  have him_w : (cayleyToUHP w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 :=
    Complex.im_I_mul_one_add_div_one_sub w
  rw [hen, him_w, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1w : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  field_simp

/-- Preservation of Poincaré curve length under the Cayley transform for any continuous curve `γ`
on `uIcc a b` whose interior stays in `Metric.ball 0 1`. -/
theorem UpperHalfPlane.poincareLength_comp_cayley (κ : ℝ) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hball : ∀ t ∈ uIoo a b, γ t ∈ Metric.ball (0 : ℂ) 1) :
    UpperHalfPlane.poincareLength κ (fun t ↦ Complex.I * (1 + γ t) / (1 - γ t)) a b =
      Complex.poincareLength κ γ a b := by
  rw [UpperHalfPlane.poincareLength_def, Complex.poincareLength_def,
    ← Icc_min_max, ← restrict_Ioo_eq_restrict_Icc, Ioo_min_max]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hwB : γ t ∈ Metric.ball (0 : ℂ) 1 := hball t ht
  have hw1 : γ t ≠ 1 := by
    rintro h
    rw [h] at hwB
    simp at hwB
  have h1w : ‖1 - γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw1.symm)
  have hcont_at : ContinuousAt γ t :=
    (hγ.mono uIoo_subset_uIcc_self t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have him : (Complex.I * (1 + γ t) / (1 - γ t)).im = (1 - ‖γ t‖ ^ 2) / ‖1 - γ t‖ ^ 2 :=
    Complex.im_I_mul_one_add_div_one_sub (γ t)
  have heq_comp : (fun s ↦ Complex.I * (1 + γ s) / (1 - γ s)) = cayleyToUHP ∘ γ := rfl
  rw [heq_comp]
  by_cases hd : DifferentiableAt ℝ γ t
  · have hc_der : HasDerivAt cayleyToUHP (2 * Complex.I / (1 - γ t) ^ 2) (γ t) :=
      TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1
    have hcomp : HasDerivAt (cayleyToUHP ∘ γ)
        (deriv γ t * (2 * Complex.I / (1 - γ t) ^ 2)) t := by
      simpa [smul_eq_mul] using hc_der.scomp t hd.hasDerivAt
    rw [hcomp.deriv, norm_mul, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, norm_pow, him]
    have h1n : ‖γ t‖ ^ 2 < 1 := by
      have := mem_ball_zero_iff.mp hwB
      nlinarith [norm_nonneg (γ t)]
    field_simp
  · have hnd : ¬ DifferentiableAt ℝ (cayleyToUHP ∘ γ) t := by
      intro hc
      have hUHP : cayleyToUHP (γ t) ∈ UpperHalfPlane.upperHalfPlaneSet :=
        TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hwB
      have hden0 : cayleyToUHP (γ t) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hUHP)
      have hg_diff : DifferentiableAt ℂ uhpToCayley (cayleyToUHP (γ t)) :=
        ((differentiableAt_id.sub (differentiableAt_const _)).div
          (differentiableAt_id.add (differentiableAt_const _)) hden0)
      have hg_real : DifferentiableAt ℝ uhpToCayley (cayleyToUHP (γ t)) :=
        hg_diff.restrictScalars ℝ
      have hev : (uhpToCayley ∘ (cayleyToUHP ∘ γ)) =ᶠ[nhds t] γ := by
        have hnhds : ∀ᶠ s in nhds t, γ s ∈ Metric.ball (0 : ℂ) 1 :=
          hcont_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hwB)
        filter_upwards [hnhds] with s hs
        have hs1 : γ s ≠ 1 := by
          rintro h
          rw [h] at hs
          simp at hs
        have h1s : 1 - γ s ≠ 0 := sub_ne_zero.mpr hs1.symm
        dsimp only [Function.comp_apply, uhpToCayley, cayleyToUHP]
        field_simp
        ring
      exact hd ((hg_real.comp t hc).congr_of_eventuallyEq hev.symm)
    rw [deriv_zero_of_not_differentiableAt hd,
      deriv_zero_of_not_differentiableAt hnd, norm_zero, mul_zero, mul_zero]
