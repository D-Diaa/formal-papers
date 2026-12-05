module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Moment
public import PaperLib.Geometry.Polygon.Regular.Inradius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Geometric Power-Moment Evaluation and Fejes Tóth's Inequality

Exact geometric evaluation of the central `r`-th power moment of an inradius-parameterized regular
planar `n`-gon (`Polygon.setIntegral_norm_rpow_hull_regularOfInradius`) and Fejes Tóth's moment
inequality for strictly positively convex planar `n`-gons
(`Polygon.regularMoment_le_setIntegral_norm_sub_rpow`), proved under standard Lean axioms.

## Main declarations

* `Polygon.setIntegral_norm_rpow_hull_regularOfInradius`
* `Polygon.regularMoment_le_setIntegral_norm_sub_rpow`
-/

public section

open Filter MeasureTheory Set Topology EuclideanGeometry
open Real (tan cos sin arctan sqrt pi_pos mul_rpow div_rpow rpow_add rpow_le_rpow rpow_lt_rpow
  rpow_pos_of_pos rpow_mul rpow_nonneg rpow_neg rpow_neg_one rpow_natCast rpow_one one_rpow
  rpow_zero rpow_two rpow_add_one rpow_one_add' rpow_sub rpow_sub_one zero_rpow inv_rpow sq_sqrt
  sqrt_pos sqrt_eq_rpow tan_eq_sin_div_cos tan_neg tan_arctan arctan_tan cos_pos_of_mem_Ioo
  tan_pos_of_pos_of_lt_pi_div_two strictMonoOn_tan hasDerivAt_tan continuous_cos sin_sq_add_cos_sq
  contDiff_sin contDiff_cos arctan_strictMono neg_pi_div_two_lt_arctan arctan_lt_pi_div_two
  norm_of_nonneg)
open intervalIntegral (integral_mono_on integral_comp_mul_deriv integral_hasDerivAt_right
  integral_eq_sub_of_hasDerivAt integral_add_adjacent_intervals mul_integral_comp_mul_right
  mul_integral_comp_mul_left integral_of_le)
open scoped ContDiff Real RealInnerProductSpace

namespace Polygon

private lemma pi_div_mem_Ioo_of_two_lt {k : ℝ} (hk : 2 < k) : π / k ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨div_pos pi_pos (by linarith), div_lt_div_of_pos_left pi_pos two_pos hk⟩

private lemma tan_pi_div_pos_of_two_lt {k : ℝ} (hk : 2 < k) : 0 < tan (π / k) :=
  tan_pos_of_pos_of_lt_pi_div_two (pi_div_mem_Ioo_of_two_lt hk).1 (pi_div_mem_Ioo_of_two_lt hk).2

private noncomputable def momentAuxJ (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 + s ^ 2 * t ^ 2) ^ (r / 2)

private lemma momentAuxJ_mul_eq_integral (r t : ℝ) :
    t * momentAuxJ r t = ∫ u in (0 : ℝ)..t, (1 + u ^ 2) ^ (r / 2) := by
  have h := mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := t)
    (f := fun u : ℝ ↦ (1 + u ^ 2) ^ (r / 2))
  simpa [momentAuxJ, mul_pow] using h

private lemma hasDerivAt_tan_eq_one_add_sq {γ : ℝ} (hγ : γ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt tan (1 + tan γ ^ 2) γ := by
  have hc : 0 < cos γ := cos_pos_of_mem_Ioo hγ
  refine (hasDerivAt_tan hc.ne').congr_deriv ?_
  rw [tan_eq_sin_div_cos, div_pow]; field_simp [hc.ne']; linarith [sin_sq_add_cos_sq γ]

/-! ### Section 3: Geometric Evaluation on Regular Polygons and Fejes Tóth's Inequality -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev o₂ := stdPlaneOrientation

private def rightTriSet (h a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ h ∧ p.1 * a ≤ p.2 ∧ p.2 ≤ p.1 * b}

private lemma isClosed_rightTriSet (h a b : ℝ) : IsClosed (rightTriSet h a b) := by
  rw [show rightTriSet h a b = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | p.1 ≤ h} ∩ ({p | p.1 * a ≤ p.2} ∩ {p |
    p.2 ≤ p.1 * b})) by ext p; rfl]; exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_const).inter <| (isClosed_le (continuous_fst.mul
    continuous_const) continuous_snd).inter (isClosed_le continuous_snd (continuous_fst.mul
    continuous_const))

private noncomputable def eProdE2 : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma eProdE2_apply (x : E2) : eProdE2 x = (x 0, x 1) := rfl

private lemma measurePreserving_eProdE2 : MeasurePreserving eProdE2 volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
  (volume_preserving_finTwoArrow ℝ)

private lemma preimage_eProdE2_rightTriSet {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) :
    eProdE2 ⁻¹' rightTriSet h a b = convexHull ℝ ({0, !₂[h, h * a], !₂[h, h * b]} : Set E2) := by
  let S : Set E2 := {0, !₂[h, h * a], !₂[h, h * b]}; apply Subset.antisymm
  · intro x hx; change 0 ≤ x 0 ∧ x 0 ≤ h ∧ x 0 * a ≤ x 1 ∧ x 1 ≤ x 0 * b at hx
    rcases hx with ⟨hx0, hxh, hxa, hxb⟩
    have h0S : (0 : E2) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have haS : !₂[h, h * a] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hbS : !₂[h, h * b] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
    · have hx0' : x 0 = 0 := hx_zero.symm
      have hxeq : x = 0 := by
        ext i; fin_cases i
        · exact hx0'
        · simp; rw [hx0', zero_mul] at hxa hxb; linarith
      rw [hxeq]; exact h0S
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · have hx1 : x 1 = x 0 * a := le_antisymm hxb hxa; convert (convex_convexHull ℝ S) h0S haS
          (sub_nonneg.mpr ((div_le_one hh).mpr hxh)) (div_nonneg hx_pos.le hh.le) (sub_add_cancel 1
          (x 0 / h)) using 1; ext i; fin_cases i <;> simp [hx1] <;> field_simp [hh.ne']
      · let t := (x 1 - x 0 * a) / (x 0 * (b - a))
        have hden : 0 < x 0 * (b - a) := mul_pos hx_pos (sub_pos.mpr hab_lt)
        have hq := (convex_convexHull ℝ S) haS hbS (sub_nonneg.mpr ((div_le_one hden).mpr
          (by linarith [hxb]))) (div_nonneg (sub_nonneg.mpr hxa) hden.le) (sub_add_cancel 1 t)
        convert (convex_convexHull ℝ S) h0S hq (sub_nonneg.mpr ((div_le_one hh).mpr hxh))
          (div_nonneg hx_pos.le hh.le) (sub_add_cancel 1 (x 0 / h)) using 1; ext i; fin_cases i
        · simp; field_simp [hh.ne']; ring
        · simp; field_simp [hh.ne', hx_pos.ne', (sub_pos.mpr hab_lt).ne']; ring
  · refine convexHull_min (fun v hv ↦ ?_) fun x hx y hy u v hu hv _ ↦ ?_
    · rcases hv with rfl | rfl | rfl <;>
        simp [eProdE2_apply, rightTriSet, hh.le, mul_le_mul_of_nonneg_left hab hh.le]
    · change 0 ≤ x 0 ∧ x 0 ≤ h ∧ x 0 * a ≤ x 1 ∧ x 1 ≤ x 0 * b at hx; change 0 ≤ y 0 ∧ y 0 ≤ h ∧ y
        0 * a ≤ y 1 ∧ y 1 ≤ y 0 * b at hy; change 0 ≤ u * x 0 + v * y 0 ∧ u * x 0 + v * y 0 ≤ h ∧
        (u * x 0 + v * y 0) * a ≤ u * x 1 + v * y 1 ∧ u * x 1 + v * y 1 ≤ (u * x 0 + v * y 0) * b
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma setIntegral_norm_rpow_rightTri {r h a b : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (hab : a ≤ b)
    : ∫ x in convexHull ℝ ({0, !₂[h, h * a], !₂[h, h * b]} : Set E2), ‖x‖ ^ r = (h ^ (r + 2) / (r +
    2)) * ∫ s in a..b, (1 + s ^ 2) ^ (r / 2) := by
  let S := rightTriSet h a b
  have hS_meas : MeasurableSet S := (isClosed_rightTriSet h a b).measurableSet
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2) ^ (r / 2)
  have hnorm_eq : ∀ x : E2, ‖x‖ ^ r = g (eProdE2 x) := fun x ↦ (by
    rw [show ‖x‖ = sqrt (x 0 ^ 2 + x 1 ^ 2) by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp,
      sqrt_eq_rpow, ← rpow_mul (by positivity)]; dsimp [g, eProdE2_apply]; congr 1; ring)
  simp_rw [hnorm_eq, ← preimage_eProdE2_rightTriSet hh hab]
  rw [measurePreserving_eProdE2.setIntegral_preimage_emb eProdE2.measurableEmbedding g S]
  have hS_sub : S ⊆ Icc 0 h ×ˢ Icc (min (h * a) 0) (max (h * b) 0) :=
    fun p ⟨hp0, hph, hpa, hpb⟩ ↦ ⟨⟨hp0, hph⟩,
      ⟨by cases le_total 0 a <;> nlinarith [min_le_left (h * a) 0, min_le_right (h * a) 0],
        by cases le_total 0 b <;> nlinarith [le_max_left (h * b) 0, le_max_right (h * b) 0]⟩⟩
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_rightTriSet h a b) hS_sub
  have hg_cont : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by positivity)
  rw [← integral_indicator hS_meas, integral_prod _
    ((integrable_indicator_iff hS_meas).mpr (hg_cont.continuousOn.integrableOn_compact hS_comp))]
  have hout : ∀ x ∉ Icc (0 : ℝ) h, (∫ y : ℝ, S.indicator g (x, y)) = 0 := fun x hx ↦ (by
    rw [show (fun y : ℝ ↦ S.indicator g (x, y)) = 0 from funext fun y ↦ indicator_of_notMem (fun
      (hxy : (x, y) ∈ S) ↦ hx ⟨hxy.1, hxy.2.1⟩) _]; simp)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← restrict_Ioc_eq_restrict_Icc, ← integral_of_le hh.le]
  have hin : ∀ x ∈ Ioo (0 : ℝ) h, (∫ y : ℝ, S.indicator g (x, y)) =
      x ^ (r + 1) * ∫ s in a..b, (1 + s ^ 2) ^ (r / 2) := fun x hx ↦ by
    have hind_y : (fun y : ℝ ↦ S.indicator g (x, y)) =
        (Icc (x * a) (x * b)).indicator (fun y ↦ (x ^ 2 + y ^ 2) ^ (r / 2)) := by
      ext y; by_cases hy : y ∈ Icc (x * a) (x * b)
      · simp [hy, show (x, y) ∈ S from ⟨hx.1.le, hx.2.le, hy.1, hy.2⟩, g]
      · simp [hy, show (x, y) ∉ S from fun hS ↦ hy ⟨hS.2.2.1, hS.2.2.2⟩]
    rw [hind_y, integral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc, ←
      integral_of_le (mul_le_mul_of_nonneg_left hab hx.1.le), ← mul_integral_comp_mul_left (a := a)
      (b := b) (c := x) (f := fun y : ℝ ↦ (x ^ 2 + y ^ 2) ^ (r / 2))]
    simp_rw [show ∀ s : ℝ, (x ^ 2 + (x * s) ^ 2) ^ (r / 2) = x ^ r * (1 + s ^ 2) ^ (r / 2) from
      fun s ↦ by rw [show x ^ 2 + (x * s) ^ 2 = x ^ 2 * (1 + s ^ 2) by ring,
        mul_rpow (sq_nonneg x) (by positivity), ← rpow_natCast x 2,
        ← rpow_mul hx.1.le]; congr 2; push_cast; ring]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      ← rpow_one_add' hx.1.le (by linarith : 1 + r ≠ 0), add_comm 1 r]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 h → (∫ y : ℝ, S.indicator g (x, y)) = x ^ (r + 1) * ∫ s in
      a..b, (1 + s ^ 2) ^ (r / 2) := (by
    rw [uIoc_of_le hh.le]; have hnh : ∀ᵐ x : ℝ ∂volume, x ≠ h := ae_iff.mpr (by simp)
    filter_upwards [hnh] with x hx hmem using hin x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const, integral_rpow
    (Or.inl (by linarith)), show r + 1 + 1 = r + 2 by ring, zero_rpow (by linarith), sub_zero]

private noncomputable def rotE2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := !₂[c * x 0 + s * x 1, -s * x 0 + c * x 1]
  invFun y := !₂[c * y 0 - s * y 1, s * y 0 + c * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' m x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 0 * hcs
    · linear_combination x 1 * hcs
  right_inv y := by
    ext i; fin_cases i <;> simp
    · linear_combination y 0 * hcs
    · linear_combination y 1 * hcs
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Fin.isValue,
      Real.norm_eq_abs, sq_abs]; change sqrt ((c * x 0 + s * x 1) ^ 2 + (-s * x 0 + c * x 1) ^ 2) =
      sqrt (x 0 ^ 2 + x 1 ^ 2); congr 1; linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs

private noncomputable def toComplexE2 (v : E2) : ℂ := ⟨v 0, v 1⟩

private lemma sector_eval_of_areaForm_pos {r : ℝ} (hr : 0 < r) {p q : E2} (hpq : 0 < o₂.areaForm p
    q) : ∃ h > 0, ∃ a b : ℝ, a < b ∧ volume.real (convexHull ℝ ({0, p, q} : Set E2)) = (1 / 2) * h
    ^ 2 * (b - a) ∧ (1 / 2) * h ^ 2 * (b - a) = (1 / 2) * o₂.areaForm p q ∧ arctan b - arctan a =
    Complex.arg (toComplexE2 q / toComplexE2 p) ∧ (∫ x in convexHull ℝ ({0, p, q} : Set E2), ‖x‖ ^
    r) = (h ^ (r + 2) / (r + 2)) * ∫ s in a..b, (1 + s ^ 2) ^ (r / 2) := by
  rw [stdPlaneOrientation_areaForm_apply] at hpq ⊢
  have hL : 0 < ‖q - p‖ := norm_pos_iff.mpr fun h0 ↦ (by rw [sub_eq_zero.mp h0] at hpq; linarith)
  set L := ‖q - p‖
  have hL_sq : L ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := (by
    dsimp [L]; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_sqrt (by positivity)]; simp)
  set c := (q 1 - p 1) / L; set s := -(q 0 - p 0) / L
  have hcs : c ^ 2 + s ^ 2 = 1 := (by dsimp [c, s]; field_simp [hL.ne']; linarith [hL_sq])
  let U := rotE2 c s hcs; set h := (p 0 * q 1 - p 1 * q 0) / L; have hh : 0 < h := div_pos hpq hL
  set a := (-s * p 0 + c * p 1) / h; set b := (-s * q 0 + c * q 1) / h
  have hba : b - a = L / h := (by dsimp [a, b, c, s]; rw [← sub_div]; congr 1; field_simp [hL.ne'];
                                    linarith [hL_sq])
  have hab : a < b := sub_pos.mp (hba ▸ div_pos hL hh)
  have hUp : U p = !₂[h, h * a] := (by ext i; fin_cases i <;> simp [U, rotE2, c, s, h, a,
                                         mul_div_cancel₀ _ hh.ne']; field_simp [hL.ne']; ring)
  have hUq : U q = !₂[h, h * b] := (by ext i; fin_cases i <;> simp [U, rotE2, c, s, h, b,
                                         mul_div_cancel₀ _ hh.ne']; field_simp [hL.ne']; ring)
  have hpre : convexHull ℝ ({0, p, q} : Set E2) = U ⁻¹' convexHull ℝ ({0, !₂[h, h * a], !₂[h, h *
      b]} : Set E2) := (by
    have himg : U '' convexHull ℝ ({0, p, q} : Set E2) = convexHull ℝ ({0, !₂[h, h * a], !₂[h, h *
        b]} : Set E2) := (by simpa [image_insert_eq, hUp, hUq] using
                               U.toLinearEquiv.toLinearMap.image_convexHull ({0, p, q} : Set E2))
    rw [← himg, preimage_image_eq _ U.injective])
  have hmomp_nn : ∀ q' : ℝ, 0 ≤ q' → (∫ x in convexHull ℝ ({0, p, q} : Set E2), ‖x‖ ^ q') = (h ^
      (q' + 2) / (q' + 2)) * ∫ u in a..b, (1 + u ^ 2) ^ (q' / 2) := fun q' hq' ↦ (by
    have htr := U.measurePreserving.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding
      (fun y : E2 ↦ ‖y‖ ^ q') (convexHull ℝ ({0, !₂[h, h * a], !₂[h, h * b]} : Set E2))
    simp_rw [U.norm_map] at htr; rw [hpre, htr, setIntegral_norm_rpow_rightTri hq' hh hab.le])
  have hvol : volume.real (convexHull ℝ ({0, p, q} : Set E2)) = (1 / 2) * h ^ 2 * (b - a) := (by
    have h0 := hmomp_nn 0 le_rfl; simp only [rpow_zero, zero_add, zero_div, rpow_two,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, setIntegral_one_eq_measureReal] at h0
    rw [h0]; ring)
  have harg : arctan b - arctan a = Complex.arg (toComplexE2 q / toComplexE2 p) := by
    let u : ℂ := ⟨c, -s⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have hc0 : c = 0 := (by simpa [u] using congr_arg Complex.re hu0)
      have hs0 : -s = 0 := (by simpa [u] using congr_arg Complex.im hu0); nlinarith [hcs, hc0, hs0]
    have hu_mul : ∀ v, u * toComplexE2 v = toComplexE2 (U v) := fun v ↦ Complex.ext
      (by simp [u, toComplexE2, U, rotE2]) (by simp [u, toComplexE2, U, rotE2]; ring)
    have h1a : toComplexE2 !₂[h, h * a] = (h : ℂ) * ⟨1, a⟩ :=
      Complex.ext (by simp [toComplexE2]) (by simp [toComplexE2])
    have h1b : toComplexE2 !₂[h, h * b] = (h : ℂ) * ⟨1, b⟩ :=
      Complex.ext (by simp [toComplexE2]) (by simp [toComplexE2])
    have hquot : toComplexE2 q / toComplexE2 p = (⟨1, b⟩ : ℂ) / (⟨1, a⟩ : ℂ) := (by
      rw [← mul_div_mul_left (toComplexE2 q) (toComplexE2 p) hu_ne, hu_mul q, hu_mul p, hUp, hUq,
        h1a, h1b, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hh.ne')])
    have harg_1 : ∀ t : ℝ, Complex.arg (⟨1, t⟩ : ℂ) = arctan t := fun t ↦ (by
      have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl
        (by simp : (0 : ℝ) < (⟨1, t⟩ : ℂ).re)); rw [← arctan_tan (abs_lt.mp habs).1 (abs_lt.mp
        habs).2, Complex.tan_arg]; simp)
    rw [hquot, Complex.arg_div_of_re_pos (by simp) (by simp), harg_1 b, harg_1 a]
  exact ⟨h, hh, a, b, hab, hvol, by rw [hba]; dsimp [h]; field_simp [hh.ne', hL.ne'], harg,
    hmomp_nn r hr.le⟩

private lemma sector_symmetrization_nonneg {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) (hsum : 0 ≤ a +
    b) : 0 ≤ ∫ s in a..b, (2 * s - (a + b)) * (1 + s ^ 2) ^ (r / 2) := by
  let f : ℝ → ℝ := fun s ↦ (2 * s - (a + b)) * (1 + s ^ 2) ^ (r / 2)
  have hf_cont : Continuous f := (by fun_prop : Continuous fun s : ℝ ↦ 2 * s - (a + b)).mul
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by positivity))
  have hf_sub_cont : Continuous (fun s ↦ f (a + b - s)) := hf_cont.comp (by fun_prop)
  have hsub := intervalIntegral.integral_comp_sub_left f (a + b) (a := a) (b := b)
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at hsub
  have h2 : 2 * ∫ s in a..b, f s = ∫ s in a..b, (f s + f (a + b - s)) := (by
    rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable a b)
      (hf_sub_cont.intervalIntegrable a b), hsub]; ring)
  suffices hnn : 0 ≤ ∫ s in a..b, (f s + f (a + b - s)) by linarith
  refine intervalIntegral.integral_nonneg hab fun s _ ↦ ?_; rw [show f s + f (a + b - s) = (2 * s -
    (a + b)) * ((1 + s ^ 2) ^ (r / 2) - (1 + (a + b - s) ^ 2) ^ (r / 2)) by dsimp [f]; ring]
  rcases le_total 0 (2 * s - (a + b)) with hpos | hneg
  · exact mul_nonneg hpos (sub_nonneg.mpr (rpow_le_rpow (by positivity)
      (by nlinarith [mul_nonneg hpos hsum]) (by positivity)))
  · exact mul_nonneg_of_nonpos_of_nonpos hneg (sub_nonpos.mpr (rpow_le_rpow (by positivity)
      (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hsum]) (by positivity)))

private lemma integral_symm_rpow_eq_momentAuxJ (r t : ℝ) :
    ∫ s in (-t)..t, (1 + s ^ 2) ^ (r / 2) = 2 * t * momentAuxJ r t := by
  let g : ℝ → ℝ := fun s ↦ (1 + s ^ 2) ^ (r / 2)
  have hg : Continuous g := Continuous.rpow_const (by fun_prop) fun s ↦ Or.inl (by positivity)
  have hsp := integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable (-t) 0) (hg.intervalIntegrable 0 t)
  have hl : ∫ s in (-t)..0, g s = ∫ s in (0 : ℝ)..t, g s := by
    have hn := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := t)
    simp only [neg_zero] at hn
    exact hn.symm.trans (intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; ring_nf)
  change ∫ s in (-t)..t, g s = 2 * t * momentAuxJ r t
  rw [← hsp, hl, ← two_mul, mul_assoc, momentAuxJ_mul_eq_integral]

private lemma sector_moment_ge_isosceles {r h a b : ℝ} (hr : 0 < r) (hh : 0 < h) (hab : a < b) :
    let u := (1 / 2) * h ^ 2 * (b - a); let γ := (arctan b - arctan a) / 2
    (γ / π) * regularMoment r (π * u / γ) (π / γ) ≤
      (h ^ (r + 2) / (r + 2)) * ∫ s in a..b, (1 + s ^ 2) ^ (r / 2) := by
  intro u γ
  have ha_lt := (⟨neg_pi_div_two_lt_arctan a, arctan_lt_pi_div_two a⟩ : -(π / 2) < arctan a ∧
    arctan a < π / 2)
  have hb_lt := (⟨neg_pi_div_two_lt_arctan b, arctan_lt_pi_div_two b⟩ : -(π / 2) < arctan b ∧
    arctan b < π / 2); have hγ_pos : 0 < γ := (by dsimp [γ]; linarith [arctan_strictMono hab])
  have hγ_ub : γ < π / 2 := (by dsimp [γ]; linarith [ha_lt.1, hb_lt.2])
  set ψ₀ := (arctan a + arctan b) / 2
  have hψ₀_mem : |ψ₀| < π / 2 - γ := abs_lt.mpr ⟨by dsimp [ψ₀, γ]; linarith [ha_lt.1],
    by dsimp [ψ₀, γ]; linarith [hb_lt.2]⟩; let g_int : ℝ → ℝ := fun s ↦ (1 + s ^ 2) ^ (r / 2)
  have hg_cont : Continuous g_int := Continuous.rpow_const (by fun_prop) fun s ↦ Or.inl
    (by positivity)
  let F : ℝ → ℝ := fun ψ ↦ (∫ s in tan (ψ - γ)..tan (ψ + γ), g_int s) * (tan (ψ + γ) - tan (ψ - γ))
    ^ (-(r / 2 + 1)); have htan_lt : ∀ ψ ∈ Ico (0 : ℝ) (π / 2 - γ), tan (ψ - γ) < tan (ψ + γ) ∧ 0 ≤
                          tan (ψ - γ) + tan (ψ + γ) := fun ψ hψ ↦ (by
                        have hm1 : ψ - γ ∈ Ioo (-(π / 2)) (π / 2) :=
                          ⟨by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub],
                          by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub]⟩
                        have hm2 : ψ + γ ∈ Ioo (-(π / 2)) (π / 2) :=
                          ⟨by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub],
                          by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub]⟩
                        have hm3 : γ - ψ ∈ Ioo (-(π / 2)) (π / 2) :=
                          ⟨by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub],
                          by linarith [hψ.1, hψ.2, hγ_pos, hγ_ub]⟩
                        have hle := strictMonoOn_tan.monotoneOn hm3 hm2 (by linarith [hψ.1])
                        rw [show γ - ψ = -(ψ - γ) by ring, tan_neg] at hle; exact ⟨strictMonoOn_tan
                          hm1 hm2 (by linarith), by linarith⟩)
  have hF_mono : MonotoneOn F (Ico 0 (π / 2 - γ)) := by
    have hD_open : ∀ ψ ∈ Ioo (-(π / 2 - γ)) (π / 2 - γ), HasDerivAt F ((tan (ψ + γ) - tan (ψ - γ))
        ^ (-(r / 2 + 1)) * ((r / 2 + 1) * ∫ s in tan (ψ - γ)..tan (ψ + γ), (2 * s - (tan (ψ - γ) +
        tan (ψ + γ))) * g_int s)) ψ := fun ψ hψ ↦ (by
      have hm1 : ψ - γ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      have hm2 : ψ + γ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      set a_ψ := tan (ψ - γ); set b_ψ := tan (ψ + γ)
      have hΔ : 0 < b_ψ - a_ψ := sub_pos.mpr (strictMonoOn_tan hm1 hm2 (by linarith))
      have hda : HasDerivAt (fun x ↦ tan (x - γ)) (1 + a_ψ ^ 2) ψ := (HasDerivAt.comp ψ
        (hasDerivAt_tan_eq_one_add_sq hm1) ((hasDerivAt_id ψ).sub_const γ)).congr_deriv
        (by dsimp [a_ψ]; ring)
      have hdb : HasDerivAt (fun x ↦ tan (x + γ)) (1 + b_ψ ^ 2) ψ := (HasDerivAt.comp ψ
        (hasDerivAt_tan_eq_one_add_sq hm2) ((hasDerivAt_id ψ).add_const γ)).congr_deriv
        (by dsimp [b_ψ]; ring); let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g_int s
      have hdG : ∀ (f : ℝ → ℝ) (df : ℝ), HasDerivAt f df ψ → HasDerivAt (fun x ↦ G (f x)) (g_int (f
          ψ) * df) ψ := fun f df hdf ↦ (by
        change HasDerivAt (G ∘ f) (g_int (f ψ) * df) ψ; exact HasDerivAt.comp ψ
          (integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (f ψ))
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (f ψ))) hg_cont.continuousAt) hdf)
      have hdI : HasDerivAt (fun x ↦ ∫ s in tan (x - γ)..tan (x + γ), g_int s)
          (g_int b_ψ * (1 + b_ψ ^ 2) - g_int a_ψ * (1 + a_ψ ^ 2)) ψ :=
        ((hdG _ _ hdb).sub (hdG _ _ hda)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          dsimp only [G, Pi.sub_apply]
          linarith [integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable 0 (tan (x - γ)))
            (hg_cont.intervalIntegrable (tan (x - γ)) (tan (x + γ)))])
      have hd_pow : HasDerivAt (fun x ↦ (tan (x + γ) - tan (x - γ)) ^ (-(r / 2 + 1))) (-(r / 2 + 1)
        * (b_ψ - a_ψ) ^ (-(r / 2 + 1) - 1) * ((1 + b_ψ ^ 2) - (1 + a_ψ ^ 2))) ψ := ((hdb.sub
        hda).rpow_const (p := -(r / 2 + 1)) (Or.inl hΔ.ne')).congr_deriv
        (by dsimp only [Pi.sub_apply, a_ψ, b_ψ]; ring); refine (hdI.mul hd_pow).congr_deriv ?_
      have hpow_split : -(r / 2 + 1) * (b_ψ - a_ψ) ^ (-(r / 2 + 1) - 1) * ((1 + b_ψ ^ 2) - (1 + a_ψ
          ^ 2)) = -(r / 2 + 1) * (b_ψ - a_ψ) ^ (-(r / 2 + 1)) * (a_ψ + b_ψ) := (by
        rw [show (1 + b_ψ ^ 2) - (1 + a_ψ ^ 2) = (b_ψ - a_ψ) * (a_ψ + b_ψ) by ring, rpow_sub_one
          hΔ.ne']; field_simp [hΔ.ne'])
      have hftc_ab : g_int b_ψ * (1 + b_ψ ^ 2) - g_int a_ψ * (1 + a_ψ ^ 2) = (r / 2 + 1) * ∫ s in
          a_ψ..b_ψ, 2 * s * g_int s := (by
        have hprim : ∀ s ∈ uIcc a_ψ b_ψ, HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ (r / 2 + 1)) ((r / 2
          + 1) * (2 * s * g_int s)) s := fun s _ ↦ (((hasDerivAt_pow 2 s).const_add 1).rpow_const
          (p := r / 2 + 1) (Or.inl (by positivity))).congr_deriv
          (by dsimp [g_int]; rw [show r / 2 + 1 - 1 = r / 2 by ring]; ring)
        have hint_eq := integral_eq_sub_of_hasDerivAt hprim ((continuous_const.mul
          ((continuous_const.mul continuous_id).mul hg_cont) ).intervalIntegrable _ _)
        rw [intervalIntegral.integral_const_mul] at hint_eq; linarith [hint_eq, show (1 + b_ψ ^ 2)
          ^ (r / 2 + 1) = g_int b_ψ * (1 + b_ψ ^ 2)
          by dsimp [g_int]; rw [← rpow_add_one (by positivity)], show (1 + a_ψ ^ 2) ^ (r / 2 + 1) =
          g_int a_ψ * (1 + a_ψ ^ 2) by dsimp [g_int]; rw [← rpow_add_one (by positivity)]])
      have hlin_int : (∫ s in a_ψ..b_ψ, (2 * s - (a_ψ + b_ψ)) * g_int s) = (∫ s in a_ψ..b_ψ, 2 * s
          * g_int s) - (a_ψ + b_ψ) * ∫ s in a_ψ..b_ψ, g_int s := (by
        simp_rw [sub_mul]; rw [intervalIntegral.integral_sub (f := fun s ↦ 2 * s * g_int s) (g :=
          fun s ↦ (a_ψ + b_ψ) * g_int s) (((continuous_const.mul continuous_id).mul
          hg_cont).intervalIntegrable _ _) ((continuous_const.mul hg_cont).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul])
      dsimp only [a_ψ, b_ψ] at hpow_split hftc_ab hlin_int ⊢
      rw [hpow_split, hftc_ab, hlin_int]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2 - γ))
      (fun ψ hψ ↦ (hD_open ψ ⟨by linarith [hψ.1, hψ.2], hψ.2⟩).continuousAt.continuousWithinAt)
      (by rw [interior_Ico]; exact fun ψ hψ ↦
        (hD_open ψ ⟨by linarith [hψ.1, hψ.2], hψ.2⟩).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ico]; intro ψ hψ; rw [(hD_open ψ ⟨by linarith [hψ.1, hψ.2], hψ.2⟩).deriv]
    have hlt := htan_lt ψ ⟨hψ.1.le, hψ.2⟩; exact mul_nonneg (rpow_nonneg (sub_pos.mpr hlt.1).le _)
      (mul_nonneg (by positivity) (sector_symmetrization_nonneg hr hlt.1.le hlt.2))
  have hF_even : ∀ ψ : ℝ, F (-ψ) = F ψ := fun ψ ↦ (by
    dsimp only [F]; rw [show -ψ - γ = -(ψ + γ) by ring, show -ψ + γ = -(ψ - γ) by ring, tan_neg,
      tan_neg, show -tan (ψ - γ) - -tan (ψ + γ) = tan (ψ + γ) - tan (ψ - γ) by ring]; congr 1
    have hneg := intervalIntegral.integral_comp_neg g_int (a := tan (ψ - γ)) (b := tan (ψ + γ))
    simp_rw [show ∀ s : ℝ, g_int (-s) = g_int s from fun s ↦ by dsimp [g_int]; ring_nf] at hneg
    exact hneg.symm)
  have hF0_le : F 0 ≤ F ψ₀ := (le_total 0 ψ₀).elim (fun hψ_nn ↦ hF_mono ⟨le_rfl,
    by linarith [abs_nonneg ψ₀, hψ₀_mem]⟩ ⟨hψ_nn, (abs_lt.mp hψ₀_mem).2⟩ hψ_nn) (fun hψ_neg ↦
    (hF_even ψ₀).symm ▸ hF_mono ⟨le_rfl, by linarith [abs_nonneg ψ₀, hψ₀_mem]⟩ ⟨by linarith,
    by linarith [(abs_lt.mp hψ₀_mem).1]⟩ (by linarith)); have hFψ₀ : F ψ₀ = (∫ s in a..b, g_int s)
                                                             * (b - a) ^ (-(r / 2 + 1)) := (by
                                                           dsimp [F]; rw [show ψ₀ - γ = arctan a
                                                             by dsimp [ψ₀, γ]; ring, show ψ₀ + γ =
                                                             arctan b by dsimp [ψ₀, γ]; ring,
                                                             tan_arctan, tan_arctan])
  set tγ := tan γ; have htγ : 0 < tγ := tan_pos_of_pos_of_lt_pi_div_two hγ_pos hγ_ub
  have hF0 : F 0 = 2 ^ (-(r / 2)) * tγ ^ (-r / 2) * momentAuxJ r tγ := (by
    have h2t : 0 < 2 * tγ := (by positivity); dsimp [F, g_int]; rw [zero_sub, zero_add, tan_neg,
      integral_symm_rpow_eq_momentAuxJ, show tγ - -tγ = 2 * tγ by ring, show 2 * tγ * momentAuxJ r
      tγ * (2 * tγ) ^ (-(r / 2 + 1)) = ((2 * tγ) * (2 * tγ) ^ (-(r / 2 + 1))) * momentAuxJ r tγ
      by ring, show (2 * tγ) * (2 * tγ) ^ (-(r / 2 + 1)) = (2 * tγ) ^ (-r / 2)
      by rw [← rpow_one_add' h2t.le (by linarith)]; congr 1; ring, mul_rpow two_pos.le htγ.le, show
      -r / 2 = -(r / 2) by ring]); have hk_gt : 2 < π / γ := (lt_div_iff₀ hγ_pos).mpr (by linarith)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu_pos : 0 < u := mul_pos (by positivity) hba_pos; rw [regularMoment_of_pos hr (div_pos
    (mul_pos pi_pos hu_pos) hγ_pos) hk_gt, show π / (π / γ) = γ from div_div_cancel₀ pi_pos.ne']
  rw [← show momentAuxJ r tγ = ∫ s in (0 : ℝ)..1, (1 + s ^ 2 * tγ ^ 2) ^ (r / 2) from rfl]
  have hpi_γ : 0 < π / γ := div_pos pi_pos hγ_pos
  have hlhs_eq : (γ / π) * (((π * u / γ) ^ (r / 2 + 1) / (r / 2 + 1)) * ((π / γ) * tγ) ^ (-r / 2) *
      momentAuxJ r tγ) = (h ^ (r + 2) / (r + 2)) * (b - a) ^ (r / 2 + 1) * F 0 := (by
    rw [hF0, show π * u / γ = (π / γ) * (2⁻¹ * h ^ 2 * (b - a)) by dsimp [u]; ring, mul_rpow
      hpi_γ.le (by positivity), mul_rpow (by positivity) hba_pos.le, mul_rpow (by positivity)
      (sq_nonneg h), mul_rpow hpi_γ.le htγ.le, inv_rpow zero_le_two, ← rpow_neg zero_le_two, ←
      rpow_natCast h 2, ← rpow_mul hh.le, show (2 : ℕ) * (r / 2 + 1) = r + 2 by push_cast; ring]
    have hpi_c : (γ / π) * (π / γ) ^ (r / 2 + 1) * (π / γ) ^ (-r / 2) = 1 := (by
      rw [mul_assoc, ← rpow_add hpi_γ, show r / 2 + 1 + -r / 2 = 1 by ring, rpow_one]
      field_simp [pi_pos.ne', hγ_pos.ne']); have h2_c : (2 : ℝ) ^ (-(r / 2 + 1)) / (r / 2 + 1) = (2
                                                : ℝ) ^ (-(r / 2)) / (r + 2) := (by
                                              rw [show -(r / 2 + 1) = -(r / 2) - 1 by ring,
                                                rpow_sub_one two_pos.ne']
                                              field_simp [(by positivity : (r / 2 + 1 : ℝ) ≠ 0),
                                                (by positivity : (r + 2 : ℝ) ≠ 0)])
    linear_combination (2 ^ (-(r / 2 + 1)) / (r / 2 + 1)) * h ^ (r + 2) * (b - a) ^ (r / 2 + 1) *
      tγ ^ (-r / 2) * momentAuxJ r tγ * hpi_c + h ^ (r + 2) * (b - a) ^ (r / 2 + 1) * tγ ^ (-r / 2)
      * momentAuxJ r tγ * h2_c); rw [hlhs_eq]; refine (mul_le_mul_of_nonneg_left hF0_le (mul_nonneg
    (div_nonneg (rpow_nonneg hh.le _) (by positivity)) (rpow_nonneg hba_pos.le _))).trans_eq ?_
  rw [hFψ₀, show (h ^ (r + 2) / (r + 2)) * (b - a) ^ (r / 2 + 1) * ((∫ s in a..b, g_int s) * (b -
    a) ^ (-(r / 2 + 1))) = (h ^ (r + 2) / (r + 2)) * (∫ s in a..b, g_int s) * ((b - a) ^ (r / 2 +
    1) * (b - a) ^ (-(r / 2 + 1))) by ring, ← rpow_add hba_pos, add_neg_cancel, rpow_zero, mul_one]

private lemma hull_map_vaddConst {n : ℕ} (poly : Polygon E2 n) (c : E2) : (poly.map
    (AffineEquiv.vaddConst ℝ c).toAffineMap).hull ℝ = (· + -c) ⁻¹' poly.hull ℝ := by
  rw [hull_map]; ext x; simp only [mem_image, AffineEquiv.coe_toAffineMap,
    AffineEquiv.vaddConst_apply, vadd_eq_add, mem_preimage]
  exact ⟨fun ⟨y, hy, hcy⟩ ↦ by convert hy using 1; rw [← hcy]; abel, fun hx ↦ ⟨x + -c, hx, by abel⟩⟩

private lemma isCompact_convexHull_triple (a b c : E2) : IsCompact (convexHull ℝ ({a, b, c} : Set
    E2)) := (by have hrng : range ![a, b, c] = ({a, b, c} : Set _) := (by
                  ext x; simp only [mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero,
                    Matrix.cons_val_zero, Matrix.cons_val_succ, mem_insert_iff, mem_singleton_iff,
                    or_false]; tauto); simpa [hull_def, vertexSet_def, hrng] using (Polygon.mk ![a,
                  b, c]).isCompact_hull)

private lemma origin_fan_decomp {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon E2 n}
    (h : poly.IsStrictlyPosConvex o₂)
    (h0 : (0 : E2) ∈ interior (poly.hull ℝ)) {r : ℝ} (hr : 0 < r) :
    let T : Fin n → Set E2 := fun i ↦ convexHull ℝ ({0, poly i, poly (finRotate n i)} : Set E2)
    (∀ i : Fin n, 0 < o₂.areaForm (poly i) (poly (finRotate n i))) ∧
      volume.real (poly.hull ℝ) = ∑ i : Fin n, volume.real (T i) ∧
      (∫ x in poly.hull ℝ, ‖x‖ ^ r) = ∑ i : Fin n, ∫ x in T i, ‖x‖ ^ r := by
  intro T; have hpos : ∀ i : Fin n, 0 < o₂.areaForm (poly i) (poly (finRotate n i)) := fun i ↦ (by
             have hi : (0 : E2) ∈ poly.openEdgeHalfPlane o₂ i := (by
               rw [h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at h0; exact h0 i)
             rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub,
               stdPlaneOrientation_areaForm_apply] at hi; simp only [PiLp.sub_apply,
               PiLp.zero_apply] at hi; rw [stdPlaneOrientation_areaForm_apply]; linarith)
  have hcomp : ∀ i : Fin n, IsCompact (T i) := fun i ↦ isCompact_convexHull_triple 0 _ _
  have hK_comp : IsCompact (poly.hull ℝ) := poly.isCompact_hull
  have hun : poly.hull ℝ = ⋃ i : Fin n, T i := by
    apply Subset.antisymm
    · intro x hx; by_cases hx0 : x = 0
      · refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
        rw [hx0]; exact subset_convexHull ℝ _ (mem_insert 0 _)
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK_comp.isBounded
        let A : Set ℝ := {t | 0 ≤ t ∧ t • x ∈ poly.hull ℝ}
        have h1A : (1 : ℝ) ∈ A := ⟨zero_le_one, by simpa using hx⟩
        have hA_bdd : BddAbove A := ⟨R / ‖x‖, fun t ht ↦ (le_div_iff₀ hx_pos).mpr (by
          have hb : ‖t • x‖ ≤ R := (by simpa using hR ht.2)
          rwa [norm_smul, norm_of_nonneg ht.1] at hb)⟩
        have hA_cl : IsClosed A := (isClosed_le continuous_const continuous_id).inter
          (hK_comp.isClosed.preimage (continuous_id.smul continuous_const))
        set tm := sSup A; have htm : tm ∈ A := hA_cl.csSup_mem ⟨1, h1A⟩ hA_bdd
        have h1_le : 1 ≤ tm := le_csSup hA_bdd h1A
        have htm_pos : 0 < tm := lt_of_lt_of_le zero_lt_one h1_le
        have hnot_int : tm • x ∉ interior (poly.hull ℝ) := fun hint ↦ (by
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
          let δ := ε / (2 * ‖x‖); have hδ : 0 < δ := div_pos hε (mul_pos two_pos hx_pos)
          have hmem_ball : (tm + δ) • x ∈ Metric.ball (tm • x) ε := (by
            rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, add_sub_cancel_left, norm_smul,
              norm_of_nonneg hδ.le]; dsimp [δ]; rw [div_mul_eq_div_div, div_mul_cancel₀ _
              hx_pos.ne']; linarith); linarith [le_csSup hA_bdd ⟨by linarith [htm.1],
            interior_subset (hball hmem_ball)⟩])
        have hfr : tm • x ∈ poly.boundary ℝ := h.frontier_hull_eq_boundary ▸ ⟨subset_closure htm.2,
          hnot_int⟩; obtain ⟨i, s, hs, hpath⟩ := (poly.mem_boundary_iff (R := ℝ)).mp hfr
        have hyT : tm • x ∈ T i := (by
          dsimp only [T]; rw [← hpath, edgePath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          convert (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert
            (poly i) _))) (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert_of_mem _
            (mem_singleton (poly (finRotate n i)))))) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1
            s) using 1; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]; ring); refine mem_iUnion.mpr ⟨i, ?_⟩; dsimp only [T]; convert
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_insert 0 _)) hyT (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ h1_le)) (inv_nonneg.mpr htm_pos.le) (sub_add_cancel 1 tm⁻¹) using
          1; rw [smul_zero, zero_add, inv_smul_smul₀ htm_pos.ne']
    · refine iUnion_subset fun i ↦ convexHull_min ?_ (poly.convex_hull ℝ)
      rintro _ (rfl | rfl | rfl)
      · exact interior_subset h0
      · exact poly.apply_mem_hull ℝ i
      · exact poly.apply_mem_hull ℝ _
  have hvol_i : ∀ i : Fin n, volume.real (T i) = (1 / 2) * o₂.areaForm (poly i) (poly (finRotate n
      i)) := fun i ↦ (by obtain ⟨_, _, _, _, _, hv, ha, _, _⟩ := sector_eval_of_areaForm_pos hr
                           (hpos i); exact hv.trans ha)
  have hvol_sum : volume.real (poly.hull ℝ) = ∑ i : Fin n, volume.real (T i) := (by
    rw [h.measureReal_hull_eq_signedArea, poly.signedArea_eq_shoelaceAt _ 0, shoelaceAt_def]
    simp_rw [hvol_i, ← Finset.mul_sum, vsub_eq_sub, sub_zero]; ring)
  have hmeas : ∀ i : Fin n, MeasurableSet (T i) := fun i ↦ (hcomp i).isClosed.measurableSet
  have hfin : ∀ i : Fin n, volume (T i) ≠ ⊤ := fun i ↦ (hcomp i).measure_lt_top.ne
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (fun i j ↦ AEDisjoint volume (T i) (T j)) := by
    intro i _ j _ hij; let R : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hcov : poly.hull ℝ = (T i ∪ T j) ∪ ⋃ k ∈ R, T k := by
      ext x; simp only [hun, mem_iUnion, mem_union, R, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
      · by_cases hki : k = i
        · exact Or.inl (Or.inl (hki ▸ hk))
        · by_cases hkj : k = j
          · exact Or.inl (Or.inr (hkj ▸ hk))
          · exact Or.inr ⟨k, ⟨hkj, hki⟩, hk⟩
      · rintro ((hk | hk) | ⟨k, _, hk⟩) <;> exact ⟨_, hk⟩
    have hle1 : volume.real (poly.hull ℝ) ≤ volume.real (T i ∪ T j) + ∑ k ∈ R, volume.real (T k) :=
      hcov ▸ (measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le R T)
      _); have h1 : volume.real (T i) = volume.real (T i \ T j) + volume.real (T i ∩ T j) := (by
            rw [← measureReal_union disjoint_sdiff_inter ((hmeas i).inter (hmeas j))
              (ne_top_of_le_ne_top (hfin i) (measure_mono sdiff_subset)) (ne_top_of_le_ne_top (hfin
              i) (measure_mono inter_subset_left)), sdiff_union_inter])
    have h2 : volume.real (T i ∪ T j) = volume.real (T i \ T j) + volume.real (T j) := (by
      rw [← sdiff_union_self, measureReal_union disjoint_sdiff_self_left (hmeas j)
        (ne_top_of_le_ne_top (hfin i) (measure_mono sdiff_subset)) (hfin j)])
    have hsum_R : ∑ k : Fin n, volume.real (T k) = volume.real (T i) + volume.real (T j) + ∑ k ∈ R,
        volume.real (T k) := (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ←
                                   Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,
                                   Finset.mem_univ j⟩), add_assoc])
    have hzero : volume.real (T i ∩ T j) = 0 := le_antisymm (by linarith) measureReal_nonneg; exact
      (measureReal_eq_zero_iff (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))).mp
      hzero
  have hf_cont : Continuous (fun x : E2 ↦ ‖x‖ ^ r) :=
    Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hr.le
  have hun_fin : (⋃ i ∈ (Finset.univ : Finset (Fin n)), T i) = poly.hull ℝ := (by simp [hun])
  have hint : (∫ x in poly.hull ℝ, ‖x‖ ^ r) = ∑ i : Fin n, ∫ x in T i, ‖x‖ ^ r := (by
    rw [← hun_fin]
    exact TauCeti.MeasureTheory.integral_biUnion_finset₀ Finset.univ hdisj
      (fun i _ ↦ (hmeas i).nullMeasurableSet)
      (hun_fin ▸ hf_cont.continuousOn.integrableOn_compact hK_comp))
  exact ⟨hpos, hvol_sum, hint⟩

/-- Exact geometric evaluation: the central `r`-th moment of the regular `n`-gon of area `a`
equals `Polygon.regularMoment r a n`. -/
theorem setIntegral_norm_rpow_hull_regularOfInradius {n : ℕ} (hn : 3 ≤ n) {r a : ℝ} (hr : 0 < r)
    (ha : 0 < a) (θ₀ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) : ∫ x in (regularOfInradius n c (Real.sqrt
    (a / regularShapeConst n)) θ₀).hull ℝ, ‖x - c‖ ^ r = regularMoment r a n := by
  have hsc_pos : 0 < regularShapeConst n := regularShapeConst_pos hn
  set ρ := sqrt (a / regularShapeConst n); have hρ : 0 < ρ := sqrt_pos.mpr (div_pos ha hsc_pos)
  let poly₀ := regularOfInradius n 0 ρ θ₀
  have hmap : regularOfInradius n c ρ θ₀ = poly₀.map (AffineEquiv.vaddConst ℝ c).toAffineMap :=
    congrArg Polygon.mk (funext fun k ↦ by ext i; simp [poly₀, Polygon.map_apply,
      regularOfInradius_apply, add_comm])
  have htr_c := (measurePreserving_add_right volume (-c)).setIntegral_preimage_emb
    (Homeomorph.addRight (-c)).measurableEmbedding (fun y : E2 ↦ ‖y‖ ^ r) (poly₀.hull ℝ)
  simp_rw [sub_eq_add_neg (b := c)]; rw [hmap, hull_map_vaddConst, htr_c]
  have hn_two : 2 < (n : ℝ) := (by exact_mod_cast (by omega : 2 < n))
  have hn_pos : 0 < (n : ℝ) := (by positivity); set γ := π / n; set t := tan γ
  have hγ : γ ∈ Ioo (0 : ℝ) (π / 2) := pi_div_mem_Ioo_of_two_lt hn_two
  have hcγ : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [hγ.1, pi_pos], hγ.2⟩
  have ht : 0 < t := tan_pi_div_pos_of_two_lt hn_two
  have hrot_pt : ∀ (ψ α s : ℝ), cos s = cos γ → cos α = cos (ψ + s) → sin α = sin (ψ + s) → !₂[ρ /
      cos γ * cos α, ρ / cos γ * sin α] = (rotE2 (cos ψ) (sin ψ) (Real.cos_sq_add_sin_sq ψ)).symm
      !₂[ρ, ρ * (sin s / cos γ)] := fun ψ α s hcs_γ hcos hsin ↦ by
    ext i; fin_cases i
    · change ρ / cos γ * cos α = cos ψ * ρ - sin ψ * (ρ * (sin s / cos γ)); rw [hcos, Real.cos_add,
        hcs_γ]; field_simp [hcγ.ne']
    · change ρ / cos γ * sin α = sin ψ * ρ + cos ψ * (ρ * (sin s / cos γ)); rw [hsin, Real.sin_add,
        hcs_γ]; field_simp [hcγ.ne']
  have hpoly₀_eq : ∀ m : Fin n, poly₀ m = !₂[ρ / cos γ * cos (θ₀ + 2 * π * (m : ℕ) / n), ρ / cos γ
      * sin (θ₀ + 2 * π * (m : ℕ) / n)] := fun m ↦ (by
    ext i; fin_cases i <;> simp [poly₀, regularOfInradius_apply, γ])
  let ψ_ang : Fin n → ℝ := fun k ↦ θ₀ + 2 * π * (k : ℕ) / n + γ
  let V : Fin n → E2 ≃ₗᵢ[ℝ] E2 := fun k ↦
    (rotE2 (cos (ψ_ang k)) (sin (ψ_ang k)) (Real.cos_sq_add_sin_sq (ψ_ang k))).symm
  have hsec : ∀ k : Fin n, poly₀ k = V k !₂[ρ, ρ * (-t)] ∧
      poly₀ (finRotate n k) = V k !₂[ρ, ρ * t] := fun k ↦ by
    let φ := θ₀ + 2 * π * (k : ℕ) / n; refine ⟨?_, ?_⟩
    · rw [hpoly₀_eq k, show -t = sin (-γ) / cos γ by
        dsimp [t]; rw [Real.sin_neg, tan_eq_sin_div_cos, neg_div]]
      exact hrot_pt (ψ_ang k) φ (-γ) (Real.cos_neg γ)
        (by congr 1; dsimp [ψ_ang, φ]; ring) (by congr 1; dsimp [ψ_ang, φ]; ring)
    · have htrig : cos (θ₀ + 2 * π * (finRotate n k : ℕ) / n) = cos (ψ_ang k + γ) ∧
          sin (θ₀ + 2 * π * (finRotate n k : ℕ) / n) = sin (ψ_ang k + γ) := by
        rw [Fin.coe_finRotate_eq_ite k]; split_ifs with hk_last
        · have hkn : ((k : ℕ) : ℝ) + 1 = n := by exact_mod_cast hk_last
          have h2pi : ψ_ang k + γ = θ₀ + 2 * π := (by
            dsimp [ψ_ang, γ]; field_simp [hn_pos.ne']; linear_combination 2 * π * hkn)
          simp [h2pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
        · have heq_ang : θ₀ + 2 * π * ↑((k : ℕ) + 1) / n = ψ_ang k + γ := by
            dsimp [ψ_ang, γ]; push_cast; ring
          rw [heq_ang]; exact ⟨rfl, rfl⟩
      rw [hpoly₀_eq (finRotate n k), show t = sin γ / cos γ from tan_eq_sin_div_cos γ]
      exact hrot_pt (ψ_ang k) _ γ rfl htrig.1 htrig.2
  have hconv₀ := isStrictlyPosConvex_regularOfInradius hn 0 hρ θ₀
  have h0_int : (0 : E2) ∈ interior (poly₀.hull ℝ) := by
    rw [hconv₀.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]; intro k
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub, (hsec k).1, (hsec k).2,
      stdPlaneOrientation_areaForm_apply]
    have hval : (V k !₂[ρ, ρ * t] - V k !₂[ρ, ρ * -t]) 0 * (0 - V k !₂[ρ, ρ * -t]) 1 - (V k !₂[ρ, ρ
        * t] - V k !₂[ρ, ρ * -t]) 1 * (0 - V k !₂[ρ, ρ * -t]) 0 = 2 * ρ ^ 2 * t := (by
      simp only [PiLp.sub_apply, PiLp.zero_apply]; change (cos (ψ_ang k) * ρ - sin (ψ_ang k) * (ρ *
        t) - (cos (ψ_ang k) * ρ - sin (ψ_ang k) * (ρ * -t))) * (0 - (sin (ψ_ang k) * ρ + cos (ψ_ang
        k) * (ρ * -t))) - (sin (ψ_ang k) * ρ + cos (ψ_ang k) * (ρ * t) - (sin (ψ_ang k) * ρ + cos
        (ψ_ang k) * (ρ * -t))) * (0 - (cos (ψ_ang k) * ρ - sin (ψ_ang k) * (ρ * -t))) = 2 * ρ ^ 2 *
        t; linear_combination 2 * ρ ^ 2 * t * Real.cos_sq_add_sin_sq (ψ_ang k))
    rw [hval]; exact mul_pos (mul_pos two_pos (sq_pos_of_pos hρ)) ht
  obtain ⟨_, _, hint⟩ := origin_fan_decomp hn hconv₀ h0_int hr; rw [hint]
  have hsec_int : ∀ k : Fin n, (∫ x in convexHull ℝ ({0, poly₀ k, poly₀ (finRotate n k)} : Set _),
      ‖x‖ ^ r) = (ρ ^ (r + 2) / (r + 2)) * (2 * t * momentAuxJ r t) := fun k ↦ (by
    have hpre : convexHull ℝ ({0, poly₀ k, poly₀ (finRotate n k)} : Set _) = (V k).symm ⁻¹'
        convexHull ℝ ({0, !₂[ρ, ρ * (-t)], !₂[ρ, ρ * t]} : Set _) := (by
      have himg := (V k).toLinearEquiv.toLinearMap.image_convexHull ({0, !₂[ρ, ρ * (-t)], !₂[ρ, ρ *
        t]} : Set E2); rw [image_insert_eq, image_insert_eq, image_singleton, map_zero] at himg
      change V k '' _ = convexHull ℝ {0, V k !₂[ρ, ρ * (-t)], V k !₂[ρ, ρ * t]} at himg; rw [←
        (hsec k).1, ← (hsec k).2] at himg; rw [← himg]; ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦
        (by rwa [mem_preimage, ← hxy, (V k).symm_apply_apply]), fun hx ↦ ⟨(V k).symm x, hx, (V
        k).apply_symm_apply x⟩⟩)
    have htr := (V k).symm.measurePreserving.setIntegral_preimage_emb (V
      k).symm.toHomeomorph.measurableEmbedding (fun y : E2 ↦ ‖y‖ ^ r) (convexHull ℝ ({0, !₂[ρ, ρ *
      (-t)], !₂[ρ, ρ * t]} : Set _)); simp_rw [(V k).symm.norm_map] at htr; rw [hpre, htr,
      setIntegral_norm_rpow_rightTri hr.le hρ (by linarith), integral_symm_rpow_eq_momentAuxJ])
  rw [Finset.sum_congr rfl fun k _ ↦ hsec_int k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, regularMoment_of_pos hr ha hn_two]; change ↑n * ((ρ ^ (r + 2) /
    (r + 2)) * (2 * t * momentAuxJ r t)) = (a ^ (r / 2 + 1) / (r / 2 + 1)) * (↑n * t) ^ (-r / 2) *
    momentAuxJ r t; have hsc_eq : regularShapeConst n = (n : ℝ) * t := regularShapeConst_def n
  have hρ_pow : ρ ^ (r + 2) = a ^ (r / 2 + 1) * ((n : ℝ) * t) ^ (-(r / 2 + 1)) := (by
    dsimp [ρ]; rw [sqrt_eq_rpow, ← rpow_mul (div_nonneg ha.le hsc_pos.le), show (1 / 2 : ℝ) * (r +
      2) = r / 2 + 1 by ring, hsc_eq, div_rpow ha.le (mul_pos hn_pos ht).le, rpow_neg (mul_pos
      hn_pos ht).le, div_eq_mul_inv]); have hnt_pow : ((n : ℝ) * t) * ((n : ℝ) * t) ^ (-(r / 2 +
                                           1)) = ((n : ℝ) * t) ^ (-r / 2) := (by
                                         rw [← rpow_one_add' (mul_pos hn_pos ht).le (by linarith)];
                                           congr 1; ring); rw [hρ_pow, show (n : ℝ) * ((a ^ (r / 2
    + 1) * ((n : ℝ) * t) ^ (-(r / 2 + 1)) / (r + 2)) * (2 * t * momentAuxJ r t)) = (2 / (r + 2)) *
    a ^ (r / 2 + 1) * (((n : ℝ) * t) * ((n : ℝ) * t) ^ (-(r / 2 + 1))) * momentAuxJ r t by ring,
    hnt_pow]; field_simp [(by positivity : (r + 2 : ℝ) ≠ 0), (by positivity : (r / 2 + 1 : ℝ) ≠ 0)]

private lemma sum_arg_origin_fan_eq_two_pi {n : ℕ} (hn : 3 ≤ n) {poly : Polygon E2 n} (h :
    poly.IsStrictlyPosConvex o₂) (h0 : (0 : E2) ∈ interior (poly.hull ℝ)) (hpos : ∀ i : Fin n, 0 <
    o₂.areaForm (poly i) (poly (finRotate n i))) : ∑ i : Fin n, Complex.arg (toComplexE2 (poly
    (finRotate n i)) / toComplexE2 (poly i)) = 2 * π := by
  let i₀ : Fin n := ⟨0, by omega⟩; let e₀ : E2 := !₂[1, 0]
  let z : Fin n → ℂ := fun i ↦ toComplexE2 (poly i)
  have hz : ∀ i : Fin n, z i ≠ 0 := fun i hzi ↦ (by
    have hp0 : poly i 0 = 0 := (by simpa [z, toComplexE2] using congr_arg Complex.re hzi)
    have hp1 : poly i 1 = 0 := (by simpa [z, toComplexE2] using congr_arg Complex.im hzi)
    have hpq := hpos i; rw [stdPlaneOrientation_areaForm_apply, hp0, hp1] at hpq; linarith)
  let θ : Fin n → ℝ := fun i ↦ Complex.arg (z (finRotate n i) / z i)
  let Δ : Fin n → ℝ := fun i ↦ θ i - ((z (finRotate n i)).arg - (z i).arg)
  have hθ_mem : ∀ i : Fin n, 0 < θ i ∧ θ i < π := fun i ↦ (by
    have him_eq : (z (finRotate n i) / z i).im = o₂.areaForm (poly i) (poly (finRotate n i)) /
        Complex.normSq (z i) := (by rw [Complex.div_im, stdPlaneOrientation_areaForm_apply, ←
                                      sub_div]; simp only [z, toComplexE2]; ring)
    have him : 0 < (z (finRotate n i) / z i).im := him_eq ▸ div_pos (hpos i)
      (Complex.normSq_pos.mpr (hz i))
    have habs := abs_lt.mp (Complex.abs_arg_sub_pi_div_two_lt_of_im_pos him); exact
      ⟨by linarith [habs.1], by linarith [habs.2]⟩)
  have hsum_eq : ∑ i : Fin n, θ i = ∑ i : Fin n, Δ i := (by
    simp only [Δ, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate n) (fun k ↦ (z k).arg),
      sub_self, sub_zero])
  have hΔ_dichot : ∀ i : Fin n, Δ i = 0 ∨ Δ i = 2 * π := fun i ↦ (by
    have hzd : z (finRotate n i) / z i ≠ 0 := div_ne_zero (hz (finRotate n i)) (hz i)
    have hexp2 : Complex.exp ((((z (finRotate n i)).arg - (z i).arg : ℝ) : ℂ) * Complex.I) = (z
        (finRotate n i) / z i) / (‖z (finRotate n i) / z i‖ : ℂ) := (by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_arg_mul_I (hz (finRotate n i)),
        Complex.exp_arg_mul_I (hz i), div_div_div_comm, ← Complex.ofReal_div, ← norm_div])
    have hexp_Δ : Complex.exp ((Δ i : ℂ) * Complex.I) = 1 := (by
      dsimp [Δ, θ]; rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_arg_mul_I hzd,
        hexp2, div_self (div_ne_zero hzd (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzd)))])
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_Δ; have hm_re : Δ i = (m : ℝ) * (2 * π) := (by
                                                          simpa using congr_arg Complex.im hm)
    have hΔ_lb : -2 * π < Δ i := (by dsimp [Δ]; linarith [(hθ_mem i).1, Complex.arg_le_pi (z
                                       (finRotate n i)), Complex.neg_pi_lt_arg (z i)])
    have hΔ_ub : Δ i < 3 * π := (by dsimp [Δ]; linarith [(hθ_mem i).2, Complex.neg_pi_lt_arg (z
                                      (finRotate n i)), Complex.arg_le_pi (z i)])
    have hm_gt : (-1 : ℤ) < m := (by by_contra hle; push Not at hle; nlinarith [pi_pos, hm_re,
                                       (by exact_mod_cast hle : (m : ℝ) ≤ -1)])
    have hm_lt : m < (2 : ℤ) := (by by_contra hge; push Not at hge; nlinarith [pi_pos, hm_re,
                                      (by exact_mod_cast hge : (2 : ℝ) ≤ m)])
    have hm01 : m = 0 ∨ m = 1 := (by omega); rcases hm01 with rfl | rfl <;> simp [hm_re])
  have hcross : ∀ i : Fin n, Δ i = 2 * π → 0 ≤ poly i 1 ∧ poly (finRotate n i) 1 < 0 ∧ ∃ c < (0 :
      ℝ), c • e₀ ∈ poly.hull ℝ ∧ c • e₀ ∉ poly.openEdgeHalfPlane o₂ i ∧ ∀ k : Fin n, i ≠ k → i ≠
      finRotate n k → c • e₀ ∈ poly.openEdgeHalfPlane o₂ k := fun i hΔi ↦ (by
    have hdiff_lt : (z (finRotate n i)).arg - (z i).arg < -π := (by
      have := (hθ_mem i).2; dsimp [Δ] at hΔi; linarith)
    have hy₁_nn : 0 ≤ poly i 1 := Complex.arg_nonneg_iff.mp
      (by linarith [Complex.neg_pi_lt_arg (z (finRotate n i))] : 0 ≤ (z i).arg)
    have hy₂_neg : poly (finRotate n i) 1 < 0 := Complex.arg_neg_iff.mp
      (by linarith [Complex.arg_le_pi (z i)] : (z (finRotate n i)).arg < 0)
    set y₁ := poly i 1; set y₂ := poly (finRotate n i) 1; have hden : 0 < y₁ - y₂ := (by linarith)
    set w₁ := -y₂ / (y₁ - y₂); set w₂ := y₁ / (y₁ - y₂)
    have hw₁ : 0 < w₁ := div_pos (neg_pos.mpr hy₂_neg) hden
    have hw₂ : 0 ≤ w₂ := div_nonneg hy₁_nn hden.le; have hw_sum : w₁ + w₂ = 1 := (by
                                                      dsimp [w₁, w₂]; field_simp [hden.ne']; ring)
    let x := w₁ • poly i + w₂ • poly (finRotate n i)
    have hx_hull : x ∈ poly.hull ℝ := (poly.convex_hull ℝ) (poly.apply_mem_hull ℝ i)
      (poly.apply_mem_hull ℝ _) hw₁.le hw₂ hw_sum; have hx1 : x 1 = 0 := (by
                                                     simp only [x, PiLp.add_apply, PiLp.smul_apply,
                                                       smul_eq_mul]; dsimp [w₁, w₂]
                                                     field_simp [hden.ne']; ring); let c := x 0
    have hce₀ : c • e₀ = x := (by ext m; fin_cases m <;> simp [c, e₀, hx1])
    have hc_neg : c < 0 := (by
      have hmul : (y₁ - y₂) * c = -o₂.areaForm (poly i) (poly (finRotate n i)) := (by
        rw [stdPlaneOrientation_areaForm_apply]; simp only [c, x, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; dsimp [w₁, w₂]; change (y₁ - y₂) * (-y₂ / (y₁ - y₂) * poly i 0 + y₁ / (y₁ -
          y₂) * poly (finRotate n i) 0) = -(poly i 0 * y₂ - y₁ * poly (finRotate n i) 0)
        field_simp [hden.ne']; ring); nlinarith [hpos i, hmul])
    have hx_not_i : x ∉ poly.openEdgeHalfPlane o₂ i := (by
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      have hx_sub : x - poly i = w₂ • (poly (finRotate n i) - poly i) := (by
        dsimp only [x]; nth_rw 2 [← one_smul ℝ (poly i)]; rw [← hw_sum, add_smul, smul_sub]; abel)
      rw [hx_sub, map_smul, o₂.areaForm_apply_self, smul_zero]; exact lt_irrefl 0)
    have hx_other : ∀ k : Fin n, i ≠ k → i ≠ finRotate n k → x ∈ poly.openEdgeHalfPlane o₂ k := fun
        k hik hirot ↦ (by
      rw [mem_openEdgeHalfPlane_iff]; have hsub : x -ᵥ poly k = w₁ • (poly i -ᵥ poly k) + w₂ •
                                          (poly (finRotate n i) -ᵥ poly k) := (by
                                        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]; dsimp only [x]
                                        nth_rw 1 [← one_smul ℝ (poly k)]; rw [← hw_sum, add_smul,
                                          smul_sub, smul_sub]; abel); rw [hsub, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : 0 < o₂.areaForm (poly.edgeVec k) (poly i -ᵥ poly k) := mem_openEdgeHalfPlane_iff.mp
        ((isStrictlyPosConvex_iff.mp h).2 k i hik hirot)
      have h2 : 0 ≤ o₂.areaForm (poly.edgeVec k) (poly (finRotate n i) -ᵥ poly k) :=
        mem_closedEdgeHalfPlane_iff.mp (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane k _)
      nlinarith); exact ⟨hy₁_nn, hy₂_neg, c, hc_neg, hce₀.symm ▸ hx_hull, hce₀.symm ▸ hx_not_i, fun
      k hik hirot ↦ hce₀.symm ▸ hx_other k hik hirot⟩)
  have hseg_absurd : ∀ (a : Fin n) (ca cb : ℝ), cb < ca → ca < 0 → cb • e₀ ∈ poly.hull ℝ → ca • e₀
      ∉ poly.openEdgeHalfPlane o₂ a → False := fun a ca cb hlt hca_neg hcb_hull hca_not ↦ (by
    have hcb_neg : cb < 0 := lt_trans hlt hca_neg
    have ht_pos : 0 < ca / cb := div_pos_of_neg_of_neg hca_neg hcb_neg
    have ht_lt : ca / cb < 1 := (by rw [show ca / cb = (-ca) / (-cb) by ring]; exact (div_lt_one
                                      (neg_pos.mpr hcb_neg)).mpr (by linarith))
    have hint := (poly.convex_hull ℝ).combo_self_interior_mem_interior hcb_hull h0 ht_pos.le
      (sub_pos.mpr ht_lt) (add_sub_cancel (ca / cb) 1)
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hcb_neg.ne,
      h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hint
    exact hca_not (hint a))
  have huniq : ∀ i j : Fin n, Δ i = 2 * π → Δ j = 2 * π → i = j := fun i j hΔi hΔj ↦ (by
    by_contra hij; obtain ⟨hyi, _, ci, hci_neg, hci_hull, hci_not_i, hci_other⟩ := hcross i hΔi
    obtain ⟨_, hyj_rot, cj, hcj_neg, hcj_hull, hcj_not_j, _⟩ := hcross j hΔj
    have h_irotj : i ≠ finRotate n j := fun heq ↦ (by rw [← heq] at hyj_rot; linarith)
    have hci_ne_cj : ci ≠ cj := fun heq ↦ hcj_not_j (heq ▸ hci_other j hij h_irotj); exact
      (lt_or_gt_of_ne hci_ne_cj).elim (fun hlt ↦ hseg_absurd j cj ci hlt hcj_neg hci_hull
      hcj_not_j) (fun hgt ↦ hseg_absurd i ci cj hgt hci_neg hcj_hull hci_not_i))
  have hsum_pos : 0 < ∑ i : Fin n, Δ i := hsum_eq ▸ Finset.sum_pos (fun i _ ↦ (hθ_mem i).1) ⟨i₀,
    Finset.mem_univ i₀⟩; obtain ⟨i_star, _, hi_star⟩ : ∃ i ∈ Finset.univ, Δ i ≠ 0 := (by
                           by_contra hall; push Not at hall; simp [hall] at hsum_pos)
  have hΔ_star : Δ i_star = 2 * π := (hΔ_dichot i_star).resolve_left hi_star; rw [hsum_eq,
    Finset.sum_eq_single i_star (fun j _ hj ↦ (hΔ_dichot j).resolve_right fun h2 ↦ hj (huniq j
    i_star h2 hΔ_star)) (fun h ↦ absurd (Finset.mem_univ _) h), hΔ_star]

/-- **Fejes Tóth's moment inequality**: for any strictly positively convex planar `n`-gon (`n ≥ 3`),
exponent `r > 0`, and point `c ∈ ℝ²`, the `r`-th power moment of `poly.hull ℝ` about `c` is at
least `Polygon.regularMoment r (volume.real (poly.hull ℝ)) n`. -/
theorem regularMoment_le_setIntegral_norm_sub_rpow {n : ℕ} (hn : 3 ≤ n) {poly : Polygon
    (EuclideanSpace ℝ (Fin 2)) n} (h : poly.IsStrictlyPosConvex
    EuclideanGeometry.stdPlaneOrientation) {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin 2)) :
    regularMoment r (MeasureTheory.volume.real (poly.hull ℝ)) n ≤ ∫ x in poly.hull ℝ, ‖x - c‖ ^ r
    := by
  have hn_pos : 0 < (n : ℝ) := (by positivity)
  have h_int : ∀ y ∈ interior (poly.hull ℝ), regularMoment r (volume.real (poly.hull ℝ)) n ≤ ∫ x in
      poly.hull ℝ, ‖x - y‖ ^ r := fun y hy ↦ by
      let poly₀ : Polygon E2 n := poly.map (AffineEquiv.vaddConst ℝ (-y)).toAffineMap
      have hpre : poly₀.hull ℝ = (· + y) ⁻¹' poly.hull ℝ := (by
        dsimp only [poly₀]; rw [hull_map_vaddConst, neg_neg])
      have hvol_eq : volume.real (poly₀.hull ℝ) = volume.real (poly.hull ℝ) := (by
        rw [Measure.real_def, Measure.real_def, hpre]; exact congrArg ENNReal.toReal
          ((measurePreserving_add_right volume y).measure_preimage_emb (Homeomorph.addRight
          y).measurableEmbedding (poly.hull ℝ)))
      have hint_eq : (∫ z in poly₀.hull ℝ, ‖z‖ ^ r) = ∫ x in poly.hull ℝ, ‖x - y‖ ^ r := by
        have htr := (measurePreserving_add_right volume y).setIntegral_preimage_emb
          (Homeomorph.addRight y).measurableEmbedding (fun x : E2 ↦ ‖x - y‖ ^ r) (poly.hull ℝ)
        rw [hpre, ← htr]; exact setIntegral_congr_fun
          (poly.isCompact_hull.isClosed.measurableSet.preimage
            (continuous_id.add continuous_const).measurable) fun z _ ↦ by simp
      have hconv₀ : poly₀.IsStrictlyPosConvex o₂ :=
        isStrictlyPosConvex_iff.mpr ⟨hn, fun i k hki hkrot ↦ (by
          rw [mem_openEdgeHalfPlane_iff]; convert mem_openEdgeHalfPlane_iff.mp
            ((isStrictlyPosConvex_iff.mp h).2 i k hki hkrot) using 2 <;>
            ext m <;> simp [poly₀, edgeVec_def, Polygon.map_apply])⟩
      have h0_int : (0 : E2) ∈ interior (poly₀.hull ℝ) := (by
        rw [hconv₀.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]; intro i
        rw [h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hy
        rw [mem_openEdgeHalfPlane_iff]; convert mem_openEdgeHalfPlane_iff.mp (hy i) using 2 <;> ext
          m <;> simp [poly₀, edgeVec_def, Polygon.map_apply, sub_eq_add_neg, add_comm]); rw [←
        hvol_eq, ← hint_eq]; set A := volume.real (poly₀.hull ℝ)
      obtain ⟨hpos, hvol_sum, hint_sum⟩ := origin_fan_decomp hn hconv₀ h0_int hr
      let T : Fin n → Set E2 := fun i ↦ convexHull ℝ ({0, poly₀ i, poly₀ (finRotate n i)} : Set _)
      let u : Fin n → ℝ := fun i ↦ volume.real (T i)
      let θ : Fin n → ℝ := fun i ↦ Complex.arg (toComplexE2 (poly₀ (finRotate n i)) / toComplexE2
        (poly₀ i)); let t : Fin n → ℝ := fun i ↦ θ i / (2 * π)
      have hsec : ∀ i : Fin n, 0 < u i ∧ 0 < t i ∧ t i < 1 / 2 ∧ t i * regularMoment r (u i / t i)
          (1 / t i) ≤ ∫ z in T i, ‖z‖ ^ r := fun i ↦ (by
        obtain ⟨hi, hhi, ai, bi, habi, hvi, hai, hargi, hinti⟩ := sector_eval_of_areaForm_pos hr
          (hpos i); have hui : 0 < u i := (by dsimp [u, T]; rw [hvi, hai]; linarith [hpos i])
        have hθ_pos : 0 < θ i := (by dsimp [θ]; rw [← hargi]; linarith [arctan_strictMono habi])
        have hθ_lt : θ i < π := (by dsimp [θ]; rw [← hargi]; linarith [neg_pi_div_two_lt_arctan ai,
                                      arctan_lt_pi_div_two bi])
        have hti_pos : 0 < t i := div_pos hθ_pos (mul_pos two_pos pi_pos)
        have hti_lt : t i < 1 / 2 :=
          (by dsimp [t]; rw [div_lt_div_iff₀ (mul_pos two_pos pi_pos) two_pos]; linarith)
        have hiso := sector_moment_ge_isosceles hr hhi habi; dsimp only at hiso; rw [← hvi, ←
          hinti, hargi, show θ i / 2 / π = t i by dsimp [t]; ring, show π * u i / (θ i / 2) = u i /
          t i by dsimp [t]; field_simp [pi_pos.ne', hθ_pos.ne'], show π / (θ i / 2) = 1 / t i
          by dsimp [t]; field_simp [pi_pos.ne', hθ_pos.ne']] at hiso; exact ⟨hui, hti_pos, hti_lt,
          hiso⟩); have ht_sum : ∑ i : Fin n, t i = 1 := (by
                    dsimp [t]; rw [← Finset.sum_div, sum_arg_origin_fan_eq_two_pi hn hconv₀ h0_int
                      hpos, div_self (mul_pos two_pos pi_pos).ne'])
      have hu_sum : ∑ i : Fin n, u i = A := hvol_sum.symm
      have hj := (convexOn_perspective_regularMoment hr).map_sum_le (t := Finset.univ) (w := fun _
        : Fin n ↦ (n : ℝ)⁻¹) (p := fun i ↦ (u i, t i)) (fun _ _ ↦ (by positivity))
        (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']) (fun i _ ↦ ⟨(hsec i).1, (hsec
        i).2.1, (hsec i).2.2.1⟩)
      have hcm : (∑ i : Fin n, (n : ℝ)⁻¹ • (u i, t i)) = (A / n, 1 / (n : ℝ)) := Prod.ext
        (by rw [Prod.fst_sum]; simp [← Finset.mul_sum, hu_sum, div_eq_inv_mul])
        (by rw [Prod.snd_sum]; simp [← Finset.mul_sum, ht_sum]); rw [hcm] at hj; dsimp only at hj
      rw [show A / (n : ℝ) / (1 / (n : ℝ)) = A by field_simp [hn_pos.ne'], show 1 / (1 / (n : ℝ)) =
        (n : ℝ) by field_simp [hn_pos.ne'], one_div] at hj; simp_rw [smul_eq_mul, ← Finset.mul_sum]
        at hj; exact ((mul_le_mul_iff_of_pos_left (inv_pos.mpr hn_pos)).mp hj).trans
        ((Finset.sum_le_sum fun i _ ↦ (hsec i).2.2.2).trans_eq hint_sum.symm)
  have hK_comp : IsCompact (poly.hull ℝ) := poly.isCompact_hull
  have h_hull : ∀ y ∈ poly.hull ℝ, regularMoment r (volume.real (poly.hull ℝ)) n ≤ ∫ x in poly.hull
      ℝ, ‖x - y‖ ^ r := fun y hy ↦ by
      let K := poly.hull ℝ
      obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK_comp.isBounded
      let R := max R₀ 0
      have hR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
        (by simpa using hR₀ hz : ‖z‖ ≤ R₀).trans (le_max_left R₀ 0)
      let μ := volume.restrict K
      have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK_comp.measure_lt_top.ne
      let g : K → ℝ := fun w ↦ ∫ x in K, ‖x - w.1‖ ^ r
      have hg_cont : Continuous g := (by
        refine continuous_of_dominated (bound := fun _ ↦ (2 * R) ^ r) (fun w ↦
          (Continuous.rpow_const (continuous_norm.comp (continuous_id.sub continuous_const)) fun _
          ↦ Or.inr hr.le).aestronglyMeasurable) (fun w ↦ ?_) (integrable_const _)
          (Eventually.of_forall fun x ↦ Continuous.rpow_const (continuous_norm.comp
          (continuous_const.sub continuous_subtype_val)) fun _ ↦ Or.inr hr.le)
        filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
        rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]; exact rpow_le_rpow (norm_nonneg _)
          ((norm_sub_le x w.1).trans (by linarith [hR x hx, hR w.1 w.2])) hr.le)
      have hy_cl : y ∈ closure (interior K) := (by
        rw [Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) (poly.convex_hull ℝ)
          ⟨_, h.centroid_mem_interior_hull⟩, hK_comp.isClosed.closure_eq]; exact hy)
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy_cl
      let u' : ℕ → K := fun m ↦ ⟨u m, interior_subset (hu_mem m)⟩
      have hlim : Tendsto (g ∘ u') atTop (𝓝 (g ⟨y, hy⟩)) := (hg_cont.tendsto ⟨y, hy⟩).comp
        (tendsto_subtype_rng.mpr hu_lim); exact (isClosed_Ici (a := regularMoment r (volume.real K)
        n)).mem_of_tendsto hlim (Eventually.of_forall fun m ↦ h_int (u m) (hu_mem m))
  obtain ⟨p, hpK, hp_min⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨poly ⟨0, by omega⟩, poly.apply_mem_hull ℝ _⟩ hK_comp.isComplete (poly.convex_hull ℝ) c
  have hp_inner : ∀ x ∈ poly.hull ℝ, ⟪c - p, x - p⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (poly.convex_hull ℝ) hpK).mp hp_min
  have hcont_sub : ∀ w : E2, Continuous (fun x : E2 ↦ ‖x - w‖ ^ r) := fun w ↦ Continuous.rpow_const
    (continuous_norm.comp (continuous_id.sub continuous_const)) fun _ ↦ Or.inr hr.le
  refine (h_hull p hpK).trans (setIntegral_mono_on ((hcont_sub p).continuousOn.integrableOn_compact
    hK_comp) ((hcont_sub c).continuousOn.integrableOn_compact hK_comp)
    hK_comp.isClosed.measurableSet fun x hx ↦ ?_)
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - c‖ ^ 2 := (by
    have hid := norm_sub_sq_real (x - p) (c - p)
    rw [sub_sub_sub_cancel_right, real_inner_comm] at hid
    linarith [hp_inner x hx, sq_nonneg ‖c - p‖])
  exact rpow_le_rpow (norm_nonneg _) ((abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2) hr.le

end Polygon
