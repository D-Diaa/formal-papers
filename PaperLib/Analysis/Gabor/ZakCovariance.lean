module

public import PaperLib.Analysis.Gabor.ZakTransform
public import PaperLib.Analysis.Fourier.GelfandShilov.WeylShift

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Gabor Analysis: Quadratic Chirp Covariance and Real Zak Covariance

Time-frequency shift covariance of the quadratic Gabor chirp operator `PaperLib.Gabor.chirpLp`
(imported from `PaperLib.Analysis.Fourier.GelfandShilov.WeylShift`), quasiperiodic extensions of
`L²([0, 1) × [0, 1))` functions to `ℝ × ℝ`, canonical `L²` Zak representatives, and the full real
time-frequency shift covariance law for the Zak transform.

## Main declarations

- Quadratic Gabor chirp covariance (`Gabor`): `chirpLp_timeFreqShiftLp`.
- Quasiperiodic extension and `L²` Zak representatives (`Gabor`): `zakQuasiExtend`,
  `zakQuasiExtend_def`, `zakQuasiExtend_apply`, `zakQuasiExtend_eq_of_mem_unitSquare`,
  `zakQuasiExtend_add_int_left`, `zakQuasiExtend_add_int_right`,
  `zakQuasiExtend_congr_ae_unitSquare`, `zakQuasiExtend_congr_ae_unitSquare_restrict`,
  `zakQuasiPeriodicRep`, `zakQuasiPeriodicRep_def`, `zakQuasiPeriodicRep_apply`,
  `zakQuasiPeriodicRep_add_int_left`, `zakQuasiPeriodicRep_add_int_right`,
  `coeFn_zakQuasiPeriodicRep_unitSquare`,
  `zakQuasiPeriodicRep_eq_zakTransform_of_memWienerShiftSpace`, `zakQuasiPeriodicRep_plancherel`,
  `zakQuasiPeriodicRep_ae_eq_zero_iff`, `zakQuasiPeriodicRep_smul`, `zakQuasiPeriodicRep_add`,
  `zakQuasiPeriodicRep_linear_comb`, `aestronglyMeasurable_zakQuasiPeriodicRep`,
  `zakQuasiPeriodicRep_integrable_sq_fibre`.
- Real Zak covariance & witnesses (`Gabor`): `zakTransform_timeFreqShiftFun`,
  `zakQuasiPeriodicRep_timeFreqShiftLp_unitSquare`, `zakQuasiPeriodicRep_timeFreqShiftLp`,
  `zakQuasiPeriodicRep_timeFreqShiftLp_int`, `zakQuasiPeriodicRep_indicator_Ico`,
  `chirpLp_timeFreqShiftLp_witness`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open PaperLib.Gabor (chirpLp coeFn_chirpLp chirpFun_apply)
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Gabor

/-! ### Private helpers for unimodular exponentials, tiles, and Schwartz bounds -/

private lemma norm_exp_two_pi_I_mul_real (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_int_mul_one (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma isFiniteMeasure_Ico : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma unitSquareMeasure_eq_restrict :
    unitSquareMeasure =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  rw [unitSquareMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma unitSquareMeasure_le_volume :
    unitSquareMeasure ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [unitSquareMeasure_eq_restrict]
  exact Measure.restrict_le_self

private lemma isFiniteMeasure_unitSquare : IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_eq_restrict]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num

private lemma ae_mem_unitSquare :
    ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 := by
  rw [unitSquareMeasure_eq_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

private lemma ae_volume_of_ae_unitSquare {P : ℝ × ℝ → Prop}
    (hshift : ∀ (k m : ℤ) (p : ℝ × ℝ), P p → P (p.1 + (k : ℝ), p.2 + (m : ℝ)))
    (h0 : ∀ᵐ p ∂unitSquareMeasure, P p) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), P p := by
  rw [ae_iff] at h0 ⊢
  let tile : ℤ × ℤ → Set (ℝ × ℝ) := fun km ↦
    Set.Ico (km.1 : ℝ) ((km.1 : ℝ) + 1) ×ˢ Set.Ico (km.2 : ℝ) ((km.2 : ℝ) + 1)
  have hcover : (⋃ km : ℤ × ℤ, tile km) = Set.univ := by
    ext ⟨x, s⟩
    simp only [mem_iUnion, mem_prod, mem_Ico, mem_univ, iff_true, tile]
    exact ⟨(⌊x⌋, ⌊s⌋), ⟨Int.floor_le x, Int.lt_floor_add_one x⟩,
      ⟨Int.floor_le s, Int.lt_floor_add_one s⟩⟩
  have hsub : {p : ℝ × ℝ | ¬ P p} = ⋃ km : ℤ × ℤ, tile km ∩ {p : ℝ × ℝ | ¬ P p} := by
    rw [← Set.iUnion_inter, hcover, Set.univ_inter]
  rw [hsub, measure_iUnion_null_iff]
  intro ⟨k, m⟩
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.addRight (k : ℝ)).prodCongr (MeasurableEquiv.addRight (m : ℝ))
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume (k : ℝ)).prod
      (measurePreserving_add_right volume (m : ℝ))
  have hpre : e ⁻¹' (tile (k, m) ∩ {p : ℝ × ℝ | ¬ P p}) ⊆
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ∩ {p : ℝ × ℝ | ¬ P p} := by
    rintro ⟨x, s⟩ ⟨⟨hx, hs⟩, hp⟩
    change (x + (k : ℝ)) ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) at hx
    change (s + (m : ℝ)) ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) at hs
    change ¬ P (x + (k : ℝ), s + (m : ℝ)) at hp
    refine ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, fun hP ↦ hp (hshift k m (x, s) hP)⟩
  have hnull : volume ((Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ∩ {p : ℝ × ℝ | ¬ P p}) = 0 := by
    rwa [inter_comm, ← Measure.restrict_apply₀'
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
      ← unitSquareMeasure_eq_restrict]
  rw [← hmp.measure_preimage_equiv]
  exact measure_mono_null hpre hnull

private lemma quasiMeasurePreserving_fract_prod :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (Int.fract p.1, Int.fract p.2))
      (volume : Measure (ℝ × ℝ)) unitSquareMeasure := by
  refine ⟨(measurable_fst.fract.prodMk measurable_snd.fract).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_fst.fract.prodMk measurable_snd.fract) hs]
  have h0 : ∀ᵐ p ∂unitSquareMeasure, p ∉ s := by
    rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hs0
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (Int.fract p.1, Int.fract p.2) ∉ s := by
    refine ae_volume_of_ae_unitSquare (fun k m p hp ↦ ?_) ?_
    · rwa [Int.fract_add_intCast, Int.fract_add_intCast]
    · filter_upwards [h0, ae_mem_unitSquare] with p hp hmem
      rwa [Int.fract_eq_self.mpr hmem.1, Int.fract_eq_self.mpr hmem.2]
  rw [ae_iff] at hae
  simp only [Classical.not_not] at hae
  exact hae

private lemma measurePreserving_fract_sub (a : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract (x - a))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let a' : ℝ := Int.fract a
  have ha0 : 0 ≤ a' := Int.fract_nonneg a
  have ha1 : a' < 1 := Int.fract_lt_one a
  have hmeas : Measurable (fun x : ℝ ↦ Int.fract (x - a)) :=
    (measurable_id.sub measurable_const).fract
  have hmeas' : Measurable (fun x : ℝ ↦ Int.fract (x - a')) :=
    (measurable_id.sub measurable_const).fract
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs),
    Measure.restrict_apply hs]
  have heq : (fun x : ℝ ↦ Int.fract (x - a)) = fun x : ℝ ↦ Int.fract (x - a') := by
    funext x
    rw [show x - a = x - a' - (⌊a⌋ : ℤ) by dsimp only [a']; linarith [Int.fract_add_floor a],
      Int.fract_sub_intCast]
  rw [heq]
  have hsplit : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) a' ∪ Set.Ico a' 1 :=
    (Set.Ico_union_Ico_eq_Ico ha0 ha1.le).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) a') (Set.Ico a' 1) :=
    Set.Ico_disjoint_Ico_same
  conv_lhs =>
    rw [hsplit, inter_union_distrib_left,
      measure_union (hdisj.mono inter_subset_right inter_subset_right)
        ((hmeas' hs).inter measurableSet_Ico)]
  have hleft : volume ((fun x ↦ Int.fract (x - a')) ⁻¹' s ∩ Set.Ico 0 a') =
      volume (s ∩ Set.Ico (1 - a') 1) := by
    have hpre : (fun x : ℝ ↦ x + (1 - a')) ⁻¹' (s ∩ Set.Ico (1 - a') 1) =
        (fun x ↦ Int.fract (x - a')) ⁻¹' s ∩ Set.Ico 0 a' := by
      ext x; simp only [mem_preimage, mem_inter_iff, mem_Ico]
      constructor
      · rintro ⟨hxs, hx1, hx2⟩
        have hx0a : 0 ≤ x ∧ x < a' := ⟨by linarith, by linarith⟩
        have hfl : ⌊x - a'⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (x - a') = x + (1 - a') := by
          rw [Int.fract, hfl, Int.cast_neg, Int.cast_one]; ring
        exact ⟨by rwa [hfr], hx0a⟩
      · rintro ⟨hxs, hx1, hx2⟩
        have hfl : ⌊x - a'⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (x - a') = x + (1 - a') := by
          rw [Int.fract, hfl, Int.cast_neg, Int.cast_one]; ring
        exact ⟨by rwa [← hfr], by linarith, by linarith⟩
    rw [← hpre, (measurePreserving_add_right volume (1 - a')).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet]
  have hright : volume ((fun x ↦ Int.fract (x - a')) ⁻¹' s ∩ Set.Ico a' 1) =
      volume (s ∩ Set.Ico 0 (1 - a')) := by
    have hpre : (fun x : ℝ ↦ x + (-a')) ⁻¹' (s ∩ Set.Ico 0 (1 - a')) =
        (fun x ↦ Int.fract (x - a')) ⁻¹' s ∩ Set.Ico a' 1 := by
      ext x; simp only [mem_preimage, mem_inter_iff, mem_Ico]
      constructor
      · rintro ⟨hxs, hx1, hx2⟩
        have hxa : a' ≤ x ∧ x < 1 := ⟨by linarith, by linarith⟩
        have hfr : Int.fract (x - a') = x + (-a') := by
          rw [show x + (-a') = x - a' by ring, Int.fract_eq_self]; constructor <;> linarith
        exact ⟨by rwa [hfr], hxa⟩
      · rintro ⟨hxs, hx1, hx2⟩
        have hfr : Int.fract (x - a') = x + (-a') := by
          rw [show x + (-a') = x - a' by ring, Int.fract_eq_self]; constructor <;> linarith
        exact ⟨by rwa [← hfr], by linarith, by linarith⟩
    rw [← hpre, (measurePreserving_add_right volume (-a')).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet]
  have hsplit' : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 - a') ∪ Set.Ico (1 - a') 1 :=
    (Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr ha1.le) (by linarith)).symm
  have hdisj' : Disjoint (Set.Ico (0 : ℝ) (1 - a')) (Set.Ico (1 - a') 1) :=
    Set.Ico_disjoint_Ico_same
  rw [hleft, hright, add_comm, ← measure_union
    (hdisj'.mono inter_subset_right inter_subset_right) (hs.inter measurableSet_Ico),
    ← inter_union_distrib_left, ← hsplit']

private lemma memWienerShiftSpace_of_schwartz (φ : 𝓢(ℝ, ℂ)) :
    MemWienerShiftSpace (φ : ℝ → ℂ) := by
  obtain ⟨C₀, hC₀, h0⟩ := φ.decay 0 0
  obtain ⟨C₂, hC₂, h2⟩ := φ.decay 2 0
  refine memWienerShiftSpace_of_inv_one_add_sq φ.continuous.aestronglyMeasurable
    (C := C₀ + C₂) (by positivity) fun x ↦ ?_
  have h0x : ‖φ x‖ ≤ C₀ := by simpa [norm_iteratedFDeriv_zero] using h0 x
  have h2x : x ^ 2 * ‖φ x‖ ≤ C₂ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h2 x
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma memWienerShiftSpace_timeFreqShiftFun_of_schwartz (a b : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    MemWienerShiftSpace (timeFreqShiftFun a b (φ : ℝ → ℂ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := φ.decay 0 0
  obtain ⟨C₂, hC₂, h2⟩ := φ.decay 2 0
  have hmeas : AEStronglyMeasurable (timeFreqShiftFun a b (φ : ℝ → ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [timeFreqShiftFun_def, modulateFun_def, translateFun_def]
    fun_prop
  refine memWienerShiftSpace_of_inv_one_add_sq hmeas
    (C := 2 * (1 + a ^ 2) * (C₀ + C₂)) (by positivity) fun x ↦ ?_
  have hnorm : ‖timeFreqShiftFun a b (φ : ℝ → ℂ) x‖ = ‖φ (x - a)‖ := by
    rw [timeFreqShiftFun_apply, norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ) =
        ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have h0x : ‖φ (x - a)‖ ≤ C₀ := by simpa [norm_iteratedFDeriv_zero] using h0 (x - a)
  have h2x : (x - a) ^ 2 * ‖φ (x - a)‖ ≤ C₂ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h2 (x - a)
  have hpoly : 1 + x ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + (x - a) ^ 2) := by
    nlinarith [sq_nonneg (x - 2 * a), sq_nonneg (a * (x - a))]
  rw [hnorm, le_div_iff₀ (by positivity)]
  calc ‖φ (x - a)‖ * (1 + x ^ 2)
      ≤ ‖φ (x - a)‖ * (2 * (1 + a ^ 2) * (1 + (x - a) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 2 * (1 + a ^ 2) * (‖φ (x - a)‖ + (x - a) ^ 2 * ‖φ (x - a)‖) := by ring
    _ ≤ 2 * (1 + a ^ 2) * (C₀ + C₂) := by gcongr

/-! ### 1. Quadratic Gabor chirp time-frequency covariance -/

/-- Exact Gabor-chirp covariance relation on `L²(ℝ, ℂ)`:
`C_r (M_b T_a f) = exp (-π i r a²) • M_{b + r a} T_a (C_r f)`. -/
theorem chirpLp_timeFreqShiftLp (r a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpLp r (timeFreqShiftLp a b f) =
      Complex.exp (-(Real.pi * Complex.I * (r : ℂ) * (a : ℂ) ^ 2)) •
        timeFreqShiftLp a (b + r * a) (chirpLp r f) := by
  refine Lp.ext ?_
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving
  filter_upwards [coeFn_chirpLp r (timeFreqShiftLp a b f), coeFn_timeFreqShiftLp a b f,
    Lp.coeFn_smul (Complex.exp (-(Real.pi * Complex.I * (r : ℂ) * (a : ℂ) ^ 2)))
      (timeFreqShiftLp a (b + r * a) (chirpLp r f)),
    coeFn_timeFreqShiftLp a (b + r * a) (chirpLp r f),
    hqmp.ae_eq_comp (coeFn_chirpLp r f)] with t h1 h2 h3 h4 h5
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, chirpFun_apply,
    timeFreqShiftFun_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]
  rw [← mul_assoc _ (Complex.exp _), ← mul_assoc _ (Complex.exp _),
    ← mul_assoc _ (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ### 2. Quasiperiodic extension and `L²` Zak representatives -/

/-- Canonical Zak-type quasiperiodic extension of `g : ℝ × ℝ → ℂ` from `[0, 1) × [0, 1)` to
`ℝ × ℝ`: `(E g)(x, s) = exp (2π i ⌊x⌋ s) * g (fract x, fract s)`. -/
def zakQuasiExtend (g : ℝ × ℝ → ℂ) (x s : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Int.floor x : ℤ) : ℂ) * (s : ℂ)) *
    g (Int.fract x, Int.fract s)

/-- Definitional unfolding of `Gabor.zakQuasiExtend`. -/
theorem zakQuasiExtend_def (g : ℝ × ℝ → ℂ) :
    zakQuasiExtend g = fun (x s : ℝ) ↦
      Complex.exp (2 * Real.pi * Complex.I * ((Int.floor x : ℤ) : ℂ) * (s : ℂ)) *
        g (Int.fract x, Int.fract s) := by rfl

/-- Pointwise evaluation of `Gabor.zakQuasiExtend`. -/
@[simp, grind =]
theorem zakQuasiExtend_apply (g : ℝ × ℝ → ℂ) (x s : ℝ) :
    zakQuasiExtend g x s =
      Complex.exp (2 * Real.pi * Complex.I * ((Int.floor x : ℤ) : ℂ) * (s : ℂ)) *
        g (Int.fract x, Int.fract s) := by rfl

/-- On the fundamental unit square `[0, 1) × [0, 1)`, `zakQuasiExtend g` coincides pointwise with
`g`. -/
theorem zakQuasiExtend_eq_of_mem_unitSquare (g : ℝ × ℝ → ℂ) {x s : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    zakQuasiExtend g x s = g (x, s) := by
  rw [zakQuasiExtend_apply, Int.floor_eq_zero_iff.mpr hx, Int.fract_eq_self.mpr hx,
    Int.fract_eq_self.mpr hs]
  simp

/-- Quasiperiodicity of `zakQuasiExtend` in the first variable:
`(E g)(x + n, s) = exp (2π i n s) * (E g)(x, s)`. -/
theorem zakQuasiExtend_add_int_left (g : ℝ × ℝ → ℂ) (x s : ℝ) (n : ℤ) :
    zakQuasiExtend g (x + n) s =
      Complex.exp (2 * Real.pi * Complex.I * n * s) * zakQuasiExtend g x s := by
  rw [zakQuasiExtend_apply, zakQuasiExtend_apply, Int.floor_add_intCast, Int.fract_add_intCast,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Periodicity of `zakQuasiExtend` in the second variable:
`(E g)(x, s + n) = (E g)(x, s)`. -/
theorem zakQuasiExtend_add_int_right (g : ℝ × ℝ → ℂ) (x s : ℝ) (n : ℤ) :
    zakQuasiExtend g x (s + n) = zakQuasiExtend g x s := by
  rw [zakQuasiExtend_apply, zakQuasiExtend_apply, Int.fract_add_intCast]
  congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (⌊x⌋ : ℂ) * ((s + (n : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (⌊x⌋ : ℂ) * (s : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((⌊x⌋ * n : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int_mul_one, mul_one]

/-- Almost-everywhere congruence on `unitSquareMeasure` lifts via `zakQuasiExtend` to `volume` on
`ℝ × ℝ`. -/
theorem zakQuasiExtend_congr_ae_unitSquare {g₁ g₂ : ℝ × ℝ → ℂ}
    (h : g₁ =ᵐ[unitSquareMeasure] g₂) :
    (fun p : ℝ × ℝ ↦ zakQuasiExtend g₁ p.1 p.2) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ zakQuasiExtend g₂ p.1 p.2 := by
  filter_upwards [quasiMeasurePreserving_fract_prod.ae_eq_comp h] with p hp
  dsimp only [Function.comp_apply] at hp
  rw [zakQuasiExtend_apply, zakQuasiExtend_apply, hp]

/-- Almost-everywhere congruence on `unitSquareMeasure` restricts to `zakQuasiExtend` on
`unitSquareMeasure`. -/
theorem zakQuasiExtend_congr_ae_unitSquare_restrict {g₁ g₂ : ℝ × ℝ → ℂ}
    (h : g₁ =ᵐ[unitSquareMeasure] g₂) :
    (fun p : ℝ × ℝ ↦ zakQuasiExtend g₁ p.1 p.2) =ᵐ[unitSquareMeasure]
      fun p : ℝ × ℝ ↦ zakQuasiExtend g₂ p.1 p.2 :=
  (zakQuasiExtend_congr_ae_unitSquare h).filter_mono (ae_mono unitSquareMeasure_le_volume)

/-- Canonical quasiperiodic representative of `zakTransformLp f` on all of `ℝ × ℝ`. -/
def zakQuasiPeriodicRep (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ × ℝ → ℂ :=
  fun p ↦ zakQuasiExtend (zakTransformLp f) p.1 p.2

/-- Definitional unfolding of `Gabor.zakQuasiPeriodicRep`. -/
theorem zakQuasiPeriodicRep_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep f = fun p ↦ zakQuasiExtend (zakTransformLp f) p.1 p.2 := by rfl

/-- Pointwise evaluation of `Gabor.zakQuasiPeriodicRep`. -/
@[simp, grind =]
theorem zakQuasiPeriodicRep_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (p : ℝ × ℝ) :
    zakQuasiPeriodicRep f p = zakQuasiExtend (zakTransformLp f) p.1 p.2 := by rfl

/-- Quasiperiodicity of `zakQuasiPeriodicRep f` in the first variable. -/
theorem zakQuasiPeriodicRep_add_int_left (f : Lp ℂ 2 (volume : Measure ℝ))
    (x s : ℝ) (n : ℤ) :
    zakQuasiPeriodicRep f (x + n, s) =
      Complex.exp (2 * Real.pi * Complex.I * n * s) * zakQuasiPeriodicRep f (x, s) :=
  zakQuasiExtend_add_int_left _ x s n

/-- Periodicity of `zakQuasiPeriodicRep f` in the second variable. -/
theorem zakQuasiPeriodicRep_add_int_right (f : Lp ℂ 2 (volume : Measure ℝ))
    (x s : ℝ) (n : ℤ) :
    zakQuasiPeriodicRep f (x, s + n) = zakQuasiPeriodicRep f (x, s) :=
  zakQuasiExtend_add_int_right _ x s n

/-- On the fundamental unit square, `zakQuasiPeriodicRep f` agrees `unitSquareMeasure`-a.e. with
`⇑(zakTransformLp f)`. -/
theorem coeFn_zakQuasiPeriodicRep_unitSquare (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep f =ᵐ[unitSquareMeasure] ⇑(zakTransformLp f) := by
  filter_upwards [ae_mem_unitSquare] with p hp
  exact zakQuasiExtend_eq_of_mem_unitSquare _ hp.1 hp.2

/-- For every window `g ∈ W(L∞, ℓ¹)`, `zakQuasiPeriodicRep (hg.memLp_two.toLp g)` agrees
Lebesgue-a.e. on `ℝ × ℝ` with the pointwise Zak transform `zakTransform g`. -/
theorem zakQuasiPeriodicRep_eq_zakTransform_of_memWienerShiftSpace {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) :
    zakQuasiPeriodicRep (hg.memLp_two.toLp g) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2 := by
  refine (zakQuasiExtend_congr_ae_unitSquare (coeFn_zakTransformLp_toLp hg)).trans (.of_forall ?_)
  rintro ⟨x, s⟩
  dsimp only
  rw [zakQuasiExtend_apply]
  have h1 : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  have h2 : s = Int.fract s + (⌊s⌋ : ℝ) := (Int.fract_add_floor s).symm
  conv_rhs => rw [h1, zakTransform_add_int_left, h2, zakTransform_add_int_right]
  rw [← h2]

/-- Plancherel norm identity for `zakQuasiPeriodicRep` over the unit square. -/
theorem zakQuasiPeriodicRep_plancherel (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ p : ℝ × ℝ, ‖zakQuasiPeriodicRep f p‖ ^ 2 ∂unitSquareMeasure = ‖f‖ ^ 2 := by
  have hcongr : ∫ p : ℝ × ℝ, ‖zakQuasiPeriodicRep f p‖ ^ 2 ∂unitSquareMeasure =
      ∫ p : ℝ × ℝ, ‖(zakTransformLp f : ℝ × ℝ → ℂ) p‖ ^ 2 ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zakQuasiPeriodicRep_unitSquare f] with p hp
    rw [hp]
  have hnorm : ∫ p : ℝ × ℝ, ‖(zakTransformLp f : ℝ × ℝ → ℂ) p‖ ^ 2 ∂unitSquareMeasure =
      ‖zakTransformLp f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := zakTransformLp f) (g := zakTransformLp f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  rw [hcongr, hnorm, zakTransformLp.norm_map]

/-- Uniqueness of `zakQuasiPeriodicRep` on the unit square: `zakQuasiPeriodicRep f = 0` a.e.
on `[0, 1) × [0, 1)` iff `f = 0`. -/
theorem zakQuasiPeriodicRep_ae_eq_zero_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ p ∂unitSquareMeasure, zakQuasiPeriodicRep f p = 0) ↔ f = 0 := by
  constructor
  · intro h0
    have hZ : (⇑(zakTransformLp f) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] 0 := by
      filter_upwards [coeFn_zakQuasiPeriodicRep_unitSquare f, h0] with p hp hfp
      exact hp.symm.trans hfp
    have hZ0 : zakTransformLp f = 0 :=
      Lp.ext (hZ.trans (Lp.coeFn_zero ℂ 2 unitSquareMeasure).symm)
    exact zakTransformLp.injective (hZ0.trans (map_zero _).symm)
  · rintro rfl
    filter_upwards [coeFn_zakQuasiPeriodicRep_unitSquare 0,
      Lp.coeFn_zero ℂ 2 unitSquareMeasure] with p hp h0
    rw [hp, map_zero, h0, Pi.zero_apply]

/-- Scalar homogeneity of `zakQuasiPeriodicRep` Lebesgue-a.e. on `ℝ × ℝ`. -/
theorem zakQuasiPeriodicRep_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep (c • f) =ᵐ[volume] fun p ↦ c * zakQuasiPeriodicRep f p := by
  have hae : (⇑(zakTransformLp (c • f)) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun p ↦ c * (zakTransformLp f : ℝ × ℝ → ℂ) p := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (zakTransformLp f)] with p hp
    simpa only [Pi.smul_apply, smul_eq_mul] using hp
  refine (zakQuasiExtend_congr_ae_unitSquare hae).trans (.of_forall fun p ↦ ?_)
  dsimp only
  rw [zakQuasiPeriodicRep_apply, zakQuasiExtend_apply, zakQuasiExtend_apply]
  ring

/-- Additivity of `zakQuasiPeriodicRep` Lebesgue-a.e. on `ℝ × ℝ`. -/
theorem zakQuasiPeriodicRep_add (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep (f₁ + f₂) =ᵐ[volume]
      fun p ↦ zakQuasiPeriodicRep f₁ p + zakQuasiPeriodicRep f₂ p := by
  have hae : (⇑(zakTransformLp (f₁ + f₂)) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun p ↦ (zakTransformLp f₁ : ℝ × ℝ → ℂ) p + (zakTransformLp f₂ : ℝ × ℝ → ℂ) p := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (zakTransformLp f₁) (zakTransformLp f₂)] with p hp
    simpa only [Pi.add_apply] using hp
  refine (zakQuasiExtend_congr_ae_unitSquare hae).trans (.of_forall fun p ↦ ?_)
  dsimp only
  rw [zakQuasiPeriodicRep_apply, zakQuasiPeriodicRep_apply, zakQuasiExtend_apply,
    zakQuasiExtend_apply, zakQuasiExtend_apply]
  ring

/-- Finite linearity of `zakQuasiPeriodicRep` Lebesgue-a.e. on `ℝ × ℝ`. -/
theorem zakQuasiPeriodicRep_linear_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep (∑ i ∈ s, c i • f i) =ᵐ[volume]
      fun p ↦ ∑ i ∈ s, c i * zakQuasiPeriodicRep (f i) p := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (⇑(zakTransformLp (0 : Lp ℂ 2 (volume : Measure ℝ))) : ℝ × ℝ → ℂ) =ᵐ[
          unitSquareMeasure] 0 := by
        rw [map_zero]; exact Lp.coeFn_zero ℂ 2 unitSquareMeasure
      filter_upwards [zakQuasiExtend_congr_ae_unitSquare h0] with p hp
      simpa [zakQuasiPeriodicRep_apply, zakQuasiExtend_apply] using hp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [zakQuasiPeriodicRep_add (c i • f i) (∑ j ∈ s, c j • f j),
        zakQuasiPeriodicRep_smul (c i) (f i), ih] with p hadd hsmul hsum
      rw [hadd, hsmul, hsum, Finset.sum_insert hi]

/-- Joint `AEStronglyMeasurable` property of `zakQuasiPeriodicRep f` on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_zakQuasiPeriodicRep (f : Lp ℂ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (zakQuasiPeriodicRep f) volume := by
  have hcomp : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (zakTransformLp f : ℝ × ℝ → ℂ) (Int.fract p.1, Int.fract p.2)) volume :=
    (Lp.aestronglyMeasurable (zakTransformLp f)).comp_quasiMeasurePreserving
      quasiMeasurePreserving_fract_prod
  have hphase : Measurable (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((Int.floor p.1 : ℤ) : ℂ) * (p.2 : ℂ))) := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine ((measurable_const.mul (measurable_from_top.comp
      (Int.measurable_floor.comp measurable_fst))).mul
      (Complex.continuous_ofReal.measurable.comp measurable_snd))
  exact (hphase.aestronglyMeasurable.mul hcomp).congr (.of_forall fun p ↦ rfl)

/-- For a.e. frequency `s ∈ [0, 1)`, the fibre `x ↦ ‖zakQuasiPeriodicRep f (x, s)‖ ^ 2` is
integrable on `[0, 1)`. -/
theorem zakQuasiPeriodicRep_integrable_sq_fibre (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ s ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Integrable (fun x : ℝ ↦ ‖zakQuasiPeriodicRep f (x, s)‖ ^ 2)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hsq : Integrable (fun p : ℝ × ℝ ↦ ‖zakQuasiPeriodicRep f p‖ ^ 2) unitSquareMeasure := by
    refine ((Lp.memLp (zakTransformLp f)).norm.integrable_sq).congr ?_
    filter_upwards [coeFn_zakQuasiPeriodicRep_unitSquare f] with p hp
    rw [hp]
  rw [unitSquareMeasure_def] at hsq
  exact hsq.prod_left_ae

/-! ### 3. Real Zak covariance for arbitrary time-frequency shifts -/

/-- Pointwise time-frequency shift covariance of `zakTransform`:
`Z (M_b T_a g) (x, s) = exp (2π i b x) * Z g (x - a, s - b)`. -/
theorem zakTransform_timeFreqShiftFun (a b : ℝ) (g : ℝ → ℂ) (x s : ℝ) :
    zakTransform (timeFreqShiftFun a b g) x s =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
        zakTransform g (x - a) (s - b) := by
  simp only [zakTransform_def, timeFreqShiftFun_apply, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  calc Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((x - (m : ℝ) : ℝ) : ℂ)) *
        g (x - (m : ℝ) - a) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))
      = (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((x - (m : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) * g (x - a - (m : ℝ)) := by
        rw [show x - (m : ℝ) - a = x - a - (m : ℝ) by ring]; ring
    _ = Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ) +
          2 * Real.pi * Complex.I * (m : ℂ) * ((s - b : ℝ) : ℂ)) * g (x - a - (m : ℝ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring
    _ = Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
          (g (x - a - (m : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((s - b : ℝ) : ℂ))) := by
        rw [Complex.exp_add]; ring

private lemma memLp_top_zakShiftPhase (a b : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((Int.floor (p.1 - a) : ℤ) : ℂ) *
          ((p.2 - b : ℝ) : ℂ))) ⊤ unitSquareMeasure := by
  have := isFiniteMeasure_unitSquare
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((Int.floor (p.1 - a) : ℤ) : ℂ) *
          ((p.2 - b : ℝ) : ℂ))) := by
    refine (Complex.continuous_exp.measurable.comp ?_).mul
      (Complex.continuous_exp.measurable.comp ?_)
    · exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)
    · refine (measurable_const.mul (measurable_from_top.comp
        (Int.measurable_floor.comp (measurable_fst.sub measurable_const)))).mul ?_
      exact Complex.continuous_ofReal.measurable.comp (measurable_snd.sub measurable_const)
  refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_exp_two_pi_I_mul_real, one_mul, ← Complex.ofReal_intCast,
    norm_exp_two_pi_I_mul_real]

private def zakShiftOp (a b : ℝ) : Lp ℂ 2 unitSquareMeasure →L[ℂ] Lp ℂ 2 unitSquareMeasure :=
  have := isFiniteMeasure_Ico
  let hmp : MeasurePreserving (Prod.map (fun x : ℝ ↦ Int.fract (x - a))
      (fun s : ℝ ↦ Int.fract (s - b))) unitSquareMeasure unitSquareMeasure := by
    rw [unitSquareMeasure_def]
    exact (measurePreserving_fract_sub a).prod (measurePreserving_fract_sub b)
  (Lp.multiplicationOperator (E := ℂ) ((memLp_top_zakShiftPhase a b).toLp _)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ hmp).toContinuousLinearMap

private lemma coeFn_zakShiftOp (a b : ℝ) (F : Lp ℂ 2 unitSquareMeasure) :
    (⇑(zakShiftOp a b F) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.1 : ℂ)) *
        zakQuasiExtend F (p.1 - a) (p.2 - b) := by
  have := isFiniteMeasure_Ico
  let hmp : MeasurePreserving (Prod.map (fun x : ℝ ↦ Int.fract (x - a))
      (fun s : ℝ ↦ Int.fract (s - b))) unitSquareMeasure unitSquareMeasure := by
    rw [unitSquareMeasure_def]
    exact (measurePreserving_fract_sub a).prod (measurePreserving_fract_sub b)
  have heq : zakShiftOp a b F =
      Lp.multiplicationOperator (E := ℂ) ((memLp_top_zakShiftPhase a b).toLp _)
        (Lp.compMeasurePreserving _ hmp F) := rfl
  rw [heq]
  filter_upwards [Lp.multiplicationOperator_ae ((memLp_top_zakShiftPhase a b).toLp _)
      (Lp.compMeasurePreserving _ hmp F),
    (memLp_top_zakShiftPhase a b).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving F hmp] with p hmul hph hcomp
  rw [hmul, smul_eq_mul, hph, hcomp, zakQuasiExtend_apply, Function.comp_apply, Prod.map_apply,
    mul_assoc]

/-- Real Zak covariance on the unit square `[0, 1) × [0, 1)` for arbitrary real shifts `(a, b)`:
`Z (M_b T_a f) (x, s) = exp (2π i b x) * Z f (x - a, s - b)` `unitSquareMeasure`-a.e. -/
theorem zakQuasiPeriodicRep_timeFreqShiftLp_unitSquare (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep (timeFreqShiftLp a b f) =ᵐ[unitSquareMeasure]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.1 : ℂ)) *
        zakQuasiPeriodicRep f (p.1 - a, p.2 - b) := by
  let T₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 unitSquareMeasure :=
    zakTransformLp.toLinearIsometry.toContinuousLinearMap.comp
      (timeFreqShiftLp a b).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 unitSquareMeasure :=
    (zakShiftOp a b).comp zakTransformLp.toLinearIsometry.toContinuousLinearMap
  have hT : ∀ g : Lp ℂ 2 (volume : Measure ℝ), T₁ g = T₂ g := fun g ↦
    DenseRange.induction_on (p := fun g ↦ T₁ g = T₂ g)
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq T₁.continuous T₂.continuous) fun φ ↦ by
    dsimp only [T₁, T₂, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, SchwartzMap.toLpCLM_apply]
    have hφ : MemWienerShiftSpace (φ : ℝ → ℂ) := memWienerShiftSpace_of_schwartz φ
    have htfs : MemWienerShiftSpace (timeFreqShiftFun a b (φ : ℝ → ℂ)) :=
      memWienerShiftSpace_timeFreqShiftFun_of_schwartz a b φ
    have htoLp_tfs : timeFreqShiftLp a b (φ.toLp 2) =
        htfs.memLp_two.toLp (timeFreqShiftFun a b (φ : ℝ → ℂ)) :=
      Lp.ext ((coeFn_timeFreqShiftLp_toLp a b (φ.memLp 2 volume)).trans
        htfs.memLp_two.coeFn_toLp.symm)
    have htoLp_φ : φ.toLp 2 (μ := volume) = hφ.memLp_two.toLp (φ : ℝ → ℂ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ.memLp_two.coeFn_toLp.symm)
    rw [htoLp_tfs, htoLp_φ]
    refine Lp.ext ?_
    have hmp_sub : MeasurePreserving (Prod.map (· - a) (· - b))
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_right volume a).prod (measurePreserving_sub_right volume b)
    have hshift_ae :
        (fun p : ℝ × ℝ ↦ zakQuasiExtend (zakTransformLp (hφ.memLp_two.toLp (φ : ℝ → ℂ)))
          (p.1 - a) (p.2 - b)) =ᵐ[volume]
          fun p : ℝ × ℝ ↦ zakQuasiExtend (fun q ↦ zakTransform (φ : ℝ → ℂ) q.1 q.2)
            (p.1 - a) (p.2 - b) :=
      hmp_sub.quasiMeasurePreserving.ae_eq_comp
        (zakQuasiExtend_congr_ae_unitSquare (coeFn_zakTransformLp_toLp hφ))
    filter_upwards [coeFn_zakTransformLp_toLp htfs, coeFn_zakShiftOp a b
      (zakTransformLp (hφ.memLp_two.toLp (φ : ℝ → ℂ))),
      hshift_ae.filter_mono (ae_mono unitSquareMeasure_le_volume)] with p h1 h2 h3
    rw [h1, h2, h3, zakTransform_timeFreqShiftFun]
    congr 1
    rw [zakQuasiExtend_apply]
    have hx : p.1 - a = Int.fract (p.1 - a) + (⌊p.1 - a⌋ : ℝ) :=
      (Int.fract_add_floor (p.1 - a)).symm
    have hs : p.2 - b = Int.fract (p.2 - b) + (⌊p.2 - b⌋ : ℝ) :=
      (Int.fract_add_floor (p.2 - b)).symm
    conv_lhs => rw [hx, zakTransform_add_int_left, hs, zakTransform_add_int_right]
    rw [← hs]
  have hTf := congrArg (fun x : Lp ℂ 2 unitSquareMeasure ↦ (x : ℝ × ℝ → ℂ)) (hT f)
  filter_upwards [coeFn_zakQuasiPeriodicRep_unitSquare (timeFreqShiftLp a b f),
    coeFn_zakShiftOp a b (zakTransformLp f)] with p hp1 hp2
  rw [hp1]
  have hfp : (⇑(T₁ f) : ℝ × ℝ → ℂ) p = (⇑(T₂ f) : ℝ × ℝ → ℂ) p := congrFun hTf p
  exact hfp.trans hp2

/-- Full real Zak covariance on `ℝ × ℝ` for arbitrary real time-frequency shifts `(a, b)`:
`Z (M_b T_a f) (x, s) = exp (2π i b x) * Z f (x - a, s - b)` Lebesgue-a.e. on `ℝ × ℝ`. -/
theorem zakQuasiPeriodicRep_timeFreqShiftLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun p : ℝ × ℝ ↦ zakQuasiPeriodicRep (timeFreqShiftLp a b f) p) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.1 : ℂ)) *
        zakQuasiPeriodicRep f (p.1 - a, p.2 - b) := by
  refine ae_volume_of_ae_unitSquare (fun k m p hp ↦ ?_)
    (zakQuasiPeriodicRep_timeFreqShiftLp_unitSquare a b f)
  dsimp only at hp ⊢
  rw [zakQuasiPeriodicRep_add_int_left, zakQuasiPeriodicRep_add_int_right, hp,
    show p.1 + (k : ℝ) - a = (p.1 - a) + (k : ℝ) by ring,
    show p.2 + (m : ℝ) - b = (p.2 - b) + (m : ℝ) by ring,
    zakQuasiPeriodicRep_add_int_left, zakQuasiPeriodicRep_add_int_right]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Integer time-frequency shift covariance of `zakQuasiPeriodicRep` Lebesgue-a.e. on `ℝ × ℝ`:
`Z (M_m T_k f) (x, s) = exp (2π i (m x - k s)) * Z f (x, s)`. -/
theorem zakQuasiPeriodicRep_timeFreqShiftLp_int (k m : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakQuasiPeriodicRep (timeFreqShiftLp (k : ℝ) (m : ℝ) f) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (m * p.1 - k * p.2)) *
          zakQuasiPeriodicRep f p := by
  filter_upwards [zakQuasiPeriodicRep_timeFreqShiftLp (k : ℝ) (m : ℝ) f] with p hp
  rw [hp, show p.1 - (k : ℝ) = p.1 + ((-k : ℤ) : ℝ) by push_cast; ring,
    show p.2 - (m : ℝ) = p.2 + ((-m : ℤ) : ℝ) by push_cast; ring,
    zakQuasiPeriodicRep_add_int_left, zakQuasiPeriodicRep_add_int_right,
    ← mul_assoc, ← Complex.exp_add]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (p.1 : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * ((p.2 + ((-m : ℤ) : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (p.1 : ℂ) - (k : ℂ) * (p.2 : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * ((k * m : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int_mul_one, mul_one]

/-! ### 4. Non-vacuity witnesses -/

/-- Non-vacuity witness: the quasiperiodic Zak representative of `1_{[0, 1)}` equals
`(x, s) ↦ exp (2π i ⌊x⌋ s)` Lebesgue-a.e. on `ℝ × ℝ`. -/
theorem zakQuasiPeriodicRep_indicator_Ico :
    zakQuasiPeriodicRep (memWienerShiftSpace_indicator_Ico.memLp_two.toLp
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((Int.floor p.1 : ℤ) : ℂ) * (p.2 : ℂ)) := by
  filter_upwards [zakQuasiPeriodicRep_eq_zakTransform_of_memWienerShiftSpace
    memWienerShiftSpace_indicator_Ico] with p hp
  rw [hp, zakTransform_def]
  have hterm : ∀ m : ℤ,
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (p.1 - (m : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p.2 : ℂ)) =
        if m = ⌊p.1⌋ then
          Complex.exp (2 * Real.pi * Complex.I * ((⌊p.1⌋ : ℤ) : ℂ) * (p.2 : ℂ))
        else 0 := fun m ↦ by
    by_cases hm : m = ⌊p.1⌋
    · subst hm
      have hmem : p.1 - (⌊p.1⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le p.1), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one p.1)⟩
      rw [Set.indicator_of_mem hmem, one_mul]
      simp only [↓reduceIte]
    · have hnot : p.1 - (m : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun ⟨h1, h2⟩ ↦
        hm (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
      rw [Set.indicator_of_notMem hnot, zero_mul]
      simp only [hm, ↓reduceIte]
  simp_rw [hterm, tsum_ite_eq]

/-- Non-vacuity witness for Gabor-chirp covariance at `(r, a, b) = (1, 1, 1/2)`. -/
theorem chirpLp_timeFreqShiftLp_witness (f : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpLp 1 (timeFreqShiftLp 1 (1 / 2) f) =
      (-1 : ℂ) • timeFreqShiftLp 1 (3 / 2) (chirpLp 1 f) := by
  rw [chirpLp_timeFreqShiftLp, show (1 : ℝ) / 2 + 1 * 1 = 3 / 2 by norm_num,
    show -(Real.pi * Complex.I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2) =
      -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

end Gabor
