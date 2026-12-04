module

public import PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur.Stieltjes

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Two-Parameter Cross-Covariance Squared and Singular-Value Algebraic Spectral Laws

For positive sample-to-dimension aspect ratios `pX = T / N_X > 0` and `pY = T / N_Y > 0`, the
limiting squared-singular-value law of the normalized empirical cross-covariance product
`H = T⁻² X̃ X̃ᵀ Ỹ Ỹᵀ` is the rescaled two-stage generalized Marchenko–Pastur distribution
`PaperLib.ProbabilityTheory.crossCovSqLaw pX pY`, defined as the pushforward of
`generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)` by `t ↦ t / (pX * pY)`. Its
square-root pushforward is `PaperLib.ProbabilityTheory.crossCovSingularLaw pX pY`, while
`PaperLib.ProbabilityTheory.crossCovGramLaw pX pY` and
`PaperLib.ProbabilityTheory.crossCovGramSingularLaw pX pY` capture the `N_X × N_X` Gram matrix
`Cᵀ C` and the singular values of `C = T⁻¹ Ỹᵀ X̃`. All results are proved under standard Lean
axioms.

## Main declarations

- `crossCovSqLaw`, `crossCovSingularLaw`, `crossCovGramLaw`, `crossCovGramSingularLaw` (with
  `_def` lemmas and `IsCompactNonnegProbMeasure` theorems).
- `crossCovSqLaw_diag_eq_productMPSqMeasure`,
  `crossCovSingularLaw_diag_eq_productMarchenkoPasturMeasure`: diagonal identification with
  `PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur`.
- `resolventTransform_crossCovSqLaw_cubic`, `paperStieltjes_crossCovSqLaw_cubic`,
  `resolventTransform_crossCovGramLaw`: upper half-plane cubic Stieltjes equation and Gram relation.
- `crossCovSqLaw_singleton_zero`, `crossCovSingularLaw_singleton_zero`,
  `crossCovGramLaw_singleton_zero`, `crossCovGramSingularLaw_singleton_zero`: exact origin atoms.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Two-parameter cross-covariance laws and diagonal reduction -/

section LawsAndDiagonal

/-- Two-parameter limiting squared spectral measure of `T⁻² X̃ X̃ᵀ Ỹ Ỹᵀ` for aspect ratios
`pX = T / N_X` and `pY = T / N_Y`. -/
noncomputable def crossCovSqLaw (pX pY : ℝ) : Measure ℝ :=
  (generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)).map
    (fun t : ℝ ↦ t / (pX * pY))

/-- Definitional formula for `crossCovSqLaw`. -/
theorem crossCovSqLaw_def (pX pY : ℝ) :
    crossCovSqLaw pX pY =
      (generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)).map
        (fun t : ℝ ↦ t / (pX * pY)) := (rfl)

/-- Singular-value pushforward `(crossCovSqLaw pX pY).map Real.sqrt`. -/
noncomputable def crossCovSingularLaw (pX pY : ℝ) : Measure ℝ :=
  (crossCovSqLaw pX pY).map Real.sqrt

/-- Definitional formula for `crossCovSingularLaw`. -/
theorem crossCovSingularLaw_def (pX pY : ℝ) :
    crossCovSingularLaw pX pY = (crossCovSqLaw pX pY).map Real.sqrt := (rfl)

/-- Limiting spectral measure of the `N_X × N_X` Gram matrix `Cᵀ C` with aspect ratios `pX, pY`.
-/
noncomputable def crossCovGramLaw (pX pY : ℝ) : Measure ℝ :=
  if pX ≤ 1 then
    ENNReal.ofReal pX • crossCovSqLaw pX pY + ENNReal.ofReal (1 - pX) • Measure.dirac 0
  else
    ENNReal.ofReal pX • ((crossCovSqLaw pX pY).restrict ({0}ᶜ) +
      ENNReal.ofReal ((crossCovSqLaw pX pY).real {0} - (1 - pX⁻¹)) • Measure.dirac 0)

/-- Definitional formula for `crossCovGramLaw`. -/
theorem crossCovGramLaw_def (pX pY : ℝ) :
    crossCovGramLaw pX pY =
      if pX ≤ 1 then
        ENNReal.ofReal pX • crossCovSqLaw pX pY + ENNReal.ofReal (1 - pX) • Measure.dirac 0
      else
        ENNReal.ofReal pX • ((crossCovSqLaw pX pY).restrict ({0}ᶜ) +
          ENNReal.ofReal ((crossCovSqLaw pX pY).real {0} - (1 - pX⁻¹)) • Measure.dirac 0) :=
  (rfl)

/-- Singular-value pushforward `(crossCovGramLaw pX pY).map Real.sqrt`. -/
noncomputable def crossCovGramSingularLaw (pX pY : ℝ) : Measure ℝ :=
  (crossCovGramLaw pX pY).map Real.sqrt

/-- Definitional formula for `crossCovGramSingularLaw`. -/
theorem crossCovGramSingularLaw_def (pX pY : ℝ) :
    crossCovGramSingularLaw pX pY = (crossCovGramLaw pX pY).map Real.sqrt := (rfl)

@[simp] theorem crossCovSqLaw_zero_right (pX : ℝ) : crossCovSqLaw pX 0 = 0 := by
  rw [crossCovSqLaw_def, generalizedMarchenkoPasturMeasure_of_not (by simp), Measure.map_zero]

@[simp] theorem crossCovSingularLaw_zero_right (pX : ℝ) : crossCovSingularLaw pX 0 = 0 := by
  rw [crossCovSingularLaw_def, crossCovSqLaw_zero_right, Measure.map_zero]

@[simp] theorem crossCovGramLaw_zero_left (pY : ℝ) : crossCovGramLaw 0 pY = Measure.dirac 0 := by
  rw [crossCovGramLaw_def]; simp

@[simp] theorem crossCovGramSingularLaw_zero_left (pY : ℝ) :
    crossCovGramSingularLaw 0 pY = Measure.dirac 0 := by
  rw [crossCovGramSingularLaw_def, crossCovGramLaw_zero_left, Measure.map_dirac]
  simp

private lemma isCompactNonnegProbMeasure_mp_of_pos {p : ℝ} (hp : 0 < p) :
    IsCompactNonnegProbMeasure (marchenkoPasturMeasure p) := by
  have h1 : generalizedMarchenkoPasturMeasure p (Measure.dirac 1) = marchenkoPasturMeasure p := by
    rw [generalizedMarchenkoPasturMeasure_dirac hp zero_le_one]; simp
  rw [← h1]
  exact isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hp
    (isCompactNonnegProbMeasure_dirac zero_le_one)

private lemma support_map_continuous_compact_local {H : Measure ℝ} (hH : IsCompact H.support)
    {f : ℝ → ℝ} (hf : Continuous f) : (H.map f).support = f '' H.support := by
  have hcl := (hH.image hf).isClosed; ext y; constructor
  · intro hy; by_contra hnot
    have h0 : (H.map f) (f '' H.support)ᶜ = 0 := by
      rw [Measure.map_apply hf.measurable hcl.isOpen_compl.measurableSet]
      exact measure_mono_null (show f ⁻¹' (f '' H.support)ᶜ ⊆ H.supportᶜ from
        fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩) Measure.measure_compl_support
    exact h0.not_gt ((Measure.mem_support_iff_forall y).mp hy _ (hcl.isOpen_compl.mem_nhds hnot))
  · rintro ⟨t, ht, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have hpos := (Measure.mem_support_iff_forall t).mp ht _ ((hV_open.preimage hf).mem_nhds hV_mem)
    rw [← Measure.map_apply hf.measurable hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hV_sub)

private lemma isCompactNonnegProbMeasure_map_continuous {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t ∈ H.support, 0 ≤ f t) : IsCompactNonnegProbMeasure (H.map f) := by
  have := hH.isProbabilityMeasure; rw [isCompactNonnegProbMeasure_iff]
  refine ⟨⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ?_, ?_⟩ <;> rw [support_map_continuous_compact_local hH.isCompact_support hf]
  · exact hH.isCompact_support.image hf
  · rintro _ ⟨t, ht, rfl⟩; exact hf0 t ht

/-- For `0 < pX` and `0 < pY`, `crossCovSqLaw pX pY` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_crossCovSqLaw {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    IsCompactNonnegProbMeasure (crossCovSqLaw pX pY) := by
  have hGMP := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hpY
    (isCompactNonnegProbMeasure_mp_of_pos hpX)
  rw [crossCovSqLaw_def]
  exact isCompactNonnegProbMeasure_map_continuous hGMP (by fun_prop) fun t ht ↦
    div_nonneg (hGMP.support_subset_Ici ht) (mul_pos hpX hpY).le

/-- For `0 < pX` and `0 < pY`, `crossCovSingularLaw pX pY` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_crossCovSingularLaw {pX pY : ℝ} (hpX : 0 < pX)
    (hpY : 0 < pY) : IsCompactNonnegProbMeasure (crossCovSingularLaw pX pY) :=
  isCompactNonnegProbMeasure_map_continuous (isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY)
    Real.continuous_sqrt (fun _ _ ↦ Real.sqrt_nonneg _)

/-- On the diagonal `pX = pY = p`, `crossCovSqLaw p p` coincides with
`productMPSqMeasure p (1 / p)`. -/
theorem crossCovSqLaw_diag_eq_productMPSqMeasure {p : ℝ} (hp : 0 < p) :
    crossCovSqLaw p p = productMPSqMeasure p (1 / p) := by
  have hinv : 0 < 1 / p := by positivity
  rw [crossCovSqLaw_def, productMPSqMeasure_scale hp hinv, productMPSqMeasure_def, one_pow]
  have hmp_eq : generalizedMarchenkoPasturMeasure p (Measure.dirac 1) =
      marchenkoPasturMeasure p := by
    rw [generalizedMarchenkoPasturMeasure_dirac hp zero_le_one]
    simp
  rw [hmp_eq]
  congr 1; funext t; field_simp [hp.ne']

/-- On the diagonal `pX = pY = p`, `crossCovSingularLaw p p` coincides with
`productMarchenkoPasturMeasure p (1 / p)`. -/
theorem crossCovSingularLaw_diag_eq_productMarchenkoPasturMeasure {p : ℝ} (hp : 0 < p) :
    crossCovSingularLaw p p = productMarchenkoPasturMeasure p (1 / p) := by
  rw [crossCovSingularLaw_def, crossCovSqLaw_diag_eq_productMPSqMeasure hp,
    productMarchenkoPasturMeasure_def]

end LawsAndDiagonal

/-! ### Part 2: Upper half-plane cubic Stieltjes equation and exact origin atoms -/

section CubicAndOriginAtom

private lemma mul_pos_im_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    0 < ((a : ℂ) * z).im := by
  rw [im_ofReal_mul]; exact mul_pos ha hz

private lemma resolventTransform_crossCovSqLaw_eq {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    (z : ℂ) :
    resolventTransform (crossCovSqLaw pX pY) z =
      ((pX * pY : ℝ) : ℂ) *
        resolventTransform (generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX))
          (((pX * pY : ℝ) : ℂ) * z) := by
  have hP : 0 < pX * pY := mul_pos hpX hpY
  have hGMP := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hpY
    (isCompactNonnegProbMeasure_mp_of_pos hpX)
  have := hGMP.isProbabilityMeasure
  rw [crossCovSqLaw_def, show (fun t : ℝ ↦ t / (pX * pY)) = fun t : ℝ ↦ (pX * pY)⁻¹ * t + 0 by
      funext t; ring]
  have haff := MeasureTheory.resolventTransform_map_affine
    (μ := generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)) 0 (pX * pY)⁻¹
    (inv_ne_zero hP.ne') z
  simp only [zero_add, ofReal_zero, sub_zero, ofReal_inv] at haff
  simp only [add_zero]
  rw [haff, inv_inv, div_inv_eq_mul, mul_comm z, ofReal_mul]

private lemma companion_neg_inv_identity {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    {z : ℂ} (hz : 0 < z.im) :
    let m := resolventTransform (crossCovSqLaw pX pY) z
    let z₀ : ℂ := ((pX * pY : ℝ) : ℂ) * z
    let s₀ := generalizedCompanionMPStieltjes pY (marchenkoPasturMeasure pX) z₀
    let w := -s₀⁻¹
    0 < z₀.im ∧ 0 < s₀.im ∧ 0 < w.im ∧
      s₀ = ((pY : ℂ) * m + ((pY : ℂ) - 1) / z) / ((pX * pY : ℝ) : ℂ) ∧
      w * resolventTransform (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w = z * m := by
  dsimp only
  have hP : 0 < pX * pY := mul_pos hpX hpY
  have hz₀ : 0 < (((pX * pY : ℝ) : ℂ) * z).im := mul_pos_im_pos hP hz
  have hMP := isCompactNonnegProbMeasure_mp_of_pos hpX
  have := hMP.isProbabilityMeasure
  set z₀ : ℂ := ((pX * pY : ℝ) : ℂ) * z
  set s₀ := generalizedCompanionMPStieltjes pY (marchenkoPasturMeasure pX) z₀
  have hs₀_im : 0 < s₀.im := im_generalizedCompanionMPStieltjes_pos hpY.le hMP hz₀
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ by simp [h] at hs₀_im
  set w : ℂ := -s₀⁻¹
  have hw_im : 0 < w.im := by
    rw [show w = -s₀⁻¹ from rfl, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hs₀_im (Complex.normSq_pos.mpr hs₀_ne)
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hP_ne : ((pX * pY : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have hpY_ne : (pY : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpY.ne'
  set m := resolventTransform (crossCovSqLaw pX pY) z
  have hm_eq := resolventTransform_crossCovSqLaw_eq hpX hpY z
  change m = ((pX * pY : ℝ) : ℂ) *
    resolventTransform
      (generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)) z₀ at hm_eq
  have hcomp := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hpY hMP hz₀
  rw [resolventTransform_generalizedCompanionMPMeasure hpY.le hMP hz₀] at hcomp
  have hs₀_eq : s₀ = ((pY : ℂ) * m + ((pY : ℂ) - 1) / z) / ((pX * pY : ℝ) : ℂ) := by
    have hm₀ : resolventTransform
        (generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX)) z₀ =
        m / ((pX * pY : ℝ) : ℂ) := by
      rw [hm_eq]; field_simp [hP_ne]
    rw [hm₀] at hcomp
    change s₀ = (pY : ℂ) * (m / ((pX * pY : ℝ) : ℂ)) + ((pY : ℂ) - 1) / z₀ at hcomp
    rw [hcomp]
    dsimp only [z₀]; field_simp [hP_ne, hz_ne]
  have hfix := neg_inv_generalizedCompanionMPStieltjes_eq hpY.le hMP hz₀
  rw [show (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s₀) ∂marchenkoPasturMeasure pX) =
      s₀⁻¹ * (1 + w * resolventTransform (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w) by
    rw [← marchenkoPasturMeasure_eq_marchenkoPastur hpX.le, resolventTransform_apply,
      ← integral_const_mul]
    conv_rhs =>
      rw [show (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂marchenkoPasturMeasure pX by simp,
        ← integral_add (integrable_const _)
          ((integrable_resolvent_of_im_ne_zero hw_im.ne').const_mul w),
        ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have htw : (t : ℂ) - w ≠ 0 := fun h ↦ hw_im.ne' (by simpa using (congrArg Complex.im h).symm)
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    rw [show 1 + (t : ℂ) * s₀ = s₀ * ((t : ℂ) - w) by dsimp only [w]; field_simp [hs₀_ne]; ring]
    field_simp [hs₀_ne, htw]; dsimp only [w]; field_simp [hs₀_ne]; ring] at hfix
  have hws : w * s₀ = -1 := by dsimp only [w]; field_simp [hs₀_ne]
  have hz₀s₀ : z₀ * s₀ = (pY : ℂ) * (z * m) + ((pY : ℂ) - 1) := by
    rw [hs₀_eq]; dsimp only [z₀]; field_simp [hP_ne, hz_ne]
  have hmul : (pY : ℂ) * (w * resolventTransform
      (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w) = (pY : ℂ) * (z * m) := by
    have h1 := congrArg (· * s₀) hfix
    rw [show -(generalizedCompanionMPStieltjes pY (marchenkoPasturMeasure pX) z₀)⁻¹ = w from rfl,
      hws, sub_mul, show (pY : ℂ) * (s₀⁻¹ * (1 + w * resolventTransform
        (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w)) * s₀ =
        (pY : ℂ) + (pY : ℂ) * (w * resolventTransform
          (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w) by field_simp [hs₀_ne],
      hz₀s₀] at h1
    apply sub_eq_zero.mp
    calc (pY : ℂ) * (w * resolventTransform
          (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w) - (pY : ℂ) * (z * m)
        = -(((pY : ℂ) * (z * m) + ((pY : ℂ) - 1) - ((pY : ℂ) + (pY : ℂ) * (w * resolventTransform
            (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w))) - (-1)) := by ring
      _ = 0 := by rw [← h1]; ring
  exact ⟨hz₀, hs₀_im, hw_im, hs₀_eq, mul_left_cancel₀ hpY_ne hmul⟩

/-- **Upper half-plane cubic Stieltjes equation** for
`h(z) = -resolventTransform (crossCovSqLaw pX pY) z`:
`z² pX pY h³ + z (pY (1 - pX) + pX (1 - pY)) h² + ((1 - pX)(1 - pY) - z pX pY) h + pX pY = 0`
for all `0 < pX`, `0 < pY`, and `0 < z.im`. -/
theorem paperStieltjes_crossCovSqLaw_cubic {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    {z : ℂ} (hz : 0 < z.im) :
    let h := -resolventTransform (crossCovSqLaw pX pY) z
    z ^ 2 * (pX : ℂ) * (pY : ℂ) * h ^ 3 +
      z * ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * h ^ 2 +
      ((1 - (pX : ℂ)) * (1 - (pY : ℂ)) - z * (pX : ℂ) * (pY : ℂ)) * h +
      (pX : ℂ) * (pY : ℂ) = 0 := by
  dsimp only
  obtain ⟨_, hs₀_im, hw_im, hs₀_eq, hwm_eq⟩ := companion_neg_inv_identity hpX hpY hz
  set m := resolventTransform (crossCovSqLaw pX pY) z
  set z₀ : ℂ := ((pX * pY : ℝ) : ℂ) * z
  set s₀ := generalizedCompanionMPStieltjes pY (marchenkoPasturMeasure pX) z₀
  set w : ℂ := -s₀⁻¹
  set mX := resolventTransform (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩) w
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ by simp [h] at hs₀_im
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hP_ne : ((pX * pY : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_pos hpX hpY).ne'
  have hw_not_supp : w ∉ Complex.ofReal ''
      (TauCeti.Probability.marchenkoPastur ⟨pX, hpX.le⟩).support := by
    rintro ⟨r, _, hr⟩; exact hw_im.ne' (by rw [← hr]; simp)
  have hquad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
    (y := ⟨pX, hpX.le⟩) (z := w) hw_not_supp
  change (pX : ℂ) * w * (mX * mX) + (w + (pX : ℂ) - 1) * mX + 1 = 0 at hquad
  have hquad_w : (pX : ℂ) * (w * mX) ^ 2 + (w + (pX : ℂ) - 1) * (w * mX) + w = 0 := by
    linear_combination w * hquad
  rw [hwm_eq] at hquad_w
  have hws : w * s₀ = -1 := by dsimp only [w]; field_simp [hs₀_ne]
  have hm_eq : (pX : ℂ) * (z * m) ^ 2 * s₀ + ((pX : ℂ) - 1) * (z * m) * s₀ - (z * m) - 1 = 0 := by
    have h1 := congrArg (· * s₀) hquad_w
    rw [show ((pX : ℂ) * (z * m) ^ 2 + (w + (pX : ℂ) - 1) * (z * m) + w) * s₀ =
        (pX : ℂ) * (z * m) ^ 2 * s₀ + (w * s₀) * (z * m) + ((pX : ℂ) - 1) * (z * m) * s₀ +
          (w * s₀) by ring, hws] at h1
    linear_combination h1
  rw [hs₀_eq] at hm_eq
  field_simp [hP_ne, hz_ne] at hm_eq
  rw [ofReal_mul] at hm_eq
  linear_combination -hm_eq

/-- Resolvent-transform form of the cubic equation for
`m = resolventTransform (crossCovSqLaw pX pY) z`.
-/
theorem resolventTransform_crossCovSqLaw_cubic {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    {z : ℂ} (hz : 0 < z.im) :
    let m := resolventTransform (crossCovSqLaw pX pY) z
    z ^ 2 * (pX : ℂ) * (pY : ℂ) * m ^ 3 -
      z * ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * m ^ 2 +
      ((1 - (pX : ℂ)) * (1 - (pY : ℂ)) - z * (pX : ℂ) * (pY : ℂ)) * m -
      (pX : ℂ) * (pY : ℂ) = 0 := by
  have h := paperStieltjes_crossCovSqLaw_cubic hpX hpY hz
  dsimp only at h ⊢; linear_combination -h

private lemma im_mul_resolventTransform_crossCovSqLaw_pos {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (z * resolventTransform (crossCovSqLaw pX pY) z).im := by
  obtain ⟨_, _, hw_im, _, hwm_eq⟩ := companion_neg_inv_identity hpX hpY hz
  rw [← hwm_eq]
  exact TauCeti.Probability.im_mul_resolventTransform_marchenkoPastur_pos hw_im

private lemma one_sub_pY_div_pX_le_companion_atom {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    1 - pY / pX ≤ (generalizedCompanionMPMeasure pY (marchenkoPasturMeasure pX)).real {0} := by
  have hMP := isCompactNonnegProbMeasure_mp_of_pos hpX
  have := hMP.isProbabilityMeasure
  set μ_comp := generalizedCompanionMPMeasure pY (marchenkoPasturMeasure pX)
  have := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hpY.le hMP).isProbabilityMeasure
  refine ge_of_tendsto (MeasureTheory.tendsto_mul_im_resolventTransform (μ := μ_comp) 0) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη_pos : 0 < η := hη
  set z : ℂ := ((0 : ℝ) : ℂ) + (η : ℂ) * I
  have hz : 0 < z.im := by dsimp only [z]; simpa using hη_pos
  rw [resolventTransform_generalizedCompanionMPMeasure hpY.le hMP hz]
  set m := generalizedCompanionMPStieltjes pY (marchenkoPasturMeasure pX) z
  have hm := im_generalizedCompanionMPStieltjes_pos hpY.le hMP hz
  have hm0 : m ≠ 0 := by intro h; change 0 < m.im at hm; rw [h] at hm; simp at hm
  have hsre_le : (-m⁻¹).re ≤ 0 := by
    have hfix := neg_inv_generalizedCompanionMPStieltjes_eq hpY.le hMP hz
    set s := -m⁻¹
    have hs_im : 0 < s.im := by
      rw [show s = -m⁻¹ from rfl, neg_im, inv_im, neg_div, neg_neg]
      exact div_pos hm (Complex.normSq_pos.mpr hm0)
    have hst_ne : ∀ t : ℝ, s - (t : ℂ) ≠ 0 :=
      fun t h ↦ hs_im.ne' (by simpa using congrArg Complex.im h)
    have h1tm_ne : ∀ t : ℝ, 1 + (t : ℂ) * m ≠ 0 := fun t h ↦ by
      have him0 : t = 0 ∨ m.im = 0 := by simpa using congrArg Complex.im h
      have h2 : 1 + t * m.re = 0 := by simpa using congrArg Complex.re h
      rcases him0 with rfl | h0 <;> [norm_num at h2; exact hm.ne' h0]
    have hint1 : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * m)) (marchenkoPasturMeasure pX) :=
      hMP.integrable_of_continuousOn <| Continuous.continuousOn <|
        Complex.continuous_ofReal.div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) h1tm_ne
    have hswap1 : (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂marchenkoPasturMeasure pX).re =
        ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).re ∂marchenkoPasturMeasure pX := by
      simpa using (Complex.reCLM.integral_comp_comm hint1).symm
    have hswap_im : (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂marchenkoPasturMeasure pX).im =
        ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).im ∂marchenkoPasturMeasure pX := by
      simpa using (Complex.imCLM.integral_comp_comm hint1).symm
    have hs_re_eq : s.re = -(pY * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).re
        ∂marchenkoPasturMeasure pX) := by
      have hre := congrArg Complex.re hfix
      change s.re = (z - (pY : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
        ∂marchenkoPasturMeasure pX).re at hre
      simp only [z, zero_add, ofReal_zero, sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
        I_im] at hre
      rw [hswap1] at hre; linarith
    have h_pt (t : ℝ) : ((t : ℂ) / (1 + (t : ℂ) * m)).re =
        (t * (1 + t * m.re)) / Complex.normSq (1 + (t : ℂ) * m) := by
      simp only [div_re, ofReal_re, ofReal_im, add_re, one_re, mul_re, add_im, one_im, mul_im,
        zero_mul, sub_zero, add_zero, zero_add, zero_div]
    have hmre_eq : m.re = -s.re / Complex.normSq s := by
      rw [show m = -s⁻¹ by simp [s], neg_re, inv_re]; ring
    have hA_lt : pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂marchenkoPasturMeasure pX <
        1 := by
      have him := congrArg Complex.im hfix
      change s.im = (z - (pY : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
        ∂marchenkoPasturMeasure pX).im at him
      simp only [z, zero_add, ofReal_zero, mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        add_zero, sub_im] at him
      rw [hswap_im] at him
      have hint_neg : ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).im ∂marchenkoPasturMeasure pX =
          -(m.im * ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m)
            ∂marchenkoPasturMeasure pX) := by
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [div_im, ofReal_re, ofReal_im, add_re, one_re, mul_re, add_im, one_im, mul_im,
          zero_mul, sub_zero, add_zero, zero_add, zero_div]; ring
      have hnormSq_rel : ∀ t : ℝ, Complex.normSq (1 + (t : ℂ) * m) =
          Complex.normSq s⁻¹ * Complex.normSq (s - (t : ℂ)) := fun t ↦ by
        rw [← map_mul, show s⁻¹ * (s - (t : ℂ)) = 1 + (t : ℂ) * m by
          dsimp only [s]; field_simp [hm0]; ring]
      have hns_s : Complex.normSq s⁻¹ = (Complex.normSq s)⁻¹ := map_inv₀ Complex.normSq s
      have him_m : s.im = m.im * Complex.normSq s := by
        have h1 : s.im = m.im / Complex.normSq m := by
          dsimp only [s]; rw [neg_im, inv_im, neg_div, neg_neg]
        have h2 : Complex.normSq s = (Complex.normSq m)⁻¹ := by
          change Complex.normSq (-m⁻¹) = (Complex.normSq m)⁻¹
          rw [Complex.normSq_neg, Complex.normSq_inv]
        rw [h1, h2, div_eq_mul_inv]
      have hs_ne : s ≠ 0 := by intro h; rw [h] at hs_im; simp at hs_im
      have hA_eq : pY * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).im ∂marchenkoPasturMeasure pX =
          -(s.im * (pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
            ∂marchenkoPasturMeasure pX)) := by
        rw [hint_neg]
        have hcongr : ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m)
              ∂marchenkoPasturMeasure pX =
            Complex.normSq s * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
              ∂marchenkoPasturMeasure pX := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only; rw [hnormSq_rel t, hns_s]
          field_simp [(Complex.normSq_pos.mpr hs_ne).ne']
        rw [hcongr, him_m]; ring
      have h1 : s.im * (1 - pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
          ∂marchenkoPasturMeasure pX) = η := by
        rw [hA_eq] at him; linarith
      have hpos_prod : 0 < s.im * (1 - pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
          ∂marchenkoPasturMeasure pX) := h1 ▸ hη_pos
      have hpos_fac := (mul_pos_iff_of_pos_left hs_im).mp hpos_prod
      linarith
    have hint_re_eq : ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * m)).re ∂marchenkoPasturMeasure pX =
        Complex.normSq s * ∫ t : ℝ, t / Complex.normSq (s - (t : ℂ)) ∂marchenkoPasturMeasure pX -
          s.re * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂marchenkoPasturMeasure pX := by
      have hint_t : Integrable (fun t : ℝ ↦ t / Complex.normSq (s - (t : ℂ)))
          (marchenkoPasturMeasure pX) :=
        hMP.integrable_of_continuousOn <| Continuous.continuousOn <|
          continuous_id.div (Complex.continuous_normSq.comp
            (continuous_const.sub Complex.continuous_ofReal)) fun t ↦
              (Complex.normSq_pos.mpr (hst_ne t)).ne'
      have hint_t2 : Integrable (fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ)))
          (marchenkoPasturMeasure pX) :=
        hMP.integrable_of_continuousOn <| Continuous.continuousOn <|
          (continuous_pow 2).div (Complex.continuous_normSq.comp
            (continuous_const.sub Complex.continuous_ofReal)) fun t ↦
              (Complex.normSq_pos.mpr (hst_ne t)).ne'
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint_t.const_mul _) (hint_t2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only; rw [h_pt t]
      have hnormSq_rel : Complex.normSq (1 + (t : ℂ) * m) =
          Complex.normSq s⁻¹ * Complex.normSq (s - (t : ℂ)) := by
        rw [← map_mul, show s⁻¹ * (s - (t : ℂ)) = 1 + (t : ℂ) * m by
          dsimp only [s]; field_simp [hm0]; ring]
      have hm_ns : m.re = -s.re / Complex.normSq s := hmre_eq
      rw [hnormSq_rel, map_inv₀ Complex.normSq s, hm_ns]
      have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr (fun h ↦ by simp [h] at hs_im)
      have hns2_pos : 0 < Complex.normSq (s - (t : ℂ)) := Complex.normSq_pos.mpr (hst_ne t)
      field_simp [hns_pos.ne', hns2_pos.ne']; ring
    have hnn_int : 0 ≤ ∫ t : ℝ, t / Complex.normSq (s - (t : ℂ)) ∂marchenkoPasturMeasure pX :=
      integral_nonneg_of_ae <| hMP.ae_mem_Icc_upperSupportEdge.mono fun t ⟨ht0, _⟩ ↦
        div_nonneg ht0 (Complex.normSq_nonneg _)
    rw [hint_re_eq] at hs_re_eq
    have hprod : s.re * (1 - pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
        ∂marchenkoPasturMeasure pX) ≤ 0 := by
      have : s.re * (1 - pY * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ))
          ∂marchenkoPasturMeasure pX) =
          -(pY * Complex.normSq s * ∫ t : ℝ, t / Complex.normSq (s - (t : ℂ))
            ∂marchenkoPasturMeasure pX) := by linear_combination hs_re_eq
      rw [this]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hpY.le (Complex.normSq_nonneg s)) hnn_int)
    exact nonpos_of_mul_nonpos_left hprod (sub_pos.mpr hA_lt)
  have hmre_nn : 0 ≤ m.re := by
    rw [show m = -(-m⁻¹)⁻¹ by simp, neg_re, inv_re]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hsre_le (Complex.normSq_nonneg _))
  have hmul_m : (-1 : ℂ) =
      z * m - (pY : ℂ) * ∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂marchenkoPasturMeasure pX := by
    have h1 := congrArg (· * m) (neg_inv_generalizedCompanionMPStieltjes_eq hpY.le hMP hz)
    rw [neg_mul, inv_mul_cancel₀ hm0, sub_mul, mul_assoc, ← integral_mul_const] at h1
    exact h1.trans (by congr 2; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hint_tm : Integrable (fun t : ℝ ↦ (t : ℂ) * m / (1 + (t : ℂ) * m))
      (marchenkoPasturMeasure pX) := by
    refine hMP.integrable_of_continuousOn <| Continuous.continuousOn <|
      (Complex.continuous_ofReal.mul continuous_const).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
          have h1 : t * m.im = 0 := by simpa using congrArg Complex.im ht
          have h2 : 1 + t * m.re = 0 := by simpa using congrArg Complex.re ht
          rcases mul_eq_zero.mp h1 with rfl | h0 <;> [norm_num at h2; exact hm.ne' h0]
  have hre_eq := congrArg Complex.re hmul_m
  have hswap : (∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂marchenkoPasturMeasure pX).re =
      ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)).re ∂marchenkoPasturMeasure pX := by
    simpa using (Complex.reCLM.integral_comp_comm hint_tm).symm
  rw [neg_re, one_re, sub_re, (by simp [z] : (z * m).re = -(η * m.im)), mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, hswap] at hre_eq
  have hint_le : ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)).re ∂marchenkoPasturMeasure pX ≤
      min 1 pX⁻¹ := by
    let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else 1
    have hg_int : Integrable g (marchenkoPasturMeasure pX) :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0).compl).congr <|
        ae_of_all _ fun t ↦ by by_cases ht : t = 0 <;> simp [g, ht]
    have hg_val : ∫ t : ℝ, g t ∂marchenkoPasturMeasure pX = min 1 pX⁻¹ := by
      have hge : (fun t : ℝ ↦ ({0}ᶜ : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) t) = g := by
        ext t; by_cases ht : t = 0 <;> simp [g, ht]
      rw [← hge, integral_indicator (measurableSet_singleton 0).compl, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_compl (measurableSet_singleton 0), probReal_univ,
        marchenkoPasturMeasure_real_singleton_zero hpX]
      rcases le_or_gt pX 1 with hp1 | hp1
      · rw [max_eq_left (sub_nonpos.mpr (one_le_inv₀ hpX |>.mpr hp1)), sub_zero,
          min_eq_left ((one_le_inv₀ hpX).mpr hp1)]
      · rw [max_eq_right (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp1).le),
          min_eq_right (inv_lt_one_of_one_lt₀ hp1).le]; ring
    rw [← hg_val]
    refine integral_mono_ae hint_tm.re hg_int <| hMP.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
    dsimp only
    by_cases ht0 : t = 0
    · simp [g, ht0]
    · simp only [g, ht0, ↓reduceIte]
      have h1tm : 1 + (t : ℂ) * m ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; nlinarith [ht.1]
      rw [show (t : ℂ) * m / (1 + (t : ℂ) * m) = 1 - (1 + (t : ℂ) * m)⁻¹ by
        field_simp [h1tm]; ring, sub_re, one_re, inv_re]
      have hre1 : 0 ≤ (1 + (t : ℂ) * m).re := by simp; nlinarith [ht.1]
      linarith [div_nonneg hre1 (Complex.normSq_nonneg (1 + (t : ℂ) * m))]
  have hmin_le : min 1 pX⁻¹ ≤ pX⁻¹ := min_le_right _ _
  have hpY_mul := mul_le_mul_of_nonneg_left (hint_le.trans hmin_le) hpY.le
  rw [← div_eq_mul_inv] at hpY_mul
  linarith

private lemma tendsto_mul_I_nhdsGT_zero_local :
    Tendsto (fun η : ℝ ↦ (η : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).mono_left
    nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := I))

private lemma tendsto_re_mul_resolventTransform_zero_local (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun η : ℝ ↦ η * (resolventTransform μ ((η : ℂ) * I)).re) (𝓝[>] 0) (𝓝 0) := by
  have hdom : Tendsto (fun η : ℝ ↦ ∫ x : ℝ, η * (resolvent (R := ℝ) ((η : ℂ) * I) x).re ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact ((integrable_resolvent_of_im_ne_zero (μ := μ) (z := (η : ℂ) * I)
        (by simpa using (show 0 < η from hη).ne')).re.const_mul η).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη_pos : 0 < η := hη; refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη_pos]
      have hle := (Complex.abs_re_le_norm _).trans
        (Complex.norm_resolvent_real_le ((η : ℂ) * I) x (by simpa using hη_pos.ne'))
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        abs_of_pos hη_pos] at hle
      exact (mul_le_mul_of_nonneg_left hle hη_pos.le).trans_eq (mul_inv_cancel₀ hη_pos.ne')
    · simp_rw [show ∀ η : ℝ, η * (resolvent (R := ℝ) ((η : ℂ) * I) x).re =
        η * x / (x ^ 2 + η ^ 2) from fun η ↦ by
        simp [resolvent, Ring.inverse_eq_inv', Complex.inv_re, Complex.normSq_apply, sq]; ring]
      by_cases hx : x = 0
      · subst hx; simp
      · have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        have hq := (hid.mul_const x).div (tendsto_const_nhds.add (hid.pow 2))
          (by positivity : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
        rw [zero_mul, zero_div] at hq; exact hq
  rw [integral_zero] at hdom; refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [resolventTransform_apply, integral_const_mul]; congr 1
  simpa only [RCLike.re_eq_complex_re] using integral_re (integrable_resolvent_of_im_ne_zero
    (μ := μ) (z := (η : ℂ) * I) (by simpa using (show 0 < η from hη).ne'))

/-- Exact origin atom mass of `crossCovSqLaw pX pY` for `0 < pX`, `0 < pY`:
`max 0 (max (1 - pX⁻¹) (1 - pY⁻¹))`. -/
theorem crossCovSqLaw_singleton_zero {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovSqLaw pX pY {0} = ENNReal.ofReal (max 0 (max (1 - pX⁻¹) (1 - pY⁻¹))) := by
  set μ := crossCovSqLaw pX pY
  have hμ := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have := hμ.isProbabilityMeasure
  let zh : ℝ → ℂ := fun η ↦ -(((η : ℂ) * I) * resolventTransform μ ((η : ℂ) * I))
  have hlim_zh : Tendsto zh (𝓝[>] 0) (𝓝 ((μ.real {0} : ℝ) : ℂ)) := by
    have him := MeasureTheory.tendsto_mul_im_resolventTransform (μ := μ) 0
    have hre := tendsto_re_mul_resolventTransform_zero_local μ
    refine (show Tendsto (fun η : ℝ ↦
        ((η * (resolventTransform μ ((η : ℂ) * I)).im : ℝ) : ℂ) -
          ((η * (resolventTransform μ ((η : ℂ) * I)).re : ℝ) : ℂ) * I)
        (𝓝[>] 0) (𝓝 ((μ.real {0} : ℝ) : ℂ)) by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp him).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hre).mul
          tendsto_const_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    dsimp only [zh]
    apply Complex.ext <;> simp [mul_re, mul_im]
  have hcub_rel : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (pX : ℂ) * (pY : ℂ) * (zh η) ^ 3 +
        ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * (zh η) ^ 2 +
        (1 - (pX : ℂ)) * (1 - (pY : ℂ)) * (zh η) +
        ((η : ℂ) * I) * (pX : ℂ) * (pY : ℂ) * (1 - zh η) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hz : 0 < ((η : ℂ) * I).im := by simpa using (show 0 < η from hη)
    have hcub := paperStieltjes_crossCovSqLaw_cubic hpX hpY hz
    have hmul := congrArg (· * ((η : ℂ) * I)) hcub
    dsimp only [zh]
    linear_combination hmul
  have hpoly_lim : Tendsto (fun η : ℝ ↦
      (pX : ℂ) * (pY : ℂ) * (zh η) ^ 3 +
        ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * (zh η) ^ 2 +
        (1 - (pX : ℂ)) * (1 - (pY : ℂ)) * (zh η) +
        ((η : ℂ) * I) * (pX : ℂ) * (pY : ℂ) * (1 - zh η))
      (𝓝[>] 0)
      (𝓝 ((pX : ℂ) * (pY : ℂ) * ((μ.real {0} : ℝ) : ℂ) ^ 3 +
        ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * ((μ.real {0} : ℝ) : ℂ) ^ 2 +
        (1 - (pX : ℂ)) * (1 - (pY : ℂ)) * ((μ.real {0} : ℝ) : ℂ))) := by
    have ht1 : Tendsto (fun η : ℝ ↦ (pX : ℂ) * (pY : ℂ) * (zh η) ^ 3) (𝓝[>] 0)
        (𝓝 ((pX : ℂ) * (pY : ℂ) * ((μ.real {0} : ℝ) : ℂ) ^ 3)) :=
      tendsto_const_nhds.mul (hlim_zh.pow 3)
    have ht2 : Tendsto (fun η : ℝ ↦
        ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * (zh η) ^ 2) (𝓝[>] 0)
        (𝓝 (((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) *
          ((μ.real {0} : ℝ) : ℂ) ^ 2)) :=
      tendsto_const_nhds.mul (hlim_zh.pow 2)
    have ht3 : Tendsto (fun η : ℝ ↦ (1 - (pX : ℂ)) * (1 - (pY : ℂ)) * (zh η)) (𝓝[>] 0)
        (𝓝 ((1 - (pX : ℂ)) * (1 - (pY : ℂ)) * ((μ.real {0} : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul hlim_zh
    have ht4 : Tendsto (fun η : ℝ ↦ ((η : ℂ) * I) * (pX : ℂ) * (pY : ℂ) * (1 - zh η))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun η : ℝ ↦ ((η : ℂ) * I) * (pX : ℂ) * (pY : ℂ) * (1 - zh η))
          (𝓝[>] 0) (𝓝 (0 * (pX : ℂ) * (pY : ℂ) * (1 - ((μ.real {0} : ℝ) : ℂ)))) :=
        (((tendsto_mul_I_nhdsGT_zero_local.mul tendsto_const_nhds).mul tendsto_const_nhds).mul
          (tendsto_const_nhds.sub hlim_zh))
      simpa using h0
    simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4
  have hrootC : (pX : ℂ) * (pY : ℂ) * ((μ.real {0} : ℝ) : ℂ) ^ 3 +
      ((pY : ℂ) * (1 - (pX : ℂ)) + (pX : ℂ) * (1 - (pY : ℂ))) * ((μ.real {0} : ℝ) : ℂ) ^ 2 +
      (1 - (pX : ℂ)) * (1 - (pY : ℂ)) * ((μ.real {0} : ℝ) : ℂ) = 0 :=
    tendsto_nhds_unique hpoly_lim (tendsto_const_nhds.congr' (hcub_rel.mono fun _ h ↦ h.symm))
  have hroot_poly : pX * pY * μ.real {0} ^ 3 +
      (pY * (1 - pX) + pX * (1 - pY)) * μ.real {0} ^ 2 +
      (1 - pX) * (1 - pY) * μ.real {0} = 0 := by exact_mod_cast hrootC
  have hroot : μ.real {0} * (pX * μ.real {0} - (pX - 1)) * (pY * μ.real {0} - (pY - 1)) = 0 := by
    linear_combination hroot_poly
  have h0 : 0 ≤ μ.real {0} := measureReal_nonneg
  have h1 : 1 - pX⁻¹ ≤ μ.real {0} := by
    have hMP := isCompactNonnegProbMeasure_mp_of_pos hpX
    set μ_comp := generalizedCompanionMPMeasure pY (marchenkoPasturMeasure pX)
    have := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hpY.le hMP)
      |>.isProbabilityMeasure
    have h2 : 1 - pY / pX ≤ μ_comp.real {0} := one_sub_pY_div_pX_le_companion_atom hpX hpY
    have hcomp0 : μ_comp {0} = ENNReal.ofReal (μ_comp.real {0}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ_comp _)]
    have hgmp0 : generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX) {0} =
        ENNReal.ofReal (if 1 ≤ pY then (1 - pY⁻¹) + pY⁻¹ * μ_comp.real {0}
          else pY⁻¹ * (μ_comp.real {0} - (1 - pY))) := by
      rcases le_or_gt 1 pY with hpY1 | hpY1
      · simp only [hpY1, ↓reduceIte]
        rw [generalizedMarchenkoPasturMeasure_of_one_le hpY1 hMP]
        change ENNReal.ofReal (1 - pY⁻¹) * Measure.dirac 0 {0} +
            ENNReal.ofReal pY⁻¹ * μ_comp {0} = _
        rw [Measure.dirac_apply_of_mem (mem_singleton 0), mul_one, hcomp0,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hpY.le),
          ← ENNReal.ofReal_add (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpY1))
            (mul_nonneg (inv_nonneg.mpr hpY.le) measureReal_nonneg)]
      · simp only [not_le.mpr hpY1, ↓reduceIte]
        rw [generalizedMarchenkoPasturMeasure_of_lt_one hpY hpY1 hMP]
        change ENNReal.ofReal pY⁻¹ * (μ_comp.restrict {0}ᶜ {0} +
            ENNReal.ofReal (μ_comp.real {0} - (1 - pY)) * Measure.dirac 0 {0}) = _
        rw [Measure.restrict_apply (measurableSet_singleton 0), inter_compl_self, measure_empty,
          zero_add, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hpY.le)]
    have hsq0 : μ {0} =
        ENNReal.ofReal (if 1 ≤ pY then (1 - pY⁻¹) + pY⁻¹ * μ_comp.real {0}
          else pY⁻¹ * (μ_comp.real {0} - (1 - pY))) := by
      rw [show μ {0} = crossCovSqLaw pX pY {0} from rfl, crossCovSqLaw_def,
        Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
        show (fun t : ℝ ↦ t / (pX * pY)) ⁻¹' {0} = {0} by
          ext t; simp [(mul_pos hpX hpY).ne'], hgmp0]
    rw [Measure.real, hsq0, ENNReal.toReal_ofReal]
    · split_ifs with hpY1
      · have hmul : pY⁻¹ * (1 - pY / pX) ≤ pY⁻¹ * μ_comp.real {0} :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpY.le)
        have hcancel : pY⁻¹ * (1 - pY / pX) = pY⁻¹ - pX⁻¹ := by field_simp [hpY.ne', hpX.ne']
        linarith
      · have hmul : pY⁻¹ * ((1 - pY / pX) - (1 - pY)) ≤ pY⁻¹ * (μ_comp.real {0} - (1 - pY)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpY.le)
        have hcancel : pY⁻¹ * ((1 - pY / pX) - (1 - pY)) = 1 - pX⁻¹ := by
          field_simp [hpY.ne', hpX.ne']; ring
        linarith
    · split_ifs with hpY1
      · exact add_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpY1))
          (mul_nonneg (inv_nonneg.mpr hpY.le) measureReal_nonneg)
      · have h1 := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hpY.le hMP
        exact mul_nonneg (inv_nonneg.mpr hpY.le) (by linarith)
  have h2 : 1 - pY⁻¹ ≤ μ.real {0} := by
    have hMP := isCompactNonnegProbMeasure_mp_of_pos hpX
    set μ_comp := generalizedCompanionMPMeasure pY (marchenkoPasturMeasure pX)
    have := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hpY.le hMP)
      |>.isProbabilityMeasure
    have hcomp0 : μ_comp {0} = ENNReal.ofReal (μ_comp.real {0}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ_comp _)]
    have hgmp0 : generalizedMarchenkoPasturMeasure pY (marchenkoPasturMeasure pX) {0} =
        ENNReal.ofReal (if 1 ≤ pY then (1 - pY⁻¹) + pY⁻¹ * μ_comp.real {0}
          else pY⁻¹ * (μ_comp.real {0} - (1 - pY))) := by
      rcases le_or_gt 1 pY with hpY1 | hpY1
      · simp only [hpY1, ↓reduceIte]
        rw [generalizedMarchenkoPasturMeasure_of_one_le hpY1 hMP]
        change ENNReal.ofReal (1 - pY⁻¹) * Measure.dirac 0 {0} +
            ENNReal.ofReal pY⁻¹ * μ_comp {0} = _
        rw [Measure.dirac_apply_of_mem (mem_singleton 0), mul_one, hcomp0,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hpY.le),
          ← ENNReal.ofReal_add (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpY1))
            (mul_nonneg (inv_nonneg.mpr hpY.le) measureReal_nonneg)]
      · simp only [not_le.mpr hpY1, ↓reduceIte]
        rw [generalizedMarchenkoPasturMeasure_of_lt_one hpY hpY1 hMP]
        change ENNReal.ofReal pY⁻¹ * (μ_comp.restrict {0}ᶜ {0} +
            ENNReal.ofReal (μ_comp.real {0} - (1 - pY)) * Measure.dirac 0 {0}) = _
        rw [Measure.restrict_apply (measurableSet_singleton 0), inter_compl_self, measure_empty,
          zero_add, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hpY.le)]
    have hsq0 : μ {0} =
        ENNReal.ofReal (if 1 ≤ pY then (1 - pY⁻¹) + pY⁻¹ * μ_comp.real {0}
          else pY⁻¹ * (μ_comp.real {0} - (1 - pY))) := by
      rw [show μ {0} = crossCovSqLaw pX pY {0} from rfl, crossCovSqLaw_def,
        Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
        show (fun t : ℝ ↦ t / (pX * pY)) ⁻¹' {0} = {0} by
          ext t; simp [(mul_pos hpX hpY).ne'], hgmp0]
    rw [Measure.real, hsq0, ENNReal.toReal_ofReal]
    · split_ifs with hpY1
      · linarith [mul_nonneg (inv_nonneg.mpr hpY.le) (measureReal_nonneg : 0 ≤ μ_comp.real {0})]
      · have h1 := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hpY.le hMP
        have hpos : 0 ≤ pY⁻¹ * (μ_comp.real {0} - (1 - pY)) :=
          mul_nonneg (inv_nonneg.mpr hpY.le) (by linarith)
        have hneg : 1 - pY⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hpY).mpr (not_le.mp hpY1).le)
        linarith
    · split_ifs with hpY1
      · exact add_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpY1))
          (mul_nonneg (inv_nonneg.mpr hpY.le) measureReal_nonneg)
      · have h1 := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hpY.le hMP
        exact mul_nonneg (inv_nonneg.mpr hpY.le) (by linarith)
  have h1p : pX - 1 ≤ pX * μ.real {0} := by
    have := mul_le_mul_of_nonneg_left h1 hpX.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hpX.ne'] at this
  have h2p : pY - 1 ≤ pY * μ.real {0} := by
    have := mul_le_mul_of_nonneg_left h2 hpY.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hpY.ne'] at this
  have hreal : μ.real {0} = max 0 (max (1 - pX⁻¹) (1 - pY⁻¹)) := by
    rcases mul_eq_zero.mp hroot with h12 | h30
    · rcases mul_eq_zero.mp h12 with ha | hb
      · rw [ha] at h1 h2 ⊢; simp only [max_def]; split_ifs <;> linarith
      · have hval : μ.real {0} = 1 - pX⁻¹ := by
          have : pX * μ.real {0} = pX - 1 := sub_eq_zero.mp hb
          field_simp [hpX.ne']; linarith
        rw [hval] at h0 h2 ⊢; simp only [max_def]; split_ifs <;> linarith
    · have hval : μ.real {0} = 1 - pY⁻¹ := by
        have : pY * μ.real {0} = pY - 1 := sub_eq_zero.mp h30
        field_simp [hpY.ne']; linarith
      rw [hval] at h0 h1 ⊢; simp only [max_def]; split_ifs <;> linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hreal]

/-- Exact origin atom mass of `crossCovSingularLaw pX pY`:
`max 0 (max (1 - pX⁻¹) (1 - pY⁻¹))`. -/
theorem crossCovSingularLaw_singleton_zero {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovSingularLaw pX pY {0} = ENNReal.ofReal (max 0 (max (1 - pX⁻¹) (1 - pY⁻¹))) := by
  have hμ := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have hneg : crossCovSqLaw pX pY (Iio 0) = 0 :=
    measure_mono_null (show Iio (0 : ℝ) ⊆ (crossCovSqLaw pX pY).supportᶜ from
      fun x hx hsupp ↦ not_le_of_gt hx (hμ.support_subset_Ici hsupp)) Measure.measure_compl_support
  rw [crossCovSingularLaw_def, Measure.map_apply Real.continuous_sqrt.measurable
      (measurableSet_singleton 0),
    show Real.sqrt ⁻¹' {0} = Iic 0 by ext x; simp [Real.sqrt_eq_zero'], ← Iio_union_right,
    measure_union (by simp) (measurableSet_singleton 0), hneg, zero_add,
    crossCovSqLaw_singleton_zero hpX hpY]

private lemma one_sub_inv_le_crossCovSqLaw_real_zero {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    1 - pX⁻¹ ≤ (crossCovSqLaw pX pY).real {0} := by
  have hμ := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have := hμ.isProbabilityMeasure
  rw [Measure.real, crossCovSqLaw_singleton_zero hpX hpY,
    ENNReal.toReal_ofReal (le_max_left _ _)]
  exact le_max_of_le_right (le_max_left _ _)

/-- Exact origin atom mass of `crossCovGramLaw pX pY`:
`max 0 (max (1 - pX) (1 - pX / pY))`. -/
theorem crossCovGramLaw_singleton_zero {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovGramLaw pX pY {0} = ENNReal.ofReal (max 0 (max (1 - pX) (1 - pX / pY))) := by
  have hμ := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have := hμ.isProbabilityMeasure
  rw [crossCovGramLaw_def]
  split_ifs with hpX1
  · change ENNReal.ofReal pX * crossCovSqLaw pX pY {0} +
        ENNReal.ofReal (1 - pX) * Measure.dirac 0 {0} = _
    rw [crossCovSqLaw_singleton_zero hpX hpY, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one,
      ← ENNReal.ofReal_mul hpX.le,
      ← ENNReal.ofReal_add (mul_nonneg hpX.le (le_max_left _ _)) (sub_nonneg.mpr hpX1)]
    congr 1
    have h1pX : 0 ≤ 1 - pX := by linarith
    have h2pX : 1 - pX⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hpX).mpr hpX1)
    rcases le_or_gt pY 1 with hpY1 | hpY1
    · have hle : 1 - pX / pY ≤ 1 - pX := sub_le_sub_left (le_div_self hpX.le hpY hpY1) 1
      have h2pY : 1 - pY⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hpY).mpr hpY1)
      have hmax1 : max 0 (max (1 - pX⁻¹) (1 - pY⁻¹)) = 0 := by
        simp only [max_def]; split_ifs <;> linarith
      have hmax2 : max 0 (max (1 - pX) (1 - pX / pY)) = 1 - pX := by
        simp only [max_def]; split_ifs <;> linarith
      rw [hmax1, hmax2, mul_zero, zero_add]
    · have hgt : 1 - pX < 1 - pX / pY := sub_lt_sub_left (div_lt_self hpX hpY1) 1
      have h2pY : 0 ≤ 1 - pY⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hpY1.le)
      have hmul : pX * (1 - pY⁻¹) + (1 - pX) = 1 - pX / pY := by
        field_simp [hpY.ne']; ring
      simp only [max_def]; split_ifs <;> linarith
  · push Not at hpX1
    change ENNReal.ofReal pX * ((crossCovSqLaw pX pY).restrict ({0}ᶜ) {0} +
        ENNReal.ofReal ((crossCovSqLaw pX pY).real {0} - (1 - pX⁻¹)) * Measure.dirac 0 {0}) = _
    rw [Measure.restrict_apply (measurableSet_singleton 0), inter_compl_self, measure_empty,
      zero_add, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one,
      ← ENNReal.ofReal_mul hpX.le, Measure.real, crossCovSqLaw_singleton_zero hpX hpY,
      ENNReal.toReal_ofReal (le_max_left _ _)]
    congr 1
    have h1pX : 1 - pX ≤ 0 := by linarith
    have h2pX : 0 ≤ 1 - pX⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hpX1.le)
    rcases le_or_gt pX pY with hXY | hYX
    · have hle : 0 ≤ 1 - pX / pY := sub_nonneg.mpr ((div_le_one hpY).mpr hXY)
      have hinv_le : 1 - pX⁻¹ ≤ 1 - pY⁻¹ := sub_le_sub_left (inv_anti₀ hpX hXY) 1
      have hmul : pX * (1 - pY⁻¹ - (1 - pX⁻¹)) = 1 - pX / pY := by
        field_simp [hpX.ne', hpY.ne']; ring
      simp only [max_def]; split_ifs <;> linarith
    · have hgt : 1 - pX / pY < 0 := sub_neg.mpr ((one_lt_div hpY).mpr hYX)
      have hinv_lt : 1 - pY⁻¹ < 1 - pX⁻¹ := sub_lt_sub_left (inv_strictAnti₀ hpY hYX) 1
      have hmul : pX * (1 - pY⁻¹ - (1 - pX⁻¹)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpX.le (by linarith)
      simp only [max_def]; split_ifs <;> linarith

/-- For `0 < pX` and `0 < pY`, `crossCovGramLaw pX pY` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_crossCovGramLaw {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    IsCompactNonnegProbMeasure (crossCovGramLaw pX pY) := by
  have hsq := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have := hsq.isProbabilityMeasure
  set μ := crossCovSqLaw pX pY
  have hprob : IsProbabilityMeasure (crossCovGramLaw pX pY) := ⟨by
    rw [crossCovGramLaw_def]; split_ifs with hpX1
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hpX.le (sub_nonneg.mpr hpX1)]
      simp
    · push Not at hpX1
      have hatom := one_sub_inv_le_crossCovSqLaw_real_zero hpX hpY
      have hcompl : μ {0}ᶜ = ENNReal.ofReal (1 - μ.real {0}) := by
        rw [measure_compl (measurableSet_singleton 0) (measure_ne_top μ _), measure_univ,
          ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have h1 : 0 ≤ 1 - μ.real {0} := sub_nonneg.mpr <|
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ, mul_one]
      rw [hcompl, ← ENNReal.ofReal_add h1 (sub_nonneg.mpr hatom), ← ENNReal.ofReal_mul hpX.le,
        show pX * (1 - μ.real {0} + (μ.real {0} - (1 - pX⁻¹))) = 1 by field_simp [hpX.ne']; ring,
        ENNReal.ofReal_one]⟩
  have hsub : (crossCovGramLaw pX pY).support ⊆ insert 0 μ.support := by
    have hcl : IsClosed (insert (0 : ℝ) μ.support) :=
      isClosed_singleton.union Measure.isClosed_support
    have h0_zero : crossCovGramLaw pX pY (insert 0 μ.support)ᶜ = 0 := by
      have h0 : (0 : ℝ) ∉ (insert 0 μ.support)ᶜ := fun h ↦ h (mem_insert 0 _)
      have hμ0 : μ (insert 0 μ.support)ᶜ = 0 :=
        measure_mono_null (show (insert 0 μ.support)ᶜ ⊆ μ.supportᶜ from
          fun _ hx hmem ↦ hx (mem_insert_of_mem 0 hmem)) Measure.measure_compl_support
      rw [crossCovGramLaw_def]; split_ifs
      · change ENNReal.ofReal pX * μ (insert 0 μ.support)ᶜ +
            ENNReal.ofReal (1 - pX) * Measure.dirac 0 (insert 0 μ.support)ᶜ = 0
        rw [hμ0, Measure.dirac_apply' _ hcl.isOpen_compl.measurableSet]; simp [h0]
      · have hr0 : μ.restrict ({0}ᶜ) (insert 0 μ.support)ᶜ = 0 := by
          rw [Measure.restrict_apply hcl.isOpen_compl.measurableSet]
          exact measure_mono_null inter_subset_left hμ0
        change ENNReal.ofReal pX * (μ.restrict ({0}ᶜ) (insert 0 μ.support)ᶜ +
            ENNReal.ofReal (μ.real {0} - (1 - pX⁻¹)) *
              Measure.dirac 0 (insert 0 μ.support)ᶜ) = 0
        rw [hr0, Measure.dirac_apply' _ hcl.isOpen_compl.measurableSet]; simp [h0]
    intro x hx; by_contra hnot
    exact absurd h0_zero (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
      (hcl.isOpen_compl.mem_nhds hnot)))
  exact isCompactNonnegProbMeasure_iff.mpr ⟨hprob,
    (isCompact_singleton.union hsq.isCompact_support).of_isClosed_subset
      Measure.isClosed_support hsub, hsub.trans (insert_subset le_rfl hsq.support_subset_Ici)⟩

/-- For `0 < pX` and `0 < pY`, `crossCovGramSingularLaw pX pY` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_crossCovGramSingularLaw {pX pY : ℝ} (hpX : 0 < pX)
    (hpY : 0 < pY) : IsCompactNonnegProbMeasure (crossCovGramSingularLaw pX pY) :=
  isCompactNonnegProbMeasure_map_continuous (isCompactNonnegProbMeasure_crossCovGramLaw hpX hpY)
    Real.continuous_sqrt (fun _ _ ↦ Real.sqrt_nonneg _)

/-- Exact origin atom mass of `crossCovGramSingularLaw pX pY`:
`max 0 (max (1 - pX) (1 - pX / pY))`. -/
theorem crossCovGramSingularLaw_singleton_zero {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovGramSingularLaw pX pY {0} = ENNReal.ofReal (max 0 (max (1 - pX) (1 - pX / pY))) := by
  have hμ := isCompactNonnegProbMeasure_crossCovGramLaw hpX hpY
  have hneg : crossCovGramLaw pX pY (Iio 0) = 0 :=
    measure_mono_null (show Iio (0 : ℝ) ⊆ (crossCovGramLaw pX pY).supportᶜ from
      fun x hx hsupp ↦ not_le_of_gt hx (hμ.support_subset_Ici hsupp)) Measure.measure_compl_support
  rw [crossCovGramSingularLaw_def, Measure.map_apply Real.continuous_sqrt.measurable
      (measurableSet_singleton 0),
    show Real.sqrt ⁻¹' {0} = Iic 0 by ext x; simp [Real.sqrt_eq_zero'], ← Iio_union_right,
    measure_union (by simp) (measurableSet_singleton 0), hneg, zero_add,
    crossCovGramLaw_singleton_zero hpX hpY]

/-- Resolvent transform relation between `crossCovGramLaw pX pY` and `crossCovSqLaw pX pY` on
`ℂ⁺`. -/
theorem resolventTransform_crossCovGramLaw {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY)
    {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (crossCovGramLaw pX pY) z =
      (pX : ℂ) * resolventTransform (crossCovSqLaw pX pY) z + ((pX : ℂ) - 1) / z := by
  set μ := crossCovSqLaw pX pY
  have hμ := isCompactNonnegProbMeasure_crossCovSqLaw hpX hpY
  have := hμ.isProbabilityMeasure
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hint_d : Integrable (resolvent (R := ℝ) z) (Measure.dirac (0 : ℝ)) :=
    integrable_resolvent_of_im_ne_zero hz.ne'
  have hint_μ : Integrable (resolvent (R := ℝ) z) μ := integrable_resolvent_of_im_ne_zero hz.ne'
  have hdir0 : resolventTransform (Measure.dirac (0 : ℝ)) z = -z⁻¹ := by
    rw [resolventTransform_dirac]; simp [resolvent, Ring.inverse_eq_inv']
  rw [crossCovGramLaw_def]; split_ifs with hpX1
  · have hres : resolventTransform (ENNReal.ofReal pX • μ +
        ENNReal.ofReal (1 - pX) • Measure.dirac 0) z =
        (pX : ℂ) * resolventTransform μ z + ((1 - pX : ℝ) : ℂ) * (-z⁻¹) := by
      rw [resolventTransform_apply,
        integral_add_measure (hint_μ.smul_measure ENNReal.ofReal_ne_top)
          (hint_d.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hpX.le,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hpX1), ← resolventTransform_apply,
        ← resolventTransform_apply, hdir0, real_smul, real_smul]
    rw [hres]; push_cast; ring
  · push Not at hpX1
    have hatom := one_sub_inv_le_crossCovSqLaw_real_zero hpX hpY
    have hsplit : resolventTransform μ z =
        resolventTransform (μ.restrict ({0}ᶜ)) z + (μ.real {0} : ℂ) * (-z⁻¹) := by
      conv_lhs =>
        rw [resolventTransform_apply,
          ← Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton 0)]
      rw [integral_add_measure hint_μ.restrict hint_μ.restrict, integral_singleton,
        ← resolventTransform_apply, real_smul, add_comm,
        show resolvent (R := ℝ) z (0 : ℝ) = -z⁻¹ by simp [resolvent, Ring.inverse_eq_inv']]
    have hres : resolventTransform (ENNReal.ofReal pX • (μ.restrict ({0}ᶜ) +
        ENNReal.ofReal (μ.real {0} - (1 - pX⁻¹)) • Measure.dirac (0 : ℝ))) z =
        (pX : ℂ) * (resolventTransform (μ.restrict ({0}ᶜ)) z +
          ((μ.real {0} - (1 - pX⁻¹) : ℝ) : ℂ) * (-z⁻¹)) := by
      rw [resolventTransform_apply, integral_smul_measure, ENNReal.toReal_ofReal hpX.le, real_smul,
        integral_add_measure hint_μ.restrict (hint_d.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hatom), real_smul,
        ← resolventTransform_apply, ← resolventTransform_apply, hdir0]
    rw [hres, hsplit]; push_cast; field_simp [hpX.ne', hz0]; ring

end CubicAndOriginAtom

end PaperLib.ProbabilityTheory
