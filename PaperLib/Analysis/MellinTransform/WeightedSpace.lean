module

public import PaperLib.Analysis.MellinTransform.Plancherel

import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Multidimensional Mellin Product Measures and Power-Weighted $X_c^p(\mathbb{R}_+^n)$ Spaces

This module provides the measure-theoretic foundations for the multidimensional Mellin transform on
the open positive orthant `MeasureTheory.mellinPosOrthant n = (0, ∞)^n` inside `Fin n → ℝ`,
together with the power-weighted spaces $X_c^p(\mathbb{R}_+^n)$ and logarithmic-pullback $L^2$
equivalences to `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `MeasureTheory.mellinPosOrthant`, `MeasureTheory.mellinPosOrthant_def`,
  `MeasureTheory.mem_mellinPosOrthant`, `MeasureTheory.isOpen_mellinPosOrthant`,
  `MeasureTheory.measurableSet_mellinPosOrthant`
- `MeasureTheory.mellinMeasurePi`, `MeasureTheory.mellinMeasurePi_def`,
  `MeasureTheory.instSigmaFiniteMellinMeasurePi`, `MeasureTheory.mellinMeasurePi_pi`,
  `MeasureTheory.mellinMeasurePi_eq_withDensity`, `MeasureTheory.mellinMeasurePi_apply`,
  `MeasureTheory.mellinMeasurePi_compl_posOrthant`, `MeasureTheory.ae_mellinMeasurePi_iff`
- `MeasureTheory.mellinVerticalPiMeasure`, `MeasureTheory.mellinVerticalPiMeasure_def`,
  `MeasureTheory.instSigmaFiniteMellinVerticalPiMeasure`,
  `MeasureTheory.mellinVerticalPiMeasure_eq_smul`,
  `MeasureTheory.mellinVerticalPiMeasure_apply`, `MeasureTheory.ae_mellinVerticalPiMeasure_iff`
- `MeasureTheory.measurePreserving_two_pi_mul_mellinVerticalPiMeasure`,
  `MeasureTheory.measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure`,
  `MeasureTheory.measurePreserving_div_two_pi_mellinVerticalPiMeasure`,
  `MeasureTheory.measurePreserving_exp_neg_mellinMeasurePi_zero`,
  `MeasureTheory.measurableEmbedding_exp_neg_mellinMeasurePi_zero`,
  `MeasureTheory.measurePreserving_neg_log_mellinMeasurePi_zero`
- `MeasureTheory.mellinLogPullbackPi`, `MeasureTheory.mellinLogPullbackPi_def`,
  `MeasureTheory.mellinLogPullbackPi_apply`, `MeasureTheory.norm_mellinLogPullbackPi`
- `MeasureTheory.integral_norm_sq_mellinMeasurePi`,
  `MeasureTheory.integral_norm_sq_rpow_smul_mellinPosOrthant`,
  `MeasureTheory.eLpNorm_two_mellinVerticalPiMeasure`,
  `MeasureTheory.memLp_two_mellinVerticalPiMeasure_iff`,
  `MeasureTheory.integral_norm_sq_mellinVerticalPiMeasure`
- `MeasureTheory.MemXWeightedLpPi`, `MeasureTheory.memXWeightedLpPi_def`,
  `MeasureTheory.memXWeightedLpPi_iff`, `MeasureTheory.xWeightedNormPi`,
  `MeasureTheory.xWeightedNormPi_def`, `MeasureTheory.memXWeightedLpPi_one_iff`,
  `MeasureTheory.xWeightedNormPi_one_eq`,
  `MeasureTheory.eLpNorm_two_mellinMeasurePi_eq_rpow_smul`,
  `MeasureTheory.memLp_two_mellinMeasurePi_iff_rpow_smul`,
  `MeasureTheory.memXWeightedLpPi_two_iff`, `MeasureTheory.xWeightedNormPi_two_eq_eLpNorm`,
  `MeasureTheory.xWeightedNormPi_two_eq`, `MeasureTheory.xWeightedNormPi_two_toLp_eq`,
  `MeasureTheory.xWeightedNormPi_two_sq_eq`, `MeasureTheory.memXWeightedLpPi_top_iff`,
  `MeasureTheory.xWeightedNormPi_top_eq`, `MeasureTheory.ae_norm_le_xWeightedNormPi_top`,
  `MeasureTheory.eLpNorm_two_mellinMeasurePi_eq_mellinLogPullbackPi`,
  `MeasureTheory.memLp_two_mellinMeasurePi_iff_mellinLogPullbackPi`,
  `MeasureTheory.memLp_two_mellinMeasurePi_iff_euclideanSpace`,
  `MeasureTheory.integral_norm_sq_mellinLogPullbackPi`,
  `MeasureTheory.memLp_two_mellinVerticalPiMeasure_iff_euclideanSpace`
-/

public section

open Filter Set Real WithLp
open scoped Topology ENNReal

namespace MeasureTheory

/-! ### Positive orthant, product Mellin measures, and vertical product measure -/

section Measures

/-- The open positive orthant `(0, ∞)^n` inside `Fin n → ℝ`. -/
def mellinPosOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioi 0

/-- Definitional unfolding of `MeasureTheory.mellinPosOrthant`. -/
theorem mellinPosOrthant_def (n : ℕ) :
    mellinPosOrthant n = Set.pi Set.univ fun _ ↦ Set.Ioi 0 := by
  rfl

/-- Membership characterization for `MeasureTheory.mellinPosOrthant`. -/
@[simp, grind =]
theorem mem_mellinPosOrthant {n : ℕ} {x : Fin n → ℝ} :
    x ∈ mellinPosOrthant n ↔ ∀ i, 0 < x i := by
  simp [mellinPosOrthant_def]

/-- The positive orthant `mellinPosOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_mellinPosOrthant (n : ℕ) : IsOpen (mellinPosOrthant n) := by
  rw [mellinPosOrthant_def]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- The positive orthant `mellinPosOrthant n` is Borel measurable in `Fin n → ℝ`. -/
@[simp]
theorem measurableSet_mellinPosOrthant (n : ℕ) : MeasurableSet (mellinPosOrthant n) :=
  (isOpen_mellinPosOrthant n).measurableSet

/-- Power-weighted product Borel measure `Measure.pi fun i ↦ mellinMeasure (c i)` on `Fin n → ℝ`.
-/
noncomputable def mellinMeasurePi {n : ℕ} (c : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ mellinMeasure (c i)

/-- Definitional unfolding of `MeasureTheory.mellinMeasurePi`. -/
theorem mellinMeasurePi_def {n : ℕ} (c : Fin n → ℝ) :
    mellinMeasurePi c = Measure.pi fun i ↦ mellinMeasure (c i) := by
  rfl

/-- The multidimensional weighted Mellin measure `mellinMeasurePi c` is σ-finite. -/
instance instSigmaFiniteMellinMeasurePi {n : ℕ} (c : Fin n → ℝ) :
    SigmaFinite (mellinMeasurePi c) := by
  rw [mellinMeasurePi_def]; infer_instance

/-- Evaluation of `MeasureTheory.mellinMeasurePi` on measurable boxes `Set.pi Set.univ s`. -/
@[simp, grind =]
theorem mellinMeasurePi_pi {n : ℕ} (c : Fin n → ℝ) (s : Fin n → Set ℝ) :
    mellinMeasurePi c (Set.pi Set.univ s) = ∏ i, mellinMeasure (c i) (s i) := by
  rw [mellinMeasurePi_def, Measure.pi_pi]

private lemma measurable_mellinWeightPi {n : ℕ} (c : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ ∏ i, x i ^ (2 * c i - 1)) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (2 * c i - 1)

private lemma ae_mellinWeightPi_pos {n : ℕ} (c : Fin n → ℝ) :
    ∀ᵐ x ∂volume.restrict (mellinPosOrthant n), 0 < ∏ i, x i ^ (2 * c i - 1) := by
  filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_mellinPosOrthant.1 hx i) _

/-- Density representation of `mellinMeasurePi c` as Lebesgue measure restricted to
`mellinPosOrthant n` weighted by `∏ i, x i ^ (2 * c i - 1)`. -/
theorem mellinMeasurePi_eq_withDensity {n : ℕ} (c : Fin n → ℝ) :
    mellinMeasurePi c =
      (volume.restrict (mellinPosOrthant n)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i, x i ^ (2 * c i - 1))) := by
  rw [mellinMeasurePi_def]
  simp_rw [mellinMeasure_def]
  have hpi := TauCeti.pi_withDensity (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun i t ↦ ENNReal.ofReal (t ^ (2 * c i - 1)))
    (fun i ↦ (measurable_id.pow_const (2 * c i - 1)).ennreal_ofReal)
  rw [hpi, ← Measure.restrict_pi_pi, ← mellinPosOrthant_def, volume_pi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _).symm

/-- Evaluation of `mellinMeasurePi c` on a measurable set `s ⊆ Fin n → ℝ`. -/
theorem mellinMeasurePi_apply {n : ℕ} (c : Fin n → ℝ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) :
    mellinMeasurePi c s =
      ∫⁻ x in s ∩ mellinPosOrthant n, ENNReal.ofReal (∏ i, x i ^ (2 * c i - 1)) := by
  rw [mellinMeasurePi_eq_withDensity, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The complement of `mellinPosOrthant n` has zero `mellinMeasurePi c` mass. -/
@[simp]
theorem mellinMeasurePi_compl_posOrthant {n : ℕ} (c : Fin n → ℝ) :
    mellinMeasurePi c (mellinPosOrthant n)ᶜ = 0 := by
  rw [mellinMeasurePi_apply c (measurableSet_mellinPosOrthant n).compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Because `∏ i, x i ^ (2 * c i - 1) > 0` on `mellinPosOrthant n`, `mellinMeasurePi c` and
`volume.restrict (mellinPosOrthant n)` share the same almost-everywhere predicates. -/
theorem ae_mellinMeasurePi_iff {n : ℕ} {c : Fin n → ℝ} {p : (Fin n → ℝ) → Prop} :
    (∀ᵐ x ∂mellinMeasurePi c, p x) ↔ ∀ᵐ x ∂volume.restrict (mellinPosOrthant n), p x := by
  rw [mellinMeasurePi_eq_withDensity,
    ae_withDensity_iff (measurable_mellinWeightPi c).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, ae_mellinWeightPi_pos c] with _ hx hpos
  exact hx (ENNReal.ofReal_pos.2 hpos).ne'

/-- Normalized $n$-dimensional vertical-line Borel measure `(2 * π)⁻¹ ^ n • volume` on
`Fin n → ℝ`. -/
noncomputable def mellinVerticalPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ mellinVerticalMeasure

/-- Definitional unfolding of `MeasureTheory.mellinVerticalPiMeasure`. -/
theorem mellinVerticalPiMeasure_def (n : ℕ) :
    mellinVerticalPiMeasure n = Measure.pi fun _ : Fin n ↦ mellinVerticalMeasure := by
  rfl

/-- The normalized vertical product measure `mellinVerticalPiMeasure n` is σ-finite. -/
instance instSigmaFiniteMellinVerticalPiMeasure (n : ℕ) :
    SigmaFinite (mellinVerticalPiMeasure n) := by
  rw [mellinVerticalPiMeasure_def]; infer_instance

/-- Scalar-multiple form `mellinVerticalPiMeasure n = ENNReal.ofReal ((2 * π)⁻¹ ^ n) • volume`. -/
theorem mellinVerticalPiMeasure_eq_smul (n : ℕ) :
    mellinVerticalPiMeasure n =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) • (volume : Measure (Fin n → ℝ)) := by
  rw [mellinVerticalPiMeasure_def]
  have hfac : (fun _ : Fin n ↦ mellinVerticalMeasure) =
      fun _ ↦ (volume : Measure ℝ).withDensity (fun _ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹) :=
    funext fun _ ↦ by rw [mellinVerticalMeasure_def, withDensity_const]
  rw [hfac, TauCeti.pi_withDensity _ (fun _ ↦ measurable_const)]
  have hprod : (fun _ : Fin n → ℝ ↦ ∏ _ : Fin n, ENNReal.ofReal (2 * Real.pi)⁻¹) =
      fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) := by
    ext _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.2 Real.two_pi_pos.le)]
  rw [← volume_pi, hprod, withDensity_const]

/-- Evaluation of `MeasureTheory.mellinVerticalPiMeasure` on any subset `s ⊆ Fin n → ℝ`. -/
@[simp, grind =]
theorem mellinVerticalPiMeasure_apply (n : ℕ) (s : Set (Fin n → ℝ)) :
    mellinVerticalPiMeasure n s = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) * volume s := by
  rw [mellinVerticalPiMeasure_eq_smul, smul_apply, smul_eq_mul]

private lemma ofReal_inv_two_pi_pow_ne_zero (n : ℕ) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 Real.two_pi_pos) n)).ne'

/-- Because `(2 * π)⁻¹ ^ n > 0`, `mellinVerticalPiMeasure n` and `volume` share the same null sets.
-/
theorem ae_mellinVerticalPiMeasure_iff {n : ℕ} {p : (Fin n → ℝ) → Prop} :
    (∀ᵐ t ∂mellinVerticalPiMeasure n, p t) ↔ ∀ᵐ t ∂volume, p t := by
  rw [mellinVerticalPiMeasure_eq_smul,
    Measure.ae_ennreal_smul_measure_iff (ofReal_inv_two_pi_pow_ne_zero n)]

/-- Coordinatewise $2\pi$-rescaling `ξ ↦ (fun i ↦ 2 * π * ξ i)` is measure-preserving from
`(EuclideanSpace ℝ (Fin n), volume)` to `(Fin n → ℝ, mellinVerticalPiMeasure n)`. -/
theorem measurePreserving_two_pi_mul_mellinVerticalPiMeasure (n : ℕ) :
    MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ 2 * Real.pi * ξ i)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (mellinVerticalPiMeasure n) := by
  have h1 := MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ : Fin n ↦ mellinVerticalMeasure)
    (fun _ ↦ measurePreserving_two_pi_mul_mellinVerticalMeasure)
  rw [← volume_pi, ← mellinVerticalPiMeasure_def] at h1
  exact h1.comp (PiLp.volume_preserving_ofLp (Fin n))

/-- Coordinatewise $2\pi$-rescaling `ξ ↦ (fun i ↦ 2 * π * ξ i)` is a measurable embedding from
`EuclideanSpace ℝ (Fin n)` into `Fin n → ℝ`. -/
theorem measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure (n : ℕ) :
    MeasurableEmbedding (fun ξ : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ 2 * Real.pi * ξ i) := by
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.trans
      (Homeomorph.piCongrRight fun _ ↦ Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne')
  have hcoe : (h : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) =
      fun ξ i ↦ 2 * Real.pi * ξ i := by
    rfl
  rw [← hcoe]; exact h.measurableEmbedding

/-- Coordinatewise division by `2 * π` is measure-preserving from
`(Fin n → ℝ, mellinVerticalPiMeasure n)` to `(EuclideanSpace ℝ (Fin n), volume)`. -/
theorem measurePreserving_div_two_pi_mellinVerticalPiMeasure (n : ℕ) :
    MeasurePreserving (fun t : Fin n → ℝ ↦ WithLp.toLp 2 fun i ↦ t i / (2 * Real.pi))
      (mellinVerticalPiMeasure n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h1 := MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ mellinVerticalMeasure) (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ ↦ measurePreserving_div_two_pi_mellinVerticalMeasure)
  rw [← volume_pi, ← mellinVerticalPiMeasure_def] at h1
  exact (PiLp.volume_preserving_toLp (Fin n)).comp h1

private noncomputable def expNegOrthantHomeomorph (n : ℕ) :
    (Fin n → ℝ) ≃ₜ mellinPosOrthant n where
  toFun u := ⟨fun i ↦ Real.exp (-u i), mem_mellinPosOrthant.2 fun i ↦ Real.exp_pos _⟩
  invFun x := fun i ↦ -Real.log (x.1 i)
  left_inv u := funext fun i ↦ by simp
  right_inv x := Subtype.ext <| funext fun i ↦ by
    simp [Real.exp_log (mem_mellinPosOrthant.1 x.2 i)]
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i).neg) _
  continuous_invFun := continuous_pi fun i ↦ Continuous.neg <|
    continuous_iff_continuousAt.2 fun x ↦
      ContinuousAt.log (((continuous_apply i).comp continuous_subtype_val).continuousAt (x := x))
        (mem_mellinPosOrthant.1 x.2 i).ne'

/-- The exponential coordinate map `u ↦ (fun i ↦ Real.exp (-u i))` is a measurable embedding of
`Fin n → ℝ` into `Fin n → ℝ` with range `mellinPosOrthant n`. -/
theorem measurableEmbedding_exp_neg_mellinMeasurePi_zero (n : ℕ) :
    MeasurableEmbedding (fun u : Fin n → ℝ ↦ fun i ↦ Real.exp (-u i)) := by
  have hcoe : (Subtype.val ∘ expNegOrthantHomeomorph n : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun u i ↦ Real.exp (-u i) := by
    rfl
  rw [← hcoe]
  exact (isOpen_mellinPosOrthant n).isOpenEmbedding_subtypeVal.measurableEmbedding.comp
    (expNegOrthantHomeomorph n).measurableEmbedding

private lemma measurePreserving_expNegOne :
    MeasurePreserving (fun u : ℝ ↦ Real.exp (-u)) volume (mellinMeasure 0) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).measurable, ?_⟩
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) Set.univ u := fun u _ ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt (s := Set.univ)
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := f)
    MeasurableSet.univ hderiv (Real.exp_injective.injOn.comp neg_injective.injOn (mapsTo_univ _ _))
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Set.univ = Set.Ioi 0 := by
    ext t
    refine ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ Real.exp_pos (-u), fun ht ↦ ⟨-Real.log t, trivial, ?_⟩⟩
    simp [Real.exp_log ht]
  have hw : (fun u : ℝ ↦ ENNReal.ofReal |-Real.exp (-u)| * f (Real.exp (-u))) = 1 := by
    ext u; dsimp only [f, Pi.one_apply]
    rw [abs_neg, abs_of_pos (Real.exp_pos (-u)), show (2 : ℝ) * 0 - 1 = -1 by ring,
      Real.rpow_neg_one, ← ENNReal.ofReal_mul (Real.exp_pos (-u)).le,
      mul_inv_cancel₀ (Real.exp_pos (-u)).ne', ENNReal.ofReal_one]
  rw [Measure.restrict_univ, hw, withDensity_one, himg] at hcov
  rwa [mellinMeasure_def]

/-- The exponential coordinate map `u ↦ (fun i ↦ Real.exp (-u i))` is measure-preserving from
`(Fin n → ℝ, volume)` to `(Fin n → ℝ, mellinMeasurePi 0)`. -/
theorem measurePreserving_exp_neg_mellinMeasurePi_zero (n : ℕ) :
    MeasurePreserving (fun u : Fin n → ℝ ↦ fun i ↦ Real.exp (-u i))
      volume (mellinMeasurePi 0) := by
  have h := MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ : Fin n ↦ mellinMeasure 0)
    (fun _ ↦ measurePreserving_expNegOne)
  rwa [← volume_pi, ← mellinMeasurePi_def] at h

/-- The negative-logarithm map `x ↦ (fun i ↦ -Real.log (x i))` is measure-preserving from
`(Fin n → ℝ, mellinMeasurePi 0)` to `(Fin n → ℝ, volume)`. -/
theorem measurePreserving_neg_log_mellinMeasurePi_zero (n : ℕ) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ fun i ↦ -Real.log (x i))
      (mellinMeasurePi 0) volume := by
  have hm : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ -Real.log (x i)) :=
    measurable_pi_iff.2 fun i ↦ (Real.measurable_log.comp (measurable_pi_apply i)).neg
  refine ⟨hm, ?_⟩
  rw [← (measurePreserving_exp_neg_mellinMeasurePi_zero n).map_eq,
    Measure.map_map hm (measurePreserving_exp_neg_mellinMeasurePi_zero n).measurable]
  have hid : ((fun x : Fin n → ℝ ↦ fun i ↦ -Real.log (x i)) ∘
      fun u : Fin n → ℝ ↦ fun i ↦ Real.exp (-u i)) = id := by
    ext u i; simp
  rw [hid]
  exact Measure.map_id

private lemma memLp_comp_iff_of_mp_emb {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup G] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) (hemb : MeasurableEmbedding φ) {p : ℝ≥0∞} {g : β → G} :
    MemLp (g ∘ φ) p μ ↔ MemLp g p ν := by
  rw [memLp_iff, memLp_iff, ← hmp.map_eq, hemb.eLpNorm_map_measure]

private lemma exp_neg_sum_eq_prod_rpow {n : ℕ} (c u : Fin n → ℝ) :
    (∏ i : Fin n, (Real.exp (-u i)) ^ c i) = Real.exp (-∑ i, c i * u i) := by
  have hterm : ∀ i : Fin n, (Real.exp (-u i)) ^ c i = Real.exp (-(c i * u i)) := fun i ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-u i)), Real.log_exp]; ring_nf
  simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib]

end Measures

/-! ### Logarithmic pullback and $L^2$ measure identities -/

section LogarithmicPullback

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Logarithmic Mellin pullback `u ↦ Real.exp (-∑ i, c i * u i) • f (fun i ↦ Real.exp (-u i))`
transporting `(0, ∞)^n` to `Fin n → ℝ`. -/
noncomputable def mellinLogPullbackPi [NormedSpace ℝ E] (c : Fin n → ℝ) (f : (Fin n → ℝ) → E)
    (u : Fin n → ℝ) : E :=
  Real.exp (-∑ i, c i * u i) • f (fun i ↦ Real.exp (-u i))

/-- Definitional unfolding of `MeasureTheory.mellinLogPullbackPi`. -/
theorem mellinLogPullbackPi_def [NormedSpace ℝ E] (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    mellinLogPullbackPi c f =
      fun u ↦ Real.exp (-∑ i, c i * u i) • f (fun i ↦ Real.exp (-u i)) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.mellinLogPullbackPi`. -/
@[simp, grind =]
theorem mellinLogPullbackPi_apply [NormedSpace ℝ E] (c : Fin n → ℝ) (f : (Fin n → ℝ) → E)
    (u : Fin n → ℝ) :
    mellinLogPullbackPi c f u = Real.exp (-∑ i, c i * u i) • f (fun i ↦ Real.exp (-u i)) := by
  rfl

/-- The logarithmic pullback of the zero function vanishes identically. -/
@[simp]
theorem mellinLogPullbackPi_zero [NormedSpace ℝ E] (c : Fin n → ℝ) :
    mellinLogPullbackPi c (0 : (Fin n → ℝ) → E) = 0 := by
  ext u; simp [mellinLogPullbackPi_apply]

/-- Additivity of `MeasureTheory.mellinLogPullbackPi`. -/
@[simp]
theorem mellinLogPullbackPi_add [NormedSpace ℝ E] (c : Fin n → ℝ) (f g : (Fin n → ℝ) → E) :
    mellinLogPullbackPi c (f + g) = mellinLogPullbackPi c f + mellinLogPullbackPi c g := by
  ext u; simp [mellinLogPullbackPi_apply, smul_add]

/-- Negation equivariance of `MeasureTheory.mellinLogPullbackPi`. -/
@[simp]
theorem mellinLogPullbackPi_neg [NormedSpace ℝ E] (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    mellinLogPullbackPi c (-f) = -mellinLogPullbackPi c f := by
  ext u; simp [mellinLogPullbackPi_apply]

/-- Subtraction equivariance of `MeasureTheory.mellinLogPullbackPi`. -/
@[simp]
theorem mellinLogPullbackPi_sub [NormedSpace ℝ E] (c : Fin n → ℝ) (f g : (Fin n → ℝ) → E) :
    mellinLogPullbackPi c (f - g) = mellinLogPullbackPi c f - mellinLogPullbackPi c g := by
  ext u; simp [mellinLogPullbackPi_apply, smul_sub]

/-- Scalar-multiplication equivariance of `MeasureTheory.mellinLogPullbackPi`. -/
@[simp]
theorem mellinLogPullbackPi_smul [NormedSpace ℝ E] {𝕜 : Type*} [SMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : Fin n → ℝ) (a : 𝕜) (f : (Fin n → ℝ) → E) :
    mellinLogPullbackPi c (a • f) = a • mellinLogPullbackPi c f := by
  ext u; simp [mellinLogPullbackPi_apply, smul_comm]

/-- Pointwise norm of `mellinLogPullbackPi c f u`. -/
theorem norm_mellinLogPullbackPi [NormedSpace ℝ E] (c : Fin n → ℝ) (f : (Fin n → ℝ) → E)
    (u : Fin n → ℝ) :
    ‖mellinLogPullbackPi c f u‖ = Real.exp (-∑ i, c i * u i) * ‖f (fun i ↦ Real.exp (-u i))‖ := by
  rw [mellinLogPullbackPi_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The Bochner integral of `‖f x‖ ^ 2` against `mellinMeasurePi c` equals the power-weighted
integral `∫ x in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_mellinMeasurePi (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    (∫ x : Fin n → ℝ, ‖f x‖ ^ 2 ∂mellinMeasurePi c) =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2 := by
  rw [mellinMeasurePi_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_mellinWeightPi c).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _),
    smul_eq_mul]

/-- Pointwise rewrite of the weighted squared-norm integral on `mellinPosOrthant n` into the
unweighted squared-norm integral of `x ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x`. -/
theorem integral_norm_sq_rpow_smul_mellinPosOrthant [NormedSpace ℝ E] (c : Fin n → ℝ)
    (f : (Fin n → ℝ) → E) :
    (∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2) =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, ‖(∏ i, x i ^ (c i - 1 / 2)) • f x‖ ^ 2 :=
  setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ by
    have hnn : ∀ i : Fin n, 0 ≤ x i ^ (c i - 1 / 2) := fun i ↦
      Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _
    rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnn i), mul_pow,
      ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (x i ^ (c i - 1 / 2)) 2,
      ← Real.rpow_mul (le_of_lt (mem_mellinPosOrthant.1 hx i)),
      show (c i - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * c i - 1 by push_cast; ring]

/-- Rescaling relation between `L²(mellinVerticalPiMeasure n)` and `L²(Fin n → ℝ, volume)`. -/
theorem eLpNorm_two_mellinVerticalPiMeasure (n : ℕ) (g : (Fin n → ℝ) → E) :
    eLpNorm g 2 (mellinVerticalPiMeasure n) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  rw [mellinVerticalPiMeasure_eq_smul,
    eLpNorm_smul_measure_of_ne_zero (ofReal_inv_two_pi_pow_ne_zero n)]
  simp [smul_eq_mul]

/-- Square-integrability with respect to `mellinVerticalPiMeasure n` is equivalent to ordinary
Lebesgue square-integrability on `Fin n → ℝ`. -/
theorem memLp_two_mellinVerticalPiMeasure_iff {n : ℕ} {g : (Fin n → ℝ) → E} :
    MemLp g 2 (mellinVerticalPiMeasure n) ↔ MemLp g 2 volume := by
  have hc0 : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 Real.two_pi_pos) n))
      ENNReal.ofReal_ne_top).ne'
  have hctop : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [memLp_iff, memLp_iff, eLpNorm_two_mellinVerticalPiMeasure, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hctop.lt_top, h⟩⟩
  rcases h with ⟨_, hb⟩ | ha | hb
  · exact hb
  · exact absurd ha hc0
  · exact hb ▸ ENNReal.zero_lt_top

/-- The Bochner integral of `‖g t‖ ^ 2` against `mellinVerticalPiMeasure n` equals
`(2 * π)⁻¹ ^ n * ∫ t, ‖g t‖ ^ 2`. -/
theorem integral_norm_sq_mellinVerticalPiMeasure (n : ℕ) (g : (Fin n → ℝ) → E) :
    (∫ t : Fin n → ℝ, ‖g t‖ ^ 2 ∂mellinVerticalPiMeasure n) =
      (2 * Real.pi)⁻¹ ^ n * ∫ t : Fin n → ℝ, ‖g t‖ ^ 2 := by
  rw [mellinVerticalPiMeasure_eq_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n), smul_eq_mul]

private lemma aestronglyMeasurable_mellinMeasurePi_iff (c : Fin n → ℝ)
    {f : (Fin n → ℝ) → E} :
    AEStronglyMeasurable f (mellinMeasurePi c) ↔
      AEStronglyMeasurable f (volume.restrict (mellinPosOrthant n)) := by
  refine ⟨fun h ↦ h.mono_ac ?_, fun h ↦ h.mono_ac ?_⟩
  · rw [mellinMeasurePi_eq_withDensity]
    exact absolutelyContinuous_withDensity_ofReal
      (measurable_mellinWeightPi c).aemeasurable (ae_mellinWeightPi_pos c)
  · rw [mellinMeasurePi_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _

/-- Square-integrability with respect to `mellinVerticalPiMeasure n` is equivalent to `MemLp` of
`fun ξ ↦ g (fun i ↦ 2 * π * ξ i)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem memLp_two_mellinVerticalPiMeasure_iff_euclideanSpace {n : ℕ} {g : (Fin n → ℝ) → E} :
    MemLp g 2 (mellinVerticalPiMeasure n) ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (fun i ↦ 2 * Real.pi * ξ i)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_comp_iff_of_mp_emb (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n)
    (measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure n)).symm

end LogarithmicPullback

/-! ### Weighted $X_c^p(\mathbb{R}_+^n)$ spaces -/

section WeightedLpSpaces

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership predicate for the power-weighted space $X_c^p(\mathbb{R}_+^n)$:
`MemLp (fun x ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p (volume.restrict (mellinPosOrthant n))`.
At `p = ⊤`, `p.toReal⁻¹ = 0`. -/
def MemXWeightedLpPi (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) : Prop :=
  MemLp (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p
    (volume.restrict (mellinPosOrthant n))

/-- Definitional unfolding of `MeasureTheory.MemXWeightedLpPi`. -/
theorem memXWeightedLpPi_def (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) :
    MemXWeightedLpPi c p f ↔
      MemLp (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p
        (volume.restrict (mellinPosOrthant n)) := by
  rfl

/-- Characterization of `MeasureTheory.MemXWeightedLpPi`. -/
@[simp, grind =]
theorem memXWeightedLpPi_iff (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) :
    MemXWeightedLpPi c p f ↔
      MemLp (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p
        (volume.restrict (mellinPosOrthant n)) := by
  rfl

/-- Weighted norm `‖f‖_{X_c^p(\mathbb{R}_+^n)}`. -/
noncomputable def xWeightedNormPi (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) : ℝ :=
  (eLpNorm (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p
    (volume.restrict (mellinPosOrthant n))).toReal

/-- Definitional unfolding of `MeasureTheory.xWeightedNormPi`. -/
theorem xWeightedNormPi_def (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) :
    xWeightedNormPi c p f =
      (eLpNorm (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) p
        (volume.restrict (mellinPosOrthant n))).toReal := by
  rfl

/-- Nonnegativity of `MeasureTheory.xWeightedNormPi`. -/
theorem xWeightedNormPi_nonneg (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) :
    0 ≤ xWeightedNormPi c p f :=
  ENNReal.toReal_nonneg

/-- The zero function belongs to `MemXWeightedLpPi c p`. -/
theorem memXWeightedLpPi_zero (c : Fin n → ℝ) (p : ℝ≥0∞) :
    MemXWeightedLpPi c p (0 : (Fin n → ℝ) → E) := by
  simp [MemXWeightedLpPi]

/-- `xWeightedNormPi` of the zero function is `0`. -/
@[simp]
theorem xWeightedNormPi_zero (c : Fin n → ℝ) (p : ℝ≥0∞) :
    xWeightedNormPi c p (0 : (Fin n → ℝ) → E) = 0 := by
  simp [xWeightedNormPi_def]

/-- `MemXWeightedLpPi` is closed under addition. -/
theorem MemXWeightedLpPi.add {c : Fin n → ℝ} {p : ℝ≥0∞} {f g : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c p f) (hg : MemXWeightedLpPi c p g) :
    MemXWeightedLpPi c p (f + g) :=
  (MemLp.add hf hg).ae_eq (.of_forall fun _ ↦ by simp [smul_add])

/-- `MemXWeightedLpPi` is closed under negation. -/
theorem MemXWeightedLpPi.neg {c : Fin n → ℝ} {p : ℝ≥0∞} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c p f) : MemXWeightedLpPi c p (-f) :=
  (MemLp.neg hf).ae_eq (.of_forall fun _ ↦ by simp [smul_neg])

/-- `MemXWeightedLpPi` is closed under subtraction. -/
theorem MemXWeightedLpPi.sub {c : Fin n → ℝ} {p : ℝ≥0∞} {f g : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c p f) (hg : MemXWeightedLpPi c p g) :
    MemXWeightedLpPi c p (f - g) :=
  (MemLp.sub hf hg).ae_eq (.of_forall fun _ ↦ by simp [smul_sub])

/-- `MemXWeightedLpPi` is closed under scalar multiplication. -/
theorem MemXWeightedLpPi.const_smul {c : Fin n → ℝ} {p : ℝ≥0∞} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c p f) {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E] (a : 𝕜) :
    MemXWeightedLpPi c p (a • f) :=
  (MemLp.const_smul hf a).ae_eq (.of_forall fun _ ↦ by simp [smul_comm])

/-- `xWeightedNormPi` is invariant under negation. -/
@[simp]
theorem xWeightedNormPi_neg (c : Fin n → ℝ) (p : ℝ≥0∞) (f : (Fin n → ℝ) → E) :
    xWeightedNormPi c p (-f) = xWeightedNormPi c p f := by
  have hneg : (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • (-f) x) =
      -(fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) :=
    funext fun _ ↦ smul_neg _ _
  rw [xWeightedNormPi_def, xWeightedNormPi_def, hneg, eLpNorm_neg]

/-- Positive homogeneity of `xWeightedNormPi` under scalar multiplication. -/
theorem xWeightedNormPi_smul (c : Fin n → ℝ) (p : ℝ≥0∞) {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (a : 𝕜) (f : (Fin n → ℝ) → E) :
    xWeightedNormPi c p (a • f) = ‖a‖ * xWeightedNormPi c p f := by
  rw [xWeightedNormPi_def, xWeightedNormPi_def]
  simp_rw [Pi.smul_apply, smul_comm]
  rw [show (fun x : Fin n → ℝ ↦ a • (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) =
      a • fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x from rfl,
    eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Triangle inequality for `xWeightedNormPi` when `1 ≤ p`. -/
theorem xWeightedNormPi_add_le {c : Fin n → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : (Fin n → ℝ) → E} (hf : MemXWeightedLpPi c p f) (hg : MemXWeightedLpPi c p g) :
    xWeightedNormPi c p (f + g) ≤ xWeightedNormPi c p f + xWeightedNormPi c p g := by
  rw [xWeightedNormPi_def, xWeightedNormPi_def, xWeightedNormPi_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) ?_
  have hadd : (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • (f + g) x) =
      (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • f x) +
        (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - p.toReal⁻¹)) • g x) :=
    funext fun _ ↦ smul_add _ _ _
  rw [hadd]
  exact eLpNorm_add_le hp

/-- Almost-everywhere congruent functions on `mellinPosOrthant n` have equal `xWeightedNormPi`. -/
theorem xWeightedNormPi_congr_ae {c : Fin n → ℝ} (p : ℝ≥0∞) {f g : (Fin n → ℝ) → E}
    (h : f =ᵐ[volume.restrict (mellinPosOrthant n)] g) :
    xWeightedNormPi c p f = xWeightedNormPi c p g := by
  rw [xWeightedNormPi_def, xWeightedNormPi_def, eLpNorm_congr_ae (h.mono fun x hx ↦ by rw [hx])]

/-- Specialization of `MemXWeightedLpPi` at `p = 1`. -/
theorem memXWeightedLpPi_one_iff {c : Fin n → ℝ} {f : (Fin n → ℝ) → E} :
    MemXWeightedLpPi c 1 f ↔
      IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - 1)) • f x)
        (mellinPosOrthant n) volume := by
  rw [memXWeightedLpPi_def, ENNReal.toReal_one, inv_one, memLp_one_iff_integrable, IntegrableOn]

/-- Evaluation of `xWeightedNormPi c 1 f` as the weighted $L^1$ integral over
`mellinPosOrthant n`. -/
theorem xWeightedNormPi_one_eq {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c 1 f) :
    xWeightedNormPi c 1 f =
      ∫ x in mellinPosOrthant n, (∏ i, x i ^ (c i - 1)) * ‖f x‖ := by
  have hi := memXWeightedLpPi_one_iff.1 hf
  rw [xWeightedNormPi_def, ENNReal.toReal_one, inv_one,
    eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _)]

private lemma aestronglyMeasurable_rpow_smul_orthant_iff (c : Fin n → ℝ)
    {f : (Fin n → ℝ) → E} :
    AEStronglyMeasurable (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x)
        (volume.restrict (mellinPosOrthant n)) ↔
      AEStronglyMeasurable f (volume.restrict (mellinPosOrthant n)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : Measurable (fun x : Fin n → ℝ ↦ ∏ i, x i ^ (1 / 2 - c i)) :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (1 / 2 - c i)
    refine (hm.aestronglyMeasurable.smul h).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
    change (∏ i, x i ^ (1 / 2 - c i)) • ((∏ i, x i ^ (c i - 1 / 2)) • f x) = f x
    rw [smul_smul, ← Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin n, x i ^ (1 / 2 - c i) * x i ^ (c i - 1 / 2)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [← Real.rpow_add (mem_mellinPosOrthant.1 hx i),
          show (1 / 2 - c i) + (c i - 1 / 2) = 0 by ring, Real.rpow_zero]
    rw [h1, one_smul]
  · exact (Finset.measurable_prod _ fun i _ ↦
      (measurable_pi_apply i).pow_const (c i - 1 / 2)).aestronglyMeasurable.smul h

/-- The `L²(mellinMeasurePi c)` seminorm of `f` equals the unweighted `L²((0, ∞)^n, dx)`
seminorm of `x ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x`. -/
theorem eLpNorm_two_mellinMeasurePi_eq_rpow_smul (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    eLpNorm f 2 (mellinMeasurePi c) =
      eLpNorm (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x) 2
        (volume.restrict (mellinPosOrthant n)) := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (mellinPosOrthant n)
  by_cases hf : AEStronglyMeasurable f μ
  · have hsqrt := (TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ
      (fun x : Fin n → ℝ ↦ ∏ i, x i ^ (2 * c i - 1))
      (measurable_mellinWeightPi c).aemeasurable hf).symm
    rw [← mellinMeasurePi_eq_withDensity] at hsqrt
    refine hsqrt.trans (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
    have hsq : √(∏ i : Fin n, x i ^ (2 * c i - 1)) = ∏ i : Fin n, x i ^ (c i - 1 / 2) := by
      rw [Real.sqrt_prod _ fun i _ ↦
        Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt (mem_mellinPosOrthant.1 hx i)),
        show (2 * c i - 1) * (1 / 2 : ℝ) = c i - 1 / 2 by ring]
    rw [hsq]
  · have hf₁ := mt (aestronglyMeasurable_mellinMeasurePi_iff c).1 hf
    have hf₂ := mt (aestronglyMeasurable_rpow_smul_orthant_iff c).1 hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf₁, eLpNorm_of_not_aestronglyMeasurable hf₂]

/-- Membership `MemLp f 2 (mellinMeasurePi c)` is equivalent to
`MemLp (fun x ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x) 2 (volume.restrict (mellinPosOrthant n))`. -/
theorem memLp_two_mellinMeasurePi_iff_rpow_smul {c : Fin n → ℝ} {f : (Fin n → ℝ) → E} :
    MemLp f 2 (mellinMeasurePi c) ↔
      MemLp (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (c i - 1 / 2)) • f x) 2
        (volume.restrict (mellinPosOrthant n)) := by
  rw [memLp_iff, memLp_iff, eLpNorm_two_mellinMeasurePi_eq_rpow_smul]

/-- Specialization of `MemXWeightedLpPi` at `p = 2`: `MemXWeightedLpPi c 2 f` holds if and only
if `MemLp f 2 (mellinMeasurePi c)`. -/
theorem memXWeightedLpPi_two_iff {c : Fin n → ℝ} {f : (Fin n → ℝ) → E} :
    MemXWeightedLpPi c 2 f ↔ MemLp f 2 (mellinMeasurePi c) := by
  rw [memXWeightedLpPi_def, ENNReal.toReal_ofNat, ← one_div,
    memLp_two_mellinMeasurePi_iff_rpow_smul]

/-- `xWeightedNormPi c 2 f` equals `(eLpNorm f 2 (mellinMeasurePi c)).toReal`. -/
theorem xWeightedNormPi_two_eq_eLpNorm (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    xWeightedNormPi c 2 f = (eLpNorm f 2 (mellinMeasurePi c)).toReal := by
  rw [xWeightedNormPi_def, ENNReal.toReal_ofNat, ← one_div,
    eLpNorm_two_mellinMeasurePi_eq_rpow_smul]

/-- `xWeightedNormPi c 2` of an element `f : Lp E 2 (mellinMeasurePi c)` (in particular for
`E = ℂ`) equals its `Lp` norm `‖f‖`. -/
theorem xWeightedNormPi_two_eq (c : Fin n → ℝ) (f : Lp E 2 (mellinMeasurePi c)) :
    xWeightedNormPi c 2 f = ‖f‖ := by
  rw [xWeightedNormPi_two_eq_eLpNorm, Lp.norm_def]

/-- `xWeightedNormPi c 2 f` equals `‖hf.toLp f‖` for any `hf : MemLp f 2 (mellinMeasurePi c)`. -/
theorem xWeightedNormPi_two_toLp_eq {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf : MemLp f 2 (mellinMeasurePi c)) :
    xWeightedNormPi c 2 f = ‖hf.toLp f‖ := by
  rw [xWeightedNormPi_two_eq_eLpNorm, Lp.norm_toLp]

/-- Squared `xWeightedNormPi c 2 f` equals the weighted $L^2$ integral when
`MemXWeightedLpPi c 2 f`. -/
theorem xWeightedNormPi_two_sq_eq {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c 2 f) :
    xWeightedNormPi c 2 f ^ 2 =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2 := by
  have hf2 := memXWeightedLpPi_two_iff.1 hf
  rw [xWeightedNormPi_two_eq_eLpNorm,
    hf2.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num
  exact integral_norm_sq_mellinMeasurePi c f

/-- Specialization of `MemXWeightedLpPi` at `p = ⊤`. -/
theorem memXWeightedLpPi_top_iff {c : Fin n → ℝ} {f : (Fin n → ℝ) → E} :
    MemXWeightedLpPi c ⊤ f ↔
      MemLp (fun x : Fin n → ℝ ↦ (∏ i, x i ^ c i) • f x) ⊤
        (volume.restrict (mellinPosOrthant n)) := by
  simp [memXWeightedLpPi_def]

/-- Evaluation of `xWeightedNormPi c ⊤ f` via `eLpNormEssSup` for `MemXWeightedLpPi c ⊤ f`. -/
theorem xWeightedNormPi_top_eq {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c ⊤ f) :
    xWeightedNormPi c ⊤ f =
      (eLpNormEssSup (fun x : Fin n → ℝ ↦ (∏ i, x i ^ c i) • f x)
        (volume.restrict (mellinPosOrthant n))).toReal := by
  have hm := (memXWeightedLpPi_top_iff.1 hf).aestronglyMeasurable
  rw [xWeightedNormPi_def]
  simp only [ENNReal.toReal_top, inv_zero, sub_zero]
  rw [eLpNorm_exponent_top hm]

/-- Almost-everywhere weighted bound on `(0, ∞)^n` by `xWeightedNormPi c ⊤ f`. -/
theorem ae_norm_le_xWeightedNormPi_top {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf : MemXWeightedLpPi c ⊤ f) :
    ∀ᵐ x ∂volume.restrict (mellinPosOrthant n),
      (∏ i, x i ^ c i) * ‖f x‖ ≤ xWeightedNormPi c ⊤ f := by
  have hf_top := memXWeightedLpPi_top_iff.1 hf
  have hle : ∀ᵐ x ∂volume.restrict (mellinPosOrthant n),
      ‖(∏ i, x i ^ c i) • f x‖ₑ ≤
        eLpNormEssSup (fun x : Fin n → ℝ ↦ (∏ i, x i ^ c i) • f x)
          (volume.restrict (mellinPosOrthant n)) := ae_le_eLpNormEssSup
  filter_upwards [hle, ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hxe hx
  have hne : eLpNormEssSup (fun x : Fin n → ℝ ↦ (∏ i, x i ^ c i) • f x)
      (volume.restrict (mellinPosOrthant n)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf_top.aestronglyMeasurable]
    exact hf_top.eLpNorm_ne_top
  have hr : ‖(∏ i, x i ^ c i) • f x‖ ≤ xWeightedNormPi c ⊤ f := by
    rw [xWeightedNormPi_top_eq hf, ← toReal_eNorm]
    exact ENNReal.toReal_mono hne hxe
  rwa [norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _)]
    at hr

/-- The `L²(mellinMeasurePi c)` seminorm of `f` equals the `L²(Fin n → ℝ, volume)` seminorm of
`mellinLogPullbackPi c f`. -/
theorem eLpNorm_two_mellinMeasurePi_eq_mellinLogPullbackPi (c : Fin n → ℝ)
    (f : (Fin n → ℝ) → E) :
    eLpNorm f 2 (mellinMeasurePi c) = eLpNorm (mellinLogPullbackPi c f) 2 volume := by
  let h : (Fin n → ℝ) → E := fun x ↦ (∏ i, x i ^ c i) • f x
  have h0 : eLpNorm f 2 (mellinMeasurePi c) = eLpNorm h 2 (mellinMeasurePi 0) := by
    rw [eLpNorm_two_mellinMeasurePi_eq_rpow_smul c f, eLpNorm_two_mellinMeasurePi_eq_rpow_smul 0 h]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
    dsimp only [h]; rw [smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_add (mem_mellinPosOrthant.1 hx i), Pi.zero_apply,
      show (0 : ℝ) - 1 / 2 + c i = c i - 1 / 2 by ring]
  have hcomp : h ∘ (fun u : Fin n → ℝ ↦ fun i ↦ Real.exp (-u i)) = mellinLogPullbackPi c f := by
    ext u
    dsimp only [h, Function.comp_apply]
    rw [mellinLogPullbackPi_apply, exp_neg_sum_eq_prod_rpow]
  rw [h0, ← (measurePreserving_exp_neg_mellinMeasurePi_zero n).map_eq,
    (measurableEmbedding_exp_neg_mellinMeasurePi_zero n).eLpNorm_map_measure, hcomp]

/-- Membership `MemLp f 2 (mellinMeasurePi c)` is equivalent to
`MemLp (mellinLogPullbackPi c f) 2 volume`. -/
theorem memLp_two_mellinMeasurePi_iff_mellinLogPullbackPi {c : Fin n → ℝ}
    {f : (Fin n → ℝ) → E} :
    MemLp f 2 (mellinMeasurePi c) ↔ MemLp (mellinLogPullbackPi c f) 2 volume := by
  rw [memLp_iff, memLp_iff, eLpNorm_two_mellinMeasurePi_eq_mellinLogPullbackPi]

/-- Membership `MemLp f 2 (mellinMeasurePi c)` is equivalent to `MemLp` of
`mellinLogPullbackPi c f ∘ WithLp.ofLp` on `EuclideanSpace ℝ (Fin n)`. -/
theorem memLp_two_mellinMeasurePi_iff_euclideanSpace {c : Fin n → ℝ}
    {f : (Fin n → ℝ) → E} :
    MemLp f 2 (mellinMeasurePi c) ↔
      MemLp (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [memLp_two_mellinMeasurePi_iff_mellinLogPullbackPi]
  exact (memLp_comp_iff_of_mp_emb (PiLp.volume_preserving_ofLp (Fin n))
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).measurableEmbedding).symm

/-- Change of variables `x i = Real.exp (-u i)` identifies the weighted squared-norm integral on
`mellinPosOrthant n` with `∫ u : Fin n → ℝ, ‖mellinLogPullbackPi c f u‖ ^ 2`. -/
theorem integral_norm_sq_mellinLogPullbackPi (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) :
    (∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2) =
      ∫ u : Fin n → ℝ, ‖mellinLogPullbackPi c f u‖ ^ 2 := by
  rw [← integral_norm_sq_mellinMeasurePi, mellinMeasurePi_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_mellinWeightPi c).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hm0 : (∫ x : Fin n → ℝ in mellinPosOrthant n,
      (ENNReal.ofReal (∏ i, x i ^ (2 * c i - 1))).toReal • ‖f x‖ ^ 2) =
      ∫ x : Fin n → ℝ, ‖(∏ i, x i ^ c i) • f x‖ ^ 2 ∂mellinMeasurePi 0 := by
    rw [mellinMeasurePi_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (measurable_mellinWeightPi 0).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ ?_
    have hpos : ∀ i : Fin n, 0 < x i := mem_mellinPosOrthant.1 hx
    simp only [Pi.zero_apply]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hpos i).le _),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hpos i).le _),
      smul_eq_mul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
        Real.rpow_nonneg (hpos i).le _), mul_pow, ← mul_assoc, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (x i ^ c i) 2, ← Real.rpow_mul (hpos i).le,
      ← Real.rpow_add (hpos i), show (2 : ℝ) * 0 - 1 + c i * ((2 : ℕ) : ℝ) = 2 * c i - 1
        by push_cast; ring]
  rw [hm0, ← (measurePreserving_exp_neg_mellinMeasurePi_zero n).integral_comp
    (measurableEmbedding_exp_neg_mellinMeasurePi_zero n)
    (fun x : Fin n → ℝ ↦ ‖(∏ i, x i ^ c i) • f x‖ ^ 2)]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_mellinLogPullbackPi, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
    Real.rpow_nonneg (Real.exp_pos _).le _), exp_neg_sum_eq_prod_rpow]

end WeightedLpSpaces

end MeasureTheory
