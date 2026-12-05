/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
public import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
public import PaperLib.MeasureTheory.Integral.SphereMonomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Complex Unit Sphere Slice Integration, Monomial Orthogonality, and Strict Positivity

Develops circle-phase slice integration and positivity properties for the normalized sphere
measure `MeasureTheory.complexSphereMeasure d` on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1`:

1. Circle-phase invariance
   (`MeasureTheory.measurePreserving_circlePhaseSphereHomeomorph_complexSphereMeasure`).
2. Tonelli and Bochner slice integration formulas averaging over $e^{i\theta}$ slices
   (`MeasureTheory.lintegral_complexSphereMeasure_eq_lintegral_slice`,
   `MeasureTheory.complexSphereMeasure_eq_zero_iff_ae_slice_eq_zero`,
   `MeasureTheory.integral_complexSphereMeasure_eq_integral_slice`).
3. Mixed monomial orthogonality
   (`MeasureTheory.integral_complexSphereMeasure_monomial_mul_star_eq_zero`), strict positivity on
   nonempty open sets (`MeasureTheory.instIsOpenPosMeasureComplexSphereMeasure`), and vanishing of
   nonnegative continuous functions with zero sphere integral
   (`MeasureTheory.eq_zero_of_nonneg_of_integral_complexSphereMeasure_eq_zero`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

open MvPolynomial (circlePhaseSphereHomeomorph measurePreserving_circlePhaseSphereHomeomorph
  instIsOpenPosMeasureComplexToSphereVolume)

private noncomputable abbrev CSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

private noncomputable abbrev CSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

private lemma sphere_int {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (CSphere d)) [IsFiniteMeasure μ] {f : CSphere d → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Circle phase rotation `ζ ↦ e^{iθ} • ζ` preserves `complexSphereMeasure d`. -/
theorem measurePreserving_circlePhaseSphereHomeomorph_complexSphereMeasure (d : ℕ) (θ : ℝ) :
    MeasurePreserving (MvPolynomial.circlePhaseSphereHomeomorph d θ)
      (complexSphereMeasure d) (complexSphereMeasure d) := by
  have hm := (circlePhaseSphereHomeomorph d θ).continuous.measurable
  refine ⟨hm, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hm hB, complexSphereMeasure_apply, complexSphereMeasure_apply,
    (measurePreserving_circlePhaseSphereHomeomorph d θ).measure_preimage hB.nullMeasurableSet]

private lemma cont_rotSphere (d : ℕ) :
    Continuous (fun p : ℝ × CSphere d ↦ circlePhaseSphereHomeomorph d p.1 p.2) :=
  Continuous.subtype_mk ((show Continuous fun p : ℝ × CSphere d ↦
    Complex.exp ((p.1 : ℂ) * Complex.I) • (p.2 : CSpace d) by fun_prop).congr
    fun _ ↦ by simp) _

private lemma map_prod_rotSphere (d : ℕ) :
    ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (complexSphereMeasure d)).map
      (fun p : ℝ × CSphere d ↦ circlePhaseSphereHomeomorph d p.1 p.2) =
      ENNReal.ofReal (2 * Real.pi) • complexSphereMeasure d := by
  have hc := cont_rotSphere d
  ext B hB; rw [Measure.map_apply hc.measurable hB, smul_apply, smul_eq_mul,
    Measure.prod_apply (hc.measurable hB)]
  have hpre (θ) : complexSphereMeasure d (Prod.mk θ ⁻¹' ((fun p : ℝ × _ ↦
      circlePhaseSphereHomeomorph d p.1 p.2) ⁻¹' B)) = complexSphereMeasure d B :=
    (measurePreserving_circlePhaseSphereHomeomorph_complexSphereMeasure d θ).measure_preimage
      hB.nullMeasurableSet
  simp_rw [hpre, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    mul_comm]

/-- Tonelli slice integration for nonnegative extended-real functions on `∂𝔹^d`. -/
theorem lintegral_complexSphereMeasure_eq_lintegral_slice (d : ℕ)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ, f ζ ∂(complexSphereMeasure d) = ∫⁻ ζ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        f (MvPolynomial.circlePhaseSphereHomeomorph d θ ζ)) ∂(complexSphereMeasure d) := by
  have hc := cont_rotSphere d
  have hc0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos
  have hmi : Measurable fun ζ : CSphere d ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      f (circlePhaseSphereHomeomorph d θ ζ) := (hf.comp hc.measurable).lintegral_prod_left'
  have hprod : ENNReal.ofReal (2 * Real.pi) * ∫⁻ ζ, f ζ ∂(complexSphereMeasure d) =
      ∫⁻ ζ, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        f (circlePhaseSphereHomeomorph d θ ζ)) ∂(complexSphereMeasure d) := calc
    _ = ∫⁻ x, f x ∂(ENNReal.ofReal (2 * Real.pi) • complexSphereMeasure d) := by
        rw [lintegral_smul_measure]; rfl
    _ = ∫⁻ p, f (circlePhaseSphereHomeomorph d p.1 p.2)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (complexSphereMeasure d)) := by
        rw [← map_prod_rotSphere d, lintegral_map hf hc.measurable]
    _ = _ := lintegral_prod_symm _ (hf.comp hc.measurable).aemeasurable
  rw [lintegral_const_mul _ hmi, ← hprod, ← mul_assoc,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- Null-set slice criterion: `complexSphereMeasure d B = 0` iff almost every slice has Lebesgue
measure zero on `Ioc 0 (2π)`. -/
theorem complexSphereMeasure_eq_zero_iff_ae_slice_eq_zero (d : ℕ)
    {B : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)} (hB : MeasurableSet B) :
    complexSphereMeasure d B = 0 ↔ ∀ᵐ ζ ∂(complexSphereMeasure d),
      volume {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
        MvPolynomial.circlePhaseSphereHomeomorph d θ ζ ∈ B} = 0 := by
  have hc := cont_rotSphere d
  have hc0 : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  let indB : CSphere d → ℝ≥0∞ := B.indicator 1
  have hindB : Measurable indB := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, lintegral_complexSphereMeasure_eq_lintegral_slice d hindB,
    lintegral_eq_zero_iff (f := fun ζ ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), indB (circlePhaseSphereHomeomorph d θ ζ))
    (((hindB.comp hc.measurable).lintegral_prod_left').const_mul _)]
  refine eventually_congr (Eventually.of_forall fun ζ ↦ ?_)
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ * _ = 0 ↔ _; rw [mul_eq_zero, or_iff_right hc0]
  have hmθ : MeasurableSet ((fun θ : ℝ ↦ circlePhaseSphereHomeomorph d θ ζ) ⁻¹' B) :=
    (hc.comp (continuous_id.prodMk continuous_const)).measurable hB
  change ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
    ((fun θ : ℝ ↦ circlePhaseSphereHomeomorph d θ ζ) ⁻¹' B).indicator 1 θ = 0 ↔ _
  rw [lintegral_indicator_one hmθ, Measure.restrict_apply hmθ]
  simp only [inter_def, mem_preimage, mem_Ioc, and_comm]

/-- Bochner slice integration formula on the complex unit sphere. -/
theorem integral_complexSphereMeasure_eq_integral_slice (d : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → E}
    (hg : Integrable g (complexSphereMeasure d)) :
    ∫ ζ, g ζ ∂(complexSphereMeasure d) = ∫ ζ, ((2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (MvPolynomial.circlePhaseSphereHomeomorph d θ ζ)) ∂(complexSphereMeasure d) := by
  have hc := cont_rotSphere d
  have hsmul := hg.smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal (2 * Real.pi))
  have hmap := map_prod_rotSphere d
  have hp : Integrable (fun p : ℝ × CSphere d ↦ g (circlePhaseSphereHomeomorph d p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (complexSphereMeasure d)) :=
    (integrable_map_measure (by rw [hmap]; exact hsmul.aestronglyMeasurable)
      hc.measurable.aemeasurable).mp (by rwa [hmap])
  have hprod : (2 * Real.pi) • ∫ ζ, g ζ ∂(complexSphereMeasure d) =
      ∫ ζ, (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        g (circlePhaseSphereHomeomorph d θ ζ)) ∂(complexSphereMeasure d) := calc
    _ = ∫ ζ, g ζ ∂(ENNReal.ofReal (2 * Real.pi) • complexSphereMeasure d) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    _ = ∫ p, g (circlePhaseSphereHomeomorph d p.1 p.2)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (complexSphereMeasure d)) := by
        rw [← hmap, integral_map hc.measurable.aemeasurable
          (by rw [hmap]; exact hsmul.aestronglyMeasurable)]
    _ = _ := integral_prod_symm _ hp
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [integral_smul, ← hprod, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

private noncomputable def coordPhaseEquiv {d : ℕ} (j₀ : Fin d) (θ : ℝ) :
    CSpace d ≃ₗᵢ[ℝ] CSpace d where
  toFun z := WithLp.toLp 2 (update z.ofLp j₀ (Complex.exp ((θ : ℂ) * Complex.I) * z j₀))
  invFun z := WithLp.toLp 2 (update z.ofLp j₀ (Complex.exp (-((θ : ℂ) * Complex.I)) * z j₀))
  map_add' x y := by ext j; by_cases hj : j = j₀ <;> simp [hj, mul_add]
  map_smul' r x := by
    ext j; by_cases hj : j = j₀ <;> simp [hj, Complex.real_smul, mul_left_comm]
  left_inv z := by ext j; by_cases hj : j = j₀ <;> simp [hj, ← mul_assoc, ← Complex.exp_add]
  right_inv z := by ext j; by_cases hj : j = j₀ <;> simp [hj, ← mul_assoc, ← Complex.exp_add]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j = j₀ <;> simp [hj, Complex.norm_exp_ofReal_mul_I]

private lemma mp_coordPhaseSphere {d : ℕ} (j₀ : Fin d) (θ : ℝ) :
    MeasurePreserving (coordPhaseEquiv j₀ θ).unitSphereIsometryEquiv.toHomeomorph
      (complexSphereMeasure d) (complexSphereMeasure d) := by
  let e := (coordPhaseEquiv j₀ θ).unitSphereIsometryEquiv.toHomeomorph
  have hm := e.continuous.measurable
  have hfn : ⇑e = Subtype.map (coordPhaseEquiv j₀ θ) (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [(coordPhaseEquiv j₀ θ).norm_map, hx]) := by
    ext ζ j; simp [e]
  have hmp : MeasurePreserving e (volume : Measure (CSpace d)).toSphere
      (volume : Measure (CSpace d)).toSphere := ⟨hm, by
    rw [hfn, (coordPhaseEquiv j₀ θ).map_toSphere,
      (coordPhaseEquiv j₀ θ).measurePreserving.map_eq]⟩
  refine ⟨hm, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hm hB, complexSphereMeasure_apply, complexSphereMeasure_apply,
    hmp.measure_preimage hB.nullMeasurableSet]

/-- Mixed monomials $\zeta^\alpha \overline{\zeta}^\beta$ with $\alpha \ne \beta$ are orthogonal
on `∂𝔹^d` with respect to `complexSphereMeasure d`. -/
theorem integral_complexSphereMeasure_monomial_mul_star_eq_zero {d : ℕ} {α β : Fin d → ℕ}
    (hne : α ≠ β) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
      (∏ j : Fin d, (ζ.1 j) ^ (α j)) * (∏ j : Fin d, star (ζ.1 j) ^ (β j))
      ∂(complexSphereMeasure d) = 0 := by
  obtain ⟨j₀, hj₀⟩ := ne_iff.mp hne
  set δ : ℝ := (α j₀ : ℝ) - (β j₀ : ℝ)
  set θ : ℝ := Real.pi / δ
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hj₀)
  let e := (coordPhaseEquiv j₀ θ).unitSphereIsometryEquiv.toHomeomorph
  set F : CSphere d → ℂ := fun ζ ↦ (∏ j, (ζ.1 j) ^ (α j)) * (∏ j, star (ζ.1 j) ^ (β j))
  have hflip (ζ) : F (e ζ) = -F ζ := by
    dsimp only [F]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ((e ζ).1 j ^ α j * star ((e ζ).1 j) ^ β j)) =
        ∏ j ∈ Finset.univ.erase j₀, (ζ.1 j ^ α j * star (ζ.1 j) ^ β j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [e, coordPhaseEquiv, (Finset.mem_erase.mp hj).1]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ α j₀ *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ β j₀ = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        show (α j₀ : ℂ) * ((θ : ℂ) * Complex.I) + (β j₀ : ℂ) * (-((θ : ℂ) * Complex.I)) =
          (Real.pi : ℂ) * Complex.I by
          have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
          dsimp [θ]; push_cast; field_simp [hδc]; dsimp [δ]; push_cast; ring,
        Complex.exp_pi_mul_I]
    have hs :
        star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hhead : (e ζ).1 j₀ ^ α j₀ * star ((e ζ).1 j₀) ^ β j₀ =
        -(ζ.1 j₀ ^ α j₀ * star (ζ.1 j₀) ^ β j₀) := by
      rw [show (e ζ).1 j₀ = Complex.exp ((θ : ℂ) * Complex.I) * ζ.1 j₀ by
          simp [e, coordPhaseEquiv],
        mul_pow, star_mul', hs, mul_pow]
      linear_combination (ζ.1 j₀ ^ α j₀ * star (ζ.1 j₀) ^ β j₀) * hexp
    rw [hrest, hhead, neg_mul]
  exact CharZero.eq_neg_self_iff.mp (((mp_coordPhaseSphere j₀ θ).integral_comp
    e.toMeasurableEquiv.measurableEmbedding F).symm.trans
    ((integral_congr_ae (Eventually.of_forall hflip)).trans (integral_neg F)))

/-- For `NeZero d`, `complexSphereMeasure d` assigns positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureComplexSphereMeasure (d : ℕ) [NeZero d] :
    (complexSphereMeasure d).IsOpenPosMeasure := by
  have := instIsOpenPosMeasureComplexToSphereVolume d
  refine ⟨fun U hU hUne ↦ ?_⟩; rw [complexSphereMeasure_apply]
  refine mul_ne_zero (fun h0 ↦ ?_) (hU.measure_ne_zero _ hUne)
  have huniv : complexSphereMeasure d univ = 1 := measure_univ
  rw [complexSphereMeasure_apply, h0, zero_mul] at huniv; exact zero_ne_one huniv

/-- Every continuous nonnegative real function on `∂𝔹^d` (`NeZero d`) with zero integral is `0`.
-/
theorem eq_zero_of_nonneg_of_integral_complexSphereMeasure_eq_zero {d : ℕ} [NeZero d]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ} (hf : Continuous f)
    (hnn : ∀ ζ, 0 ≤ f ζ) (hint : ∫ ζ, f ζ ∂(complexSphereMeasure d) = 0) : f = 0 :=
  (Continuous.ae_eq_iff_eq _ hf continuous_zero).mp ((integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hnn) (sphere_int (complexSphereMeasure d) hf)).mp hint)

end MeasureTheory
