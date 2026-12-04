module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_3.MeanValue
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Compact Hull Characterization and Compact-Hull Integrability Criteria

This module establishes the compact-space characterization of weakly closed convex and
absolutely convex hulls via Radon measures (Theorem C.4.3.2), the permanence of compactness under
closed convex and closed absolutely convex hulls in quasi-complete locally convex spaces, and the
resulting compact-hull Pettis integrability criteria.

## Main definitions

* `MeasureTheory.posProbFunctionalSet`: the weak-`*` compact convex set of positive normalized
  functionals `Λ ∈ WeakDual ℂ C(X, ℂ)` (`Λ 1 = 1` and `Λ (g.ofReal) ∈ ℝ≥0` for `g ≥ 0`).
* `MeasureTheory.unitBallFunctionalSet`: the weak-`*` compact unit ball in `WeakDual ℂ C(X, ℂ)`,
  corresponding under the Complex Riesz–Markov–Kakutani isometry to `M^{≤1}(X)`.
* `MeasureTheory.weakDualIntegralMap`: the continuous `ℂ`-linear map
  `WeakDual ℂ C(X, ℂ) →L[ℂ] AlgebraicBidualWeak E` sending `Λ ↦ (φ ↦ Λ (φ ∘ f))`.

## Main results

* `MeasureTheory.range_algWeakIntegral_isProbabilityMeasure_eq_closure_convexHull`:
  Theorem C.4.3.2(1), showing that for a continuous map `f : X → E` from a compact Hausdorff space
  `X` into a Hausdorff locally convex complex TVS `E`, the set of algebraic weak integrals over
  regular Borel probability measures equals `closure (convexHull ℝ (evalAlgebraicDual '' range f))`
  and is `σ((E')*, E')`-compact.
* `MeasureTheory.range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull`:
  Theorem C.4.3.2(2), showing that the set of algebraic weak integrals over regular complex Radon
  measures `μ` with `‖μ‖ ≤ 1` equals
  `closedAbsConvexHull ℂ (insert 0 (evalAlgebraicDual '' range f))` (and without `insert 0` when
  `Nonempty X`), and is `σ((E')*, E')`-compact.
* `MeasureTheory.isCompact_closure_convexHull_of_isCompact_quasiComplete` and
  `MeasureTheory.isCompact_closedAbsConvexHull_complex_of_isCompact_quasiComplete`:
  in a quasi-complete locally convex space over `ℂ`, the closed real convex hull and closed
  complex absolutely convex hull of a compact set are compact.
* `MeasureTheory.isPettisIntegrableComplex_of_isCompact_closedAbsConvexHull` and
  `MeasureTheory.isPettisIntegrableComplex_of_isCompact_weakSpace_closure_convexHull`:
  compact-hull Pettis integrability criteria for continuous maps on compact Hausdorff spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder Pointwise

namespace MeasureTheory

/-! ### Weak-`*` Compact Subsets of `WeakDual ℂ C(X, ℂ)` and the Integral Map -/

section ContinuousMapOfReal

variable {X : Type*} [TopologicalSpace X]

/-- Embed a real-valued continuous map `g : C(X, ℝ)` into `C(X, ℂ)` via `Complex.ofReal`. -/
def continuousMapOfReal (g : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩

@[simp, grind =]
theorem continuousMapOfReal_apply (g : C(X, ℝ)) (x : X) :
    continuousMapOfReal g x = (g x : ℂ) := rfl

@[simp]
theorem continuousMapOfReal_one : continuousMapOfReal (1 : C(X, ℝ)) = (1 : C(X, ℂ)) := by
  ext x; simp

@[simp]
theorem continuousMapOfReal_add (g h : C(X, ℝ)) :
    continuousMapOfReal (g + h) = continuousMapOfReal g + continuousMapOfReal h := by
  ext x; simp

@[simp]
theorem continuousMapOfReal_smul (r : ℝ) (g : C(X, ℝ)) :
    continuousMapOfReal (r • g) = (r : ℂ) • continuousMapOfReal g := by
  ext x; simp

end ContinuousMapOfReal

section WeakDualCompactSets

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

variable (X) in
/-- The set of positive normalized continuous linear functionals on `C(X, ℂ)` viewed inside
`WeakDual ℂ C(X, ℂ)`: those `Λ` with `Λ 1 = 1` and `Λ (g : C(X, ℂ))` real and nonnegative for
every nonnegative `g : C(X, ℝ)`. -/
def posProbFunctionalSet : Set (WeakDual ℂ C(X, ℂ)) :=
  {Λ | Λ (1 : C(X, ℂ)) = 1 ∧
    ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) →
      (Λ (continuousMapOfReal g)).im = 0 ∧ 0 ≤ (Λ (continuousMapOfReal g)).re}

variable (X) in
/-- The closed unit ball in `WeakDual ℂ C(X, ℂ)`, corresponding via Complex RMK to `M^{≤1}(X)`. -/
def unitBallFunctionalSet : Set (WeakDual ℂ C(X, ℂ)) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(X, ℂ)) 1

/-- Every positive normalized functional on `C(X, ℂ)` has operator norm at most `1`. -/
theorem norm_le_one_of_mem_posProbFunctionalSet {Λ : WeakDual ℂ C(X, ℂ)}
    (hΛ : Λ ∈ posProbFunctionalSet X) : ‖WeakDual.toStrongDual Λ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  by_cases h0 : Λ f = 0
  · change ‖Λ f‖ ≤ ‖f‖
    rw [h0, norm_zero]
    exact norm_nonneg _
  · let u : ℂ := star (Λ f) / (‖Λ f‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
    let g : C(X, ℂ) := u • f
    have hΛg : Λ g = (‖Λ f‖ : ℂ) := by
      change Λ (u • f) = (‖Λ f‖ : ℂ)
      rw [map_smul, smul_eq_mul]
      have hmul : star (Λ f) * Λ f = ((‖Λ f‖ : ℝ) ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
      have hne : (‖Λ f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      calc u * Λ f = (star (Λ f) * Λ f) / (‖Λ f‖ : ℂ) := by ring
        _ = ((‖Λ f‖ : ℂ) ^ 2) / (‖Λ f‖ : ℂ) := by rw [hmul]
        _ = (‖Λ f‖ : ℂ) := by field_simp [hne]
    let gRe : C(X, ℝ) := ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩
    let gIm : C(X, ℝ) := ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩
    have hg_split : g = continuousMapOfReal gRe + Complex.I • continuousMapOfReal gIm := by
      ext x
      simp [gRe, gIm, mul_comm Complex.I, Complex.re_add_im]
    have hreal_nonneg : ∀ h : C(X, ℝ), (Λ (continuousMapOfReal h)).im = 0 := fun h ↦ by
      let hpos : C(X, ℝ) := ⟨fun x ↦ max (h x) 0, h.continuous.max continuous_const⟩
      let hneg : C(X, ℝ) := ⟨fun x ↦ max (-h x) 0, h.continuous.neg.max continuous_const⟩
      have hdecomp : h = hpos - hneg := by
        ext x
        simp only [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_mk, hpos, hneg]
        rcases le_total 0 (h x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      have hpos_im := (hΛ.2 hpos fun x ↦ le_max_right _ _).1
      have hneg_im := (hΛ.2 hneg fun x ↦ le_max_right _ _).1
      have hsub : continuousMapOfReal h =
          continuousMapOfReal hpos - continuousMapOfReal hneg := by
        ext x
        have hx := congrArg (fun k : C(X, ℝ) ↦ (k x : ℂ)) hdecomp
        simpa using hx
      rw [hsub, map_sub, Complex.sub_im, hpos_im, hneg_im, sub_zero]
    have hΛgRe_eq : (Λ (continuousMapOfReal gRe)).re = ‖Λ f‖ := by
      have h1 := congrArg Complex.re hΛg
      rw [hg_split, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.I_mul,
        Complex.ofReal_re] at h1
      have him_gIm : (Λ (continuousMapOfReal gIm)).im = 0 := hreal_nonneg gIm
      have hsub_eq : (⟨-(Λ (continuousMapOfReal gIm)).im,
          (Λ (continuousMapOfReal gIm)).re⟩ : ℂ).re = 0 := by
        simp [him_gIm]
      linarith [h1, hsub_eq]
    let boundMap : C(X, ℝ) := ⟨fun x ↦ ‖f‖ - gRe x, continuous_const.sub gRe.continuous⟩
    have hbound_nn : ∀ x, 0 ≤ boundMap x := fun x ↦ by
      have h1 : (g x).re ≤ ‖g x‖ := Complex.re_le_norm (g x)
      have h2 : ‖g x‖ = ‖f x‖ := by
        change ‖u * f x‖ = ‖f x‖
        rw [norm_mul, hu_norm, one_mul]
      have h3 : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
      exact sub_nonneg.mpr (h1.trans (h2.le.trans h3))
    have hbound_re : 0 ≤ (Λ (continuousMapOfReal boundMap)).re := (hΛ.2 boundMap hbound_nn).2
    have hbound_eq : continuousMapOfReal boundMap =
        (‖f‖ : ℂ) • (1 : C(X, ℂ)) - continuousMapOfReal gRe := by
      ext x
      simp [boundMap]
    rw [hbound_eq, map_sub, map_smul, hΛ.1, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re, hΛgRe_eq] at hbound_re
    change ‖Λ f‖ ≤ ‖f‖
    linarith

/-- `unitBallFunctionalSet X` is weak-`*` compact by Banach–Alaoglu. -/
theorem isCompact_unitBallFunctionalSet : IsCompact (unitBallFunctionalSet X) :=
  WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(X, ℂ)) 1

/-- `unitBallFunctionalSet X` is absolutely convex over `ℂ`. -/
theorem absConvex_unitBallFunctionalSet : AbsConvex ℂ (unitBallFunctionalSet X) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rintro _ ⟨Λ, hΛ, rfl⟩
    simp only [unitBallFunctionalSet, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hΛ ⊢
    rw [map_smul, norm_smul]
    calc ‖c‖ * ‖WeakDual.toStrongDual Λ‖
        ≤ 1 * 1 := mul_le_mul hc hΛ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro Λ₁ hΛ₁ Λ₂ hΛ₂ a b ha hb hab
    simp only [unitBallFunctionalSet, mem_preimage, Metric.mem_closedBall, dist_zero_right]
      at hΛ₁ hΛ₂ ⊢
    have ha_re : 0 ≤ a.re ∧ 0 = a.im := by simpa [Complex.le_def] using ha
    have hb_re : 0 ≤ b.re ∧ 0 = b.im := by simpa [Complex.le_def] using hb
    have ha_eq : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [← ha_re.2])
    have hb_eq : b = (b.re : ℂ) := Complex.ext (by simp) (by simp [← hb_re.2])
    have hnorm_a : ‖a‖ = a.re := by
      conv_lhs => rw [ha_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg ha_re.1]
    have hnorm_b : ‖b‖ = b.re := by
      conv_lhs => rw [hb_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg hb_re.1]
    rw [map_add, map_smul, map_smul]
    calc ‖a • WeakDual.toStrongDual Λ₁ + b • WeakDual.toStrongDual Λ₂‖
        ≤ ‖a • WeakDual.toStrongDual Λ₁‖ + ‖b • WeakDual.toStrongDual Λ₂‖ := norm_add_le _ _
      _ = ‖a‖ * ‖WeakDual.toStrongDual Λ₁‖ + ‖b‖ * ‖WeakDual.toStrongDual Λ₂‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hΛ₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hΛ₂ (norm_nonneg _))
      _ = a.re + b.re := by rw [hnorm_a, hnorm_b, mul_one, mul_one]
      _ = 1 := by
          have hre := congrArg Complex.re hab
          simpa using hre

omit [CompactSpace X] in
/-- `posProbFunctionalSet X` is weak-`*` closed in `WeakDual ℂ C(X, ℂ)`. -/
theorem isClosed_posProbFunctionalSet : IsClosed (posProbFunctionalSet X) := by
  have heq : posProbFunctionalSet X =
      {Λ : WeakDual ℂ C(X, ℂ) | Λ (1 : C(X, ℂ)) = 1} ∩
      ⋂ (g : C(X, ℝ)) (_ : ∀ x, 0 ≤ g x),
        ({Λ : WeakDual ℂ C(X, ℂ) | (Λ (continuousMapOfReal g)).im = 0} ∩
         {Λ : WeakDual ℂ C(X, ℂ) | 0 ≤ (Λ (continuousMapOfReal g)).re}) := by
    ext Λ
    simp [posProbFunctionalSet]
  rw [heq]
  refine (isClosed_eq (WeakDual.eval_continuous (1 : C(X, ℂ))) continuous_const).inter ?_
  refine isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ ?_
  exact (isClosed_eq (Complex.continuous_im.comp (WeakDual.eval_continuous (continuousMapOfReal g)))
      continuous_const).inter
    (isClosed_le continuous_const
      (Complex.continuous_re.comp (WeakDual.eval_continuous (continuousMapOfReal g))))

/-- `posProbFunctionalSet X` is weak-`*` compact in `WeakDual ℂ C(X, ℂ)`. -/
theorem isCompact_posProbFunctionalSet : IsCompact (posProbFunctionalSet X) :=
  isCompact_unitBallFunctionalSet.of_isClosed_subset isClosed_posProbFunctionalSet fun _ hΛ ↦ by
    simpa [unitBallFunctionalSet] using norm_le_one_of_mem_posProbFunctionalSet hΛ

omit [CompactSpace X] in
/-- `posProbFunctionalSet X` is real-convex. -/
theorem convex_posProbFunctionalSet : Convex ℝ (posProbFunctionalSet X) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ a b ha hb hab
  refine ⟨?_, fun g hg ↦ ?_⟩
  · change (a : ℂ) * Λ₁ 1 + (b : ℂ) * Λ₂ 1 = 1
    rw [hΛ₁.1, hΛ₂.1, mul_one, mul_one]
    exact_mod_cast hab
  · have h1 := hΛ₁.2 g hg
    have h2 := hΛ₂.2 g hg
    change ((a : ℂ) * Λ₁ (continuousMapOfReal g) + (b : ℂ) * Λ₂ (continuousMapOfReal g)).im = 0 ∧
      0 ≤ ((a : ℂ) * Λ₁ (continuousMapOfReal g) + (b : ℂ) * Λ₂ (continuousMapOfReal g)).re
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, h1.1, h2.1,
      mul_zero]
    exact ⟨trivial, add_nonneg (mul_nonneg ha h1.2) (mul_nonneg hb h2.2)⟩

/-- Every element of `posProbFunctionalSet X` on a compact Hausdorff space is represented by a
regular Borel probability measure `ν` on `X`. -/
theorem exists_regular_isProbabilityMeasure_of_mem_posProbFunctionalSet [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {Λ : WeakDual ℂ C(X, ℂ)}
    (hΛ : Λ ∈ posProbFunctionalSet X) :
    ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν), ν.Regular ∧
      ∀ f : C(X, ℂ), Λ f =
        ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
          VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] := by
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ (Λ (continuousMapOfReal g)).re
      map_add' := fun g₁ g₂ ↦ by
        rw [continuousMapOfReal_add, map_add, Complex.add_re]
      map_smul' := fun r g ↦ by
        rw [continuousMapOfReal_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  have hL1 : L 1 = 1 := by
    change (Λ (continuousMapOfReal 1)).re = 1
    rw [continuousMapOfReal_one, hΛ.1, Complex.one_re]
  have hL_pos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ L g := fun g hg ↦ (hΛ.2 g fun x ↦ hg x).2
  obtain ⟨ν, hprob, hreg, hν⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by rw [hL1]; exact zero_lt_one) hL_pos
  have hreal_im : ∀ g : C(X, ℝ), (Λ (continuousMapOfReal g)).im = 0 := fun g ↦ by
    let gpos : C(X, ℝ) := ⟨fun x ↦ max (g x) 0, g.continuous.max continuous_const⟩
    let gneg : C(X, ℝ) := ⟨fun x ↦ max (-g x) 0, g.continuous.neg.max continuous_const⟩
    have hsub : continuousMapOfReal g =
        continuousMapOfReal gpos - continuousMapOfReal gneg := by
      ext x
      simp only [continuousMapOfReal_apply, ContinuousMap.coe_sub, Pi.sub_apply,
        ContinuousMap.coe_mk, gpos, gneg]
      rcases le_total 0 (g x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; simp
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; simp
    rw [hsub, map_sub, Complex.sub_im, (hΛ.2 gpos fun x ↦ le_max_right _ _).1,
      (hΛ.2 gneg fun x ↦ le_max_right _ _).1, sub_zero]
  have hofReal : ∀ g : C(X, ℝ),
      ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
      (∫ x, g x ∂ν : ℝ) := fun g ↦ by
    have hg_v :
        (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).Integrable (fun x ↦ g x) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
        Measure.variation_toSignedMeasure]
      exact g.integrable ν
    have hre := VectorMeasure.re_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := fun x ↦ g x) hg_v
    have him := VectorMeasure.im_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := fun x ↦ g x) hg_v
    refine Complex.ext ?_ ?_
    · simpa [VectorMeasure.integral_mul_toSignedMeasure] using hre
    · simpa using him
  refine ⟨ν, hprob, hreg, fun f ↦ ?_⟩
  let fRe : C(X, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(X, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hf_eq : f = continuousMapOfReal fRe + Complex.I • continuousMapOfReal fIm := by
    ext x
    simp [fRe, fIm, mul_comm Complex.I, Complex.re_add_im]
  have hΛ_ofReal : ∀ g : C(X, ℝ), Λ (continuousMapOfReal g) = (∫ x, g x ∂ν : ℝ) := fun g ↦ by
    refine Complex.ext ?_ ?_
    · have := hν g
      rw [hL1, div_one] at this
      simpa [L] using this.symm
    · simpa using hreal_im g
  have hre_int_v :
      (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
        (fun x ↦ (fRe x : ℂ)) := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
      Measure.variation_toSignedMeasure]
    exact (fRe.integrable ν).ofReal
  have him_int_v :
      (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
        (fun x ↦ Complex.I * (fIm x : ℂ)) := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
      Measure.variation_toSignedMeasure]
    exact (fIm.integrable ν).ofReal.const_mul Complex.I
  conv_lhs => rw [hf_eq]
  rw [map_add, map_smul, smul_eq_mul, hΛ_ofReal fRe, hΛ_ofReal fIm]
  have hf_fun : (fun x ↦ f x) = (fun x ↦ (fRe x : ℂ)) + (fun x ↦ Complex.I * (fIm x : ℂ)) := by
    ext x
    simp [fRe, fIm, mul_comm Complex.I, Complex.re_add_im]
  conv_rhs => rw [hf_fun]
  rw [VectorMeasure.integral_add hre_int_v him_int_v,
    VectorMeasure.integral_const_mul _ Complex.I (fun x ↦ (fIm x : ℂ)),
    hofReal fRe, hofReal fIm]

/-- Conversely, every Borel probability measure `ν` on a compact space `X` defines an element of
`posProbFunctionalSet X`. -/
theorem toWeakDual_probabilityMeasure_mem_posProbFunctionalSet [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    StrongDual.toWeakDual
        ((VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).integralContinuousMap) ∈
      posProbFunctionalSet X := by
  have hofReal : ∀ g : C(X, ℝ),
      ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
      (∫ x, g x ∂ν : ℝ) := fun g ↦ by
    have hg_v :
        (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).Integrable (fun x ↦ g x) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
        Measure.variation_toSignedMeasure]
      exact g.integrable ν
    have hre := VectorMeasure.re_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := fun x ↦ g x) hg_v
    have him := VectorMeasure.im_integral_ofReal
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (𝕜 := ℂ) (f := fun x ↦ g x) hg_v
    refine Complex.ext ?_ ?_
    · simpa [VectorMeasure.integral_mul_toSignedMeasure] using hre
    · simpa using him
  refine ⟨?_, fun g hg ↦ ?_⟩
  · have h1 := VectorMeasure.integralContinuousMap_apply
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X)) (1 : C(X, ℂ))
    change (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
      ComplexMeasure X).integralContinuousMap 1 = 1
    rw [h1]
    have hfun : (fun x : X ↦ ((1 : C(X, ℂ)) x)) = (fun x ↦ ((1 : C(X, ℝ)) x : ℂ)) := by
      ext x; simp
    rw [hfun, hofReal 1]
    simp
  · have h1 := VectorMeasure.integralContinuousMap_apply
      (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
      (continuousMapOfReal g)
    change ((VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
        ComplexMeasure X).integralContinuousMap (continuousMapOfReal g)).im = 0 ∧
      0 ≤ ((VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
        ComplexMeasure X).integralContinuousMap (continuousMapOfReal g)).re
    rw [h1]
    have hfun : (fun x : X ↦ (continuousMapOfReal g) x) = (fun x ↦ (g x : ℂ)) := rfl
    rw [hfun, hofReal g]
    exact ⟨by simp, by simpa using integral_nonneg hg⟩

omit [CompactSpace X] in
/-- Evaluation at a point `x : X` lies in `posProbFunctionalSet X`. -/
theorem evalCLM_mem_posProbFunctionalSet (x : X) :
    StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x) ∈ posProbFunctionalSet X := by
  refine ⟨rfl, fun g hg ↦ ?_⟩
  change ((g x : ℂ)).im = 0 ∧ 0 ≤ ((g x : ℂ)).re
  exact ⟨Complex.ofReal_im _, by simpa using hg x⟩

/-- Evaluation at a point `x : X` lies in `unitBallFunctionalSet X`. -/
theorem evalCLM_mem_unitBallFunctionalSet (x : X) :
    StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x) ∈ unitBallFunctionalSet X := by
  simp only [unitBallFunctionalSet, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa [one_mul] using f.norm_coe_le_norm x

/-- Compose a continuous linear functional `φ : StrongDual ℂ E` with a continuous map
`f : C(X, E)` to obtain an element of `C(X, ℂ)`. -/
def dualCompContinuousMap {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (φ : StrongDual ℂ E) (f : C(X, E)) : C(X, ℂ) :=
  ⟨fun x ↦ φ (f x), φ.continuous.comp f.continuous⟩

omit [CompactSpace X] in
@[simp, grind =]
theorem dualCompContinuousMap_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (φ : StrongDual ℂ E) (f : C(X, E)) (x : X) :
    dualCompContinuousMap φ f x = φ (f x) := rfl

/-- For a continuous map `f : X → E` from a compact space `X` into a complex TVS `E`, the
continuous `ℂ`-linear map `WeakDual ℂ C(X, ℂ) →L[ℂ] AlgebraicBidualWeak E` sending
`Λ ↦ (φ ↦ Λ (φ ∘ f))`. -/
def weakDualIntegralMap {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f : C(X, E)) : WeakDual ℂ C(X, ℂ) →L[ℂ] AlgebraicBidualWeak E where
  toFun Λ := toAlgebraicBidualWeak
    { toFun := fun φ ↦ Λ (dualCompContinuousMap φ f)
      map_add' := fun φ₁ φ₂ ↦ by
        have h : dualCompContinuousMap (φ₁ + φ₂) f =
            dualCompContinuousMap φ₁ f + dualCompContinuousMap φ₂ f := by ext x; rfl
        change Λ (dualCompContinuousMap (φ₁ + φ₂) f) = _
        rw [h, map_add]
      map_smul' := fun c φ ↦ by
        have h : dualCompContinuousMap (c • φ) f = c • dualCompContinuousMap φ f := by ext x; rfl
        change Λ (dualCompContinuousMap (c • φ) f) = _
        rw [h, map_smul]
        rfl }
  map_add' Λ₁ Λ₂ := algebraicBidualWeak_ext fun _ ↦ rfl
  map_smul' c Λ := algebraicBidualWeak_ext fun _ ↦ rfl
  cont := WeakBilin.continuous_of_continuous_eval (algebraicBidualPairing E) fun φ ↦
    WeakDual.eval_continuous (dualCompContinuousMap φ f)

omit [CompactSpace X] in
@[simp, grind =]
theorem algebraicBidualEval_weakDualIntegralMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (f : C(X, E)) (Λ : WeakDual ℂ C(X, ℂ)) (φ : StrongDual ℂ E) :
    algebraicBidualEval (weakDualIntegralMap f Λ) φ = Λ (dualCompContinuousMap φ f) := rfl

omit [CompactSpace X] in
@[simp, grind =]
theorem weakDualIntegralMap_evalCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f : C(X, E)) (x : X) :
    weakDualIntegralMap f (StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x)) =
      evalAlgebraicDual (f x) :=
  algebraicBidualWeak_ext fun _ ↦ rfl

/-- Compatibility of `weakDualIntegralMap` with `algWeakIntegral` for regular complex Radon
measures. -/
theorem weakDualIntegralMap_toDualLinearIsometryEquiv [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f : C(X, E)) (μ : VectorMeasure.regularSubmodule X ℂ) :
    weakDualIntegralMap f (StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ)) =
      algWeakIntegral f (μ : ComplexMeasure X)
        (isWeaklyIntegrableComplex_of_continuous f.continuous _) :=
  algebraicBidualWeak_ext fun φ ↦
    ComplexRadon.toDualLinearIsometryEquiv_apply μ (dualCompContinuousMap φ f)

end WeakDualCompactSets

/-! ### Theorem C.4.3.2: Weakly Closed Convex and Absolutely Convex Hulls via Radon Measures -/

section TheoremC_4_3_2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- **Theorem C.4.3.2(1)** (Weakly closed convex hull via probability Radon measures):
for a continuous map `f : X → E` from a compact Hausdorff space `X` into a complex TVS `E`,
the set of algebraic weak integrals `∫ f dν` as `ν` ranges over regular Borel probability measures
on `X` coincides with `closure (convexHull ℝ (evalAlgebraicDual '' range f))` inside
`AlgebraicBidualWeak E`. -/
theorem range_algWeakIntegral_isProbabilityMeasure_eq_closure_convexHull (f : C(X, E)) :
    {u : AlgebraicBidualWeak E |
      ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular),
        u = algWeakIntegral f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure)
          (isWeaklyIntegrableComplex_of_continuous f.continuous _)} =
    closure (convexHull ℝ (evalAlgebraicDual '' Set.range f)) := by
  have himg_eq :
      weakDualIntegralMap f '' posProbFunctionalSet X =
        {u : AlgebraicBidualWeak E |
          ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular),
            u = algWeakIntegral f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure)
              (isWeaklyIntegrableComplex_of_continuous f.continuous _)} := by
    ext u
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      obtain ⟨ν, hprob, hreg, hν⟩ :=
        exists_regular_isProbabilityMeasure_of_mem_posProbFunctionalSet hΛ
      exact ⟨ν, hprob, hreg, algebraicBidualWeak_ext fun φ ↦ hν (dualCompContinuousMap φ f)⟩
    · rintro ⟨ν, hprob, _, rfl⟩
      refine ⟨StrongDual.toWeakDual
        ((VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).integralContinuousMap),
        toWeakDual_probabilityMeasure_mem_posProbFunctionalSet ν, ?_⟩
      exact algebraicBidualWeak_ext fun φ ↦
        VectorMeasure.integralContinuousMap_apply
          (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
          (dualCompContinuousMap φ f)
  rw [← himg_eq]
  refine Subset.antisymm ?_ ?_
  · rw [himg_eq]
    rintro _ ⟨ν, hprob, _, rfl⟩
    exact algWeakIntegral_mem_closure_convexHull_of_isProbabilityMeasure ν
      (isWeaklyIntegrableComplex_of_continuous f.continuous _)
  · have hcompact : IsCompact (weakDualIntegralMap f '' posProbFunctionalSet X) :=
      isCompact_posProbFunctionalSet.image (weakDualIntegralMap f).continuous
    have hclosed : IsClosed (weakDualIntegralMap f '' posProbFunctionalSet X) :=
      hcompact.isClosed
    have hconv : Convex ℝ (weakDualIntegralMap f '' posProbFunctionalSet X) :=
      convex_posProbFunctionalSet.linear_image
        ((weakDualIntegralMap f).toLinearMap.restrictScalars ℝ)
    refine closure_minimal (convexHull_min ?_ hconv) hclosed
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x),
      evalCLM_mem_posProbFunctionalSet x, weakDualIntegralMap_evalCLM f x⟩

/-- **Theorem C.4.3.2(1)** (Compactness): for continuous `f : X → E` on compact Hausdorff `X`,
`closure (convexHull ℝ (evalAlgebraicDual '' range f))` is `σ((E')*, E')`-compact. -/
theorem isCompact_closure_convexHull_evalAlgebraicDual_range (f : C(X, E)) :
    IsCompact (closure (convexHull ℝ (evalAlgebraicDual '' Set.range f))) := by
  have himg_eq :
      weakDualIntegralMap f '' posProbFunctionalSet X =
        closure (convexHull ℝ (evalAlgebraicDual '' Set.range f)) := by
    rw [← range_algWeakIntegral_isProbabilityMeasure_eq_closure_convexHull f]
    ext u
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      obtain ⟨ν, hprob, hreg, hν⟩ :=
        exists_regular_isProbabilityMeasure_of_mem_posProbFunctionalSet hΛ
      exact ⟨ν, hprob, hreg, algebraicBidualWeak_ext fun φ ↦ hν (dualCompContinuousMap φ f)⟩
    · rintro ⟨ν, hprob, _, rfl⟩
      exact ⟨StrongDual.toWeakDual
        ((VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
          ComplexMeasure X).integralContinuousMap),
        toWeakDual_probabilityMeasure_mem_posProbFunctionalSet ν,
        algebraicBidualWeak_ext fun φ ↦
          VectorMeasure.integralContinuousMap_apply
            (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
            (dualCompContinuousMap φ f)⟩
  rw [← himg_eq]
  exact isCompact_posProbFunctionalSet.image (weakDualIntegralMap f).continuous

/-- **Theorem C.4.3.2(2)** (Weakly closed absolutely convex hull via `M^{≤1}(X)`):
for a continuous map `f : X → E` from a compact Hausdorff space `X` into a complex TVS `E`,
the set of algebraic weak integrals `∫ f dμ` over regular complex Radon measures `μ` with
`‖μ‖ ≤ 1` coincides with `closedAbsConvexHull ℂ (insert 0 (evalAlgebraicDual '' range f))`. -/
theorem range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull (f : C(X, E)) :
    {u : AlgebraicBidualWeak E |
      ∃ μ : VectorMeasure.regularSubmodule X ℂ, ‖μ‖ ≤ 1 ∧
        u = algWeakIntegral f (μ : ComplexMeasure X)
          (isWeaklyIntegrableComplex_of_continuous f.continuous _)} =
    closedAbsConvexHull ℂ
      (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f)) := by
  have himg_eq :
      weakDualIntegralMap f '' unitBallFunctionalSet X =
        {u : AlgebraicBidualWeak E |
          ∃ μ : VectorMeasure.regularSubmodule X ℂ, ‖μ‖ ≤ 1 ∧
            u = algWeakIntegral f (μ : ComplexMeasure X)
              (isWeaklyIntegrableComplex_of_continuous f.continuous _)} := by
    ext u
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      let μ := (ComplexRadon.toDualLinearIsometryEquiv (X := X)).symm (WeakDual.toStrongDual Λ)
      have hμ_norm : ‖μ‖ ≤ 1 := by
        simpa [μ, unitBallFunctionalSet] using hΛ
      refine ⟨μ, hμ_norm, ?_⟩
      rw [← weakDualIntegralMap_toDualLinearIsometryEquiv f μ]
      have hsymm : StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ) = Λ := by
        simp [μ]
      rw [hsymm]
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ), ?_,
        weakDualIntegralMap_toDualLinearIsometryEquiv f μ⟩
      simpa [unitBallFunctionalSet] using hμ
  rw [← himg_eq]
  refine Subset.antisymm ?_ ?_
  · rw [himg_eq]
    rintro _ ⟨μ, hμ, rfl⟩
    have hmem := algWeakIntegral_mem_smul_closedAbsConvexHull
      (isWeaklyIntegrableComplex_of_continuous f.continuous (μ : ComplexMeasure X))
    rcases hmem with ⟨v, hv, heq⟩
    have hnorm_le : ‖((μ : ComplexMeasure X).variation.real Set.univ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      exact hμ
    rw [← heq]
    have hsmul : ((μ : ComplexMeasure X).variation.real Set.univ : ℂ) • v =
        (fun x : AlgebraicBidualWeak E ↦
          (μ : ComplexMeasure X).variation.real Set.univ • x) v := rfl
    rw [← hsmul]
    exact absConvex_convexClosedHull.1 _ hnorm_le ⟨v, hv, rfl⟩
  · have hcompact : IsCompact (weakDualIntegralMap f '' unitBallFunctionalSet X) :=
      isCompact_unitBallFunctionalSet.image (weakDualIntegralMap f).continuous
    have hclosed : IsClosed (weakDualIntegralMap f '' unitBallFunctionalSet X) :=
      hcompact.isClosed
    have habs : AbsConvex ℂ (weakDualIntegralMap f '' unitBallFunctionalSet X) := by
      refine ⟨?_, ?_⟩
      · intro c hc
        rintro _ ⟨_, ⟨Λ, hΛ, rfl⟩, rfl⟩
        exact ⟨c • Λ, absConvex_unitBallFunctionalSet.1 c hc ⟨Λ, hΛ, rfl⟩, map_smul _ _ _⟩
      · exact absConvex_unitBallFunctionalSet.2.linear_image (weakDualIntegralMap f).toLinearMap
    refine closedAbsConvexHull_min ?_ habs hclosed
    refine insert_subset ?_ ?_
    · exact ⟨0, by simp [unitBallFunctionalSet], map_zero _⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x),
        evalCLM_mem_unitBallFunctionalSet x, weakDualIntegralMap_evalCLM f x⟩

/-- **Theorem C.4.3.2(2)** when `X` is nonempty: `insert 0` can be dropped. -/
theorem range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull_of_nonempty [Nonempty X]
    (f : C(X, E)) :
    {u : AlgebraicBidualWeak E |
      ∃ μ : VectorMeasure.regularSubmodule X ℂ, ‖μ‖ ≤ 1 ∧
        u = algWeakIntegral f (μ : ComplexMeasure X)
          (isWeaklyIntegrableComplex_of_continuous f.continuous _)} =
    closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) := by
  have hne : (evalAlgebraicDual '' Set.range f).Nonempty := (Set.range_nonempty f).image _
  have hzero : (0 : AlgebraicBidualWeak E) ∈
      closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) :=
    absConvex_convexClosedHull.1.zero_mem (hne.mono subset_closedAbsConvexHull)
  have heq :
      closedAbsConvexHull ℂ
          (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f)) =
        closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) :=
    (closedAbsConvexHull_min (insert_subset hzero subset_closedAbsConvexHull)
      absConvex_convexClosedHull isClosed_closedAbsConvexHull).antisymm
      ((closedAbsConvexHull ℂ).monotone (subset_insert _ _))
  rw [range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull f, heq]

/-- **Theorem C.4.3.2(2)** (Compactness): `closedAbsConvexHull ℂ (insert 0 (ι_E '' range f))` is
`σ((E')*, E')`-compact for continuous `f : X → E` on compact Hausdorff `X`. -/
theorem isCompact_closedAbsConvexHull_evalAlgebraicDual_range (f : C(X, E)) :
    IsCompact (closedAbsConvexHull ℂ
      (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f))) := by
  rw [← range_algWeakIntegral_norm_le_one_eq_closedAbsConvexHull f]
  have himg_eq :
      weakDualIntegralMap f '' unitBallFunctionalSet X =
        {u : AlgebraicBidualWeak E |
          ∃ μ : VectorMeasure.regularSubmodule X ℂ, ‖μ‖ ≤ 1 ∧
            u = algWeakIntegral f (μ : ComplexMeasure X)
              (isWeaklyIntegrableComplex_of_continuous f.continuous _)} := by
    ext u
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      let μ := (ComplexRadon.toDualLinearIsometryEquiv (X := X)).symm (WeakDual.toStrongDual Λ)
      refine ⟨μ, by simpa [μ, unitBallFunctionalSet] using hΛ, ?_⟩
      rw [← weakDualIntegralMap_toDualLinearIsometryEquiv f μ]
      have hsymm : StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ) = Λ := by
        simp [μ]
      rw [hsymm]
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ),
        by simpa [unitBallFunctionalSet] using hμ,
        weakDualIntegralMap_toDualLinearIsometryEquiv f μ⟩
  rw [← himg_eq]
  exact isCompact_unitBallFunctionalSet.image (weakDualIntegralMap f).continuous

end TheoremC_4_3_2

/-! ### Compact Hulls in Quasi-Complete Spaces and Compact-Hull Integrability Criteria -/

section CompactHullQuasiComplete

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The image of a `WeakSpace ℂ E`-compact set `K` under `evalAlgebraicDual` is compact in
`AlgebraicBidualWeak E`, and therefore closed in `AlgebraicBidualWeak E`. -/
theorem isClosed_image_evalAlgebraicDual_of_isCompact_weakSpace [TopologicalSpace E]
    {K : Set E} (hK : IsCompact ((toWeakSpaceCLM ℂ E) '' K)) :
    IsClosed (evalAlgebraicDual '' K) := by
  let j : WeakSpace ℂ E → AlgebraicBidualWeak E :=
    fun x ↦ evalAlgebraicDual ((toWeakSpace ℂ E).symm x)
  have hj_cont : Continuous j :=
    WeakBilin.continuous_of_continuous_eval (algebraicBidualPairing E) fun φ ↦
      WeakBilin.eval_continuous (topDualPairing ℂ E).flip φ
  have himg : evalAlgebraicDual '' K = j '' ((toWeakSpaceCLM ℂ E) '' K) := by
    ext u
    simp [j, Set.image_image]
  rw [himg]
  exact (hK.image hj_cont).isClosed

variable [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- In a quasi-complete locally convex space over `ℂ`, the closed real convex hull of a compact
subset `K ⊆ E` is compact. -/
theorem isCompact_closure_convexHull_of_isCompact_quasiComplete
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [QuasiCompleteSpace ℂ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (closure (convexHull ℝ K)) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  exact isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ) hK.totallyBounded.convexHull

/-- In a quasi-complete locally convex space over `ℂ`, the closed complex absolutely convex hull
of a compact subset `K ⊆ E` is compact. -/
theorem isCompact_closedAbsConvexHull_complex_of_isCompact_quasiComplete
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [QuasiCompleteSpace ℂ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (closedAbsConvexHull ℂ K) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have hbal_eq : balancedHull ℂ K =
      (fun p : ℂ × E ↦ p.1 • p.2) '' (Metric.closedBall (0 : ℂ) 1 ×ˢ K) := by
    ext x
    simp only [mem_balancedHull_iff, mem_image, mem_prod, Metric.mem_closedBall, dist_zero_right,
      Prod.exists, mem_smul_set]
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨r, y, ⟨hr, hy⟩, rfl⟩
    · rintro ⟨r, y, ⟨hr, hy⟩, rfl⟩
      exact ⟨r, hr, y, hy, rfl⟩
  have hbal_compact : IsCompact (balancedHull ℂ K) := by
    rw [hbal_eq]
    exact ((isCompact_closedBall (0 : ℂ) 1).prod hK).image continuous_smul
  have habs_eq : absConvexHull ℂ K = convexHull ℝ (balancedHull ℂ K) := by
    rw [absConvexHull_eq_convexHull_balancedHull]
    refine Subset.antisymm ?_ ?_
    · exact convexHull_min (subset_convexHull ℝ _)
        (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ (balancedHull ℂ K)))
    · exact convexHull_min (subset_convexHull ℂ _)
        (convex_RCLike_iff_convex_real.mp (convex_convexHull ℂ (balancedHull ℂ K)))
  rw [closedAbsConvexHull_eq_closure_absConvexHull, habs_eq]
  exact isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ)
    hbal_compact.totallyBounded.convexHull

/-- **Compact-hull Pettis integrability criterion (weakly compact absolutely convex hull)**:
if `E` is a Hausdorff locally convex complex TVS, `f : X → E` is weakly `μ`-integrable against a
complex measure `μ`, and `K := closedAbsConvexHull ℂ (insert 0 (range f))` is weakly compact in `E`
(in particular if `K` is compact in `E`), then `f` is Pettis `μ`-integrable and
`pettisIntegralComplex f μ ∈ |μ|(X) • K`. -/
theorem isPettisIntegrableComplex_of_isCompact_weakSpace_closedAbsConvexHull
    {X : Type*} [MeasurableSpace X] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : X → E} {μ : ComplexMeasure X} (hf : IsWeaklyIntegrableComplex f μ)
    (hK : IsCompact ((toWeakSpaceCLM ℂ E) ''
      closedAbsConvexHull ℂ (insert (0 : E) (Set.range f)))) :
    IsPettisIntegrableComplex f μ ∧
      pettisIntegralComplex f μ ∈
        (μ.variation.real Set.univ) • closedAbsConvexHull ℂ (insert (0 : E) (Set.range f)) := by
  let K : Set E := closedAbsConvexHull ℂ (insert (0 : E) (Set.range f))
  have hK_abs : AbsConvex ℂ K := absConvex_convexClosedHull
  have himg_closed : IsClosed (evalAlgebraicDual '' K) :=
    isClosed_image_evalAlgebraicDual_of_isCompact_weakSpace hK
  have himg_abs : AbsConvex ℂ (evalAlgebraicDual '' K) := by
    refine ⟨?_, hK_abs.2.linear_image (evalAlgebraicDual (E := E))⟩
    intro c hc
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, hK_abs.1 c hc ⟨x, hx, rfl⟩, map_smul _ _ _⟩
  have hsub : closedAbsConvexHull ℂ
      (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f)) ⊆
      evalAlgebraicDual '' K := by
    refine closedAbsConvexHull_min ?_ himg_abs himg_closed
    refine insert_subset ⟨0, subset_closedAbsConvexHull (mem_insert _ _), map_zero _⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, subset_closedAbsConvexHull (mem_insert_of_mem _ hy), rfl⟩
  have hmv := algWeakIntegral_mem_smul_closedAbsConvexHull hf
  rcases hmv with ⟨u, hu, heq⟩
  obtain ⟨e, heK, rfl⟩ := hsub hu
  have heval_smul :
      evalAlgebraicDual ((μ.variation.real Set.univ) • e) =
        (μ.variation.real Set.univ) • evalAlgebraicDual e :=
    algebraicBidualWeak_ext fun φ ↦ by
      rw [algebraicBidualEval_evalAlgebraicDual, algebraicBidualEval_real_smul,
        algebraicBidualEval_evalAlgebraicDual, φ.map_smul_of_tower, Complex.real_smul]
  have hpettis : IsPettisIntegrableComplex f μ := by
    refine ⟨hf, (μ.variation.real Set.univ) • e, ?_⟩
    rw [heval_smul]
    exact heq
  refine ⟨hpettis, ?_⟩
  have heq_e : pettisIntegralComplex f μ = (μ.variation.real Set.univ) • e := by
    apply injective_evalAlgebraicDual
    rw [evalAlgebraicDual_pettisIntegralComplex hpettis, heval_smul]
    exact heq.symm
  rw [heq_e]
  exact ⟨e, heK, rfl⟩

/-- **Compact-hull Pettis integrability criterion (compact closed absolutely convex hull)**:
if `closedAbsConvexHull ℂ (insert 0 (range f))` is compact in `E` and `f` is weakly `μ`-integrable,
then `f` is Pettis `μ`-integrable and its integral lies in
`|μ|(X) • closedAbsConvexHull ℂ (insert 0 (range f))`. -/
theorem isPettisIntegrableComplex_of_isCompact_closedAbsConvexHull
    {X : Type*} [MeasurableSpace X] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : X → E} {μ : ComplexMeasure X} (hf : IsWeaklyIntegrableComplex f μ)
    (hK : IsCompact (closedAbsConvexHull ℂ (insert (0 : E) (Set.range f)))) :
    IsPettisIntegrableComplex f μ ∧
      pettisIntegralComplex f μ ∈
        (μ.variation.real Set.univ) • closedAbsConvexHull ℂ (insert (0 : E) (Set.range f)) :=
  isPettisIntegrableComplex_of_isCompact_weakSpace_closedAbsConvexHull hf
    (hK.image (toWeakSpaceCLM ℂ E).continuous)

/-- **Compact-hull Pettis integrability criterion (probability measure & compact convex hull)**:
if `ν` is a Borel probability measure, `f` is weakly `ν`-integrable, and
`closure (convexHull ℝ (range f))` is weakly compact in `E`, then `f` is Pettis `ν`-integrable
and `pettisIntegralComplex f μ_ν ∈ closure (convexHull ℝ (range f))`. -/
theorem isPettisIntegrableComplex_of_isCompact_weakSpace_closure_convexHull
    {X : Type*} [MeasurableSpace X] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : X → E} (ν : Measure X) [IsProbabilityMeasure ν]
    (hf : IsWeaklyIntegrableComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure))
    (hK : IsCompact ((toWeakSpaceCLM ℂ E) '' closure (convexHull ℝ (Set.range f)))) :
    IsPettisIntegrableComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) ∧
      pettisIntegralComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) ∈
        closure (convexHull ℝ (Set.range f)) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let K : Set E := closure (convexHull ℝ (Set.range f))
  have himg_closed : IsClosed (evalAlgebraicDual '' K) :=
    isClosed_image_evalAlgebraicDual_of_isCompact_weakSpace hK
  have himg_conv : Convex ℝ (evalAlgebraicDual '' K) :=
    (convex_convexHull ℝ (Set.range f)).closure.linear_image
      ((evalAlgebraicDual (E := E)).restrictScalars ℝ)
  have hsub : closure (convexHull ℝ (evalAlgebraicDual '' Set.range f)) ⊆
      evalAlgebraicDual '' K := by
    refine closure_minimal (convexHull_min ?_ himg_conv) himg_closed
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, subset_closure (subset_convexHull ℝ _ hy), rfl⟩
  obtain ⟨e, heK, he_eq⟩ :=
    hsub (algWeakIntegral_mem_closure_convexHull_of_isProbabilityMeasure ν hf)
  have hpettis :
      IsPettisIntegrableComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) :=
    ⟨hf, e, he_eq⟩
  refine ⟨hpettis, ?_⟩
  have heq_e :
      pettisIntegralComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) = e := by
    apply injective_evalAlgebraicDual
    rw [evalAlgebraicDual_pettisIntegralComplex hpettis, ← he_eq]
  rw [heq_e]
  exact heK

/-- **Compact-domain Pettis integrability in quasi-complete LCS** (Theorem C.4.3.5, compact case):
every continuous map `f : X → E` from a compact space `X` into a quasi-complete Hausdorff locally
convex complex TVS `E` is Pettis `μ`-integrable for every finite complex Borel measure `μ`. -/
theorem isPettisIntegrableComplex_of_continuous_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T1Space E] [QuasiCompleteSpace ℂ E]
    {f : X → E} (hf : Continuous f) (μ : ComplexMeasure X) :
    IsPettisIntegrableComplex f μ := by
  have hK : IsCompact (insert (0 : E) (Set.range f)) :=
    (isCompact_range hf).insert 0
  have hK_cch : IsCompact (closedAbsConvexHull ℂ (insert (0 : E) (Set.range f))) :=
    isCompact_closedAbsConvexHull_complex_of_isCompact_quasiComplete hK
  exact (isPettisIntegrableComplex_of_isCompact_closedAbsConvexHull
    (isWeaklyIntegrableComplex_of_continuous hf μ) hK_cch).1

end CompactHullQuasiComplete

end MeasureTheory
