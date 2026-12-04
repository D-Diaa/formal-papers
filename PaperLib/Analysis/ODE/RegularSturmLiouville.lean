/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regular Mixed-Endpoint Sturm–Liouville Eigenvalue Problems and Liouville–Prüfer Asymptotics

Carathéodory and classical formulation, Prüfer shooting, and Atkinson–Mingarelli Weyl phase
asymptotics on `[a, b]` (`a < b`, with `[0, 1]` benchmarks) for `-λ y''(t) = w(t) y(t)` on `(a, b)`
with `y'(a) = 0` and `y(b) = 0`, where `w ∈ L¹([a, b])` satisfies `0 < w(t)` on `(a, b)` (Zettl,
*Sturm–Liouville Theory*, AMS 2005, Chapter 4, Theorems 4.3.1 & 4.6.2):

1. **Solution predicates, regularity bridge, and Green's identities**:
   `ODE.IsCaratheodorySLMixedSol` and `ODE.IsClassicalSLMixedSol`, equivalence when `w` is
   continuous on `(a, b)`, integration by parts, orthogonality at distinct spectral parameters,
   positivity of `∫ y² w`, and exclusion of nontrivial solutions for `λ ≤ 0`.
2. **Carathéodory Prüfer shooting, linear Cauchy reconstruction, and monotonicity**:
   `ODE.slMixedPruferPhase`, `ODE.slMixedPruferAmp`, `ODE.slShootingSol`, and
   `ODE.slShootingDeriv`, global
   well-posedness, endpoint continuity in `μ`, linear Cauchy uniqueness and `cos θ_{λ⁻¹}(b) = 0`
   characterization, and strict spatial and spectral monotonicity.
3. **Angle-rescaling diffeomorphisms, Weyl phase asymptotics, and `[0, 1]` benchmarks**:
   smooth quarter-period-preserving angle rescaling, `θ_μ(b) / √μ → ∫_a^b √(w(t)) dt` for
   nonnegative `L¹` weights, closed-form unit-weight phase `θ_1(t) = t` and Weyl limit on `[0, 1]`,
   and nonexistence of nontrivial `C²` mixed-endpoint solutions on `[0, 1]` for `λ ≤ 0`.

## Main declarations

* `ODE.IsCaratheodorySLMixedSol`, `ODE.IsClassicalSLMixedSol`,
  `ODE.isCaratheodorySLMixedSol_iff_isClassicalSLMixedSol`, `ODE.integral_sq_mul_weight_pos`,
  `ODE.integral_derivWithin_mul_eq_inv_mul_integral_weight`,
  `ODE.integral_mul_weight_eq_zero_of_ne`, `ODE.integral_derivWithin_mul_eq_zero_of_ne`,
  `ODE.eqOn_zero_of_nonpos_slMixed`.
* `ODE.slMixedPruferPhaseRHS`, `ODE.slMixedPruferPhase`,
  `ODE.continuous_slMixedPruferPhase_endpoint`,
  `ODE.slMixedPruferAmp`, `ODE.slShootingSol`, `ODE.slShootingDeriv`, `ODE.slShooting_ac_and_deriv`,
  `ODE.eq_mul_slShootingSol_of_isCaratheodorySLMixedSol`,
  `ODE.isCaratheodorySLMixedSol_slShootingSol`,
  `ODE.exists_nontrivial_isCaratheodorySLMixedSol_iff_cos_eq_zero`,
  `ODE.strictMonoOn_slMixedPruferPhase`, `ODE.strictMonoOn_slMixedPruferPhase_endpoint`.
* `ODE.integrableOn_sqrt_of_integrableOn`, `ODE.tendsto_slMixedPruferPhase_div_sqrt_atTop`,
  `ODE.slMixedPruferPhase_const_one_unit`,
  `ODE.tendsto_slMixedPruferPhase_const_one_div_sqrt_atTop`,
  `ODE.not_exists_nontrivial_contDiffOn_slMixed_of_nonpos`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace ODE

section Helpers

private lemma integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_of_integrableOn_sub {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

private lemma hasDerivWithinAt_Icc_of_eq_add_integral {y y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy' : ContinuousOn y' (Icc a b))
    (heq : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s) :
    ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t := by
  let f : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict y')
  have hf_cont : Continuous f := hy'.domRestrict.Icc_extend'
  intro t ht
  have hd : HasDerivAt (fun u ↦ y a + ∫ s in a..u, f s) (f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable a t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add (y a)
  have hf_eq : ∀ u ∈ Icc a b, y u = y a + (∫ s in a..u, f s) := fun u hu ↦ by
    rw [heq u hu]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu.1] at hs
    exact (IccExtend_of_mem hab ((Icc a b).domRestrict y') ⟨hs.1, hs.2.trans hu.2⟩).symm
  have hft : f t = y' t := IccExtend_of_mem hab ((Icc a b).domRestrict y') ht
  exact (hft ▸ hd).hasDerivWithinAt.congr hf_eq (hf_eq t ht)

private lemma ae_uIoc_of_ae_restrict_Icc {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), P t) : ∀ᵐ t, t ∈ uIoc a b → P t := by
  rw [uIoc_of_le hab]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with t ht hmem
  exact ht (Ioc_subset_Icc_self hmem)

private lemma ac_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b :=
  (hf.prodMk hg).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
    fun _ _ ↦ contDiff_mul.contDiffAt

end Helpers

/-! ### Solution predicates, regularity bridge, and Green's identities -/

section SolutionsAndGreen

/-- A function `y : ℝ → ℝ` is a **Carathéodory mixed-endpoint Sturm–Liouville solution** on `[a, b]`
for `-λ y''(t) = w(t) y(t)` with `y'(a) = 0` and `y(b) = 0`. -/
@[expose] def IsCaratheodorySLMixedSol (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) : Prop :=
  a < b ∧ 0 < lam ∧ ∃ y' : ℝ → ℝ,
    AbsolutelyContinuousOnInterval y a b ∧
    AbsolutelyContinuousOnInterval y' a b ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) ∧
    y' a = 0 ∧ y b = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' (-(lam⁻¹ * w t * y t)) t

/-- Definitional unfolding of `ODE.IsCaratheodorySLMixedSol`. -/
theorem isCaratheodorySLMixedSol_def (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) :
    IsCaratheodorySLMixedSol w a b lam y =
      (a < b ∧ 0 < lam ∧ ∃ y' : ℝ → ℝ,
        AbsolutelyContinuousOnInterval y a b ∧
        AbsolutelyContinuousOnInterval y' a b ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) ∧
        y' a = 0 ∧ y b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' (-(lam⁻¹ * w t * y t)) t) := rfl

@[simp, grind =]
theorem isCaratheodorySLMixedSol_iff (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) :
    IsCaratheodorySLMixedSol w a b lam y ↔
      a < b ∧ 0 < lam ∧ ∃ y' : ℝ → ℝ,
        AbsolutelyContinuousOnInterval y a b ∧
        AbsolutelyContinuousOnInterval y' a b ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) ∧
        y' a = 0 ∧ y b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' (-(lam⁻¹ * w t * y t)) t := Iff.rfl

/-- Scalar multiple of a Carathéodory mixed-endpoint Sturm–Liouville solution. -/
theorem IsCaratheodorySLMixedSol.const_mul {w : ℝ → ℝ} {a b lam : ℝ} {y : ℝ → ℝ}
    (hy : IsCaratheodorySLMixedSol w a b lam y) (c : ℝ) :
    IsCaratheodorySLMixedSol w a b lam (fun t ↦ c * y t) := by
  rcases hy with ⟨hab, hlam, y', hy_ac, hy'_ac, hdy, hy'a, hyb, hdy'⟩
  refine ⟨hab, hlam, fun t ↦ c * y' t, hy_ac.const_mul c, hy'_ac.const_mul c,
    fun t ht ↦ (hdy t ht).const_mul c, by simp [hy'a], by simp [hyb], ?_⟩
  filter_upwards [hdy'] with t ht using (ht.const_mul c).congr_deriv (by ring)

/-- Continuity of a Carathéodory mixed-endpoint Sturm–Liouville solution on `[a, b]`. -/
theorem IsCaratheodorySLMixedSol.continuousOn {w : ℝ → ℝ} {a b lam : ℝ} {y : ℝ → ℝ}
    (hy : IsCaratheodorySLMixedSol w a b lam y) : ContinuousOn y (Icc a b) := by
  rcases hy with ⟨hab, -, -, hy_ac, -⟩
  simpa only [uIcc_of_le hab.le] using hy_ac.continuousOn

/-- A function `y : ℝ → ℝ` is a **classical mixed-endpoint Sturm–Liouville solution** on `[a, b]`
for `-λ y''(t) = w(t) y(t)` with `y'(a) = 0` and `y(b) = 0`. -/
@[expose] def IsClassicalSLMixedSol (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) : Prop :=
  a < b ∧ 0 < lam ∧ ContDiffOn ℝ 1 y (Icc a b) ∧ ContDiffOn ℝ 2 y (Ioo a b) ∧
    (∀ t ∈ Ioo a b, -lam * deriv (deriv y) t = w t * y t) ∧
    derivWithin y (Icc a b) a = 0 ∧ y b = 0

/-- Definitional unfolding of `ODE.IsClassicalSLMixedSol`. -/
theorem isClassicalSLMixedSol_def (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) :
    IsClassicalSLMixedSol w a b lam y =
      (a < b ∧ 0 < lam ∧ ContDiffOn ℝ 1 y (Icc a b) ∧ ContDiffOn ℝ 2 y (Ioo a b) ∧
        (∀ t ∈ Ioo a b, -lam * deriv (deriv y) t = w t * y t) ∧
        derivWithin y (Icc a b) a = 0 ∧ y b = 0) := rfl

@[simp, grind =]
theorem isClassicalSLMixedSol_iff (w : ℝ → ℝ) (a b lam : ℝ) (y : ℝ → ℝ) :
    IsClassicalSLMixedSol w a b lam y ↔
      a < b ∧ 0 < lam ∧ ContDiffOn ℝ 1 y (Icc a b) ∧ ContDiffOn ℝ 2 y (Ioo a b) ∧
        (∀ t ∈ Ioo a b, -lam * deriv (deriv y) t = w t * y t) ∧
        derivWithin y (Icc a b) a = 0 ∧ y b = 0 := Iff.rfl

/-- **Carathéodory–classical regularity equivalence** when `w ∈ L¹([a, b])` is continuous on
`(a, b)`. -/
theorem isCaratheodorySLMixedSol_iff_isClassicalSLMixedSol {w : ℝ → ℝ} {a b lam : ℝ} {y : ℝ → ℝ}
    (hw_int : IntegrableOn w (Icc a b)) (hw_cont : ContinuousOn w (Ioo a b)) :
    IsCaratheodorySLMixedSol w a b lam y ↔ IsClassicalSLMixedSol w a b lam y := by
  constructor
  · rintro ⟨hab, hlam, y', hy_ac, hy'_ac, hdy, hy'a, hyb, hdy'⟩
    have huniq := uniqueDiffOn_Icc hab
    have hy_cont : ContinuousOn y (Icc a b) := uIcc_of_le hab.le ▸ hy_ac.continuousOn
    have hy'_cont : ContinuousOn y' (Icc a b) := uIcc_of_le hab.le ▸ hy'_ac.continuousOn
    have hdw_eq : EqOn (derivWithin y (Icc a b)) y' (Icc a b) :=
      fun t ht ↦ (hdy t ht).derivWithin (huniq t ht)
    have hy_cd1 : ContDiffOn ℝ 1 y (Icc a b) := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq, contDiffOn_zero]
      exact ⟨fun t ht ↦ (hdy t ht).differentiableWithinAt, by simp, hy'_cont.congr hdw_eq⟩
    let g : ℝ → ℝ := fun t ↦ -(lam⁻¹ * w t * y t)
    have hg_int : IntegrableOn g (Icc a b) :=
      Integrable.congr (((integrableOn_mul_continuousOn_Icc hw_int hy_cont).const_mul lam⁻¹).neg)
        (Eventually.of_forall fun t ↦ by dsimp only [g, Pi.neg_apply]; ring)
    have hy'_eq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hg_int).mp ⟨hy'_ac, hdy'⟩
    have hg_cont : ContinuousOn g (Ioo a b) :=
      ((continuousOn_const.mul hw_cont).mul (hy_cont.mono Ioo_subset_Icc_self)).neg
    have hd_y_ioo : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t :=
      fun t ht ↦ (hdy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hd_y'_ioo : ∀ t ∈ Ioo a b, HasDerivAt y' (g t) t := fun t ht ↦ by
      have hgi := intervalIntegrable_of_integrableOn_sub hg_int (left_mem_Icc.mpr hab.le)
        (Ioo_subset_Icc_self ht) ht.1.le
      refine ((intervalIntegral.integral_hasDerivAt_right hgi
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add (y' a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using hy'_eq u (Ioo_subset_Icc_self hu)
    have hd2_ioo : ∀ t ∈ Ioo a b, HasDerivAt (deriv y) (g t) t := fun t ht ↦ by
      refine (hd_y'_ioo t ht).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using (hd_y_ioo u hu).deriv
    have hy_cd2 : ContDiffOn ℝ 2 y (Ioo a b) := by
      have huo := uniqueDiffOn_Ioo a b
      have hy'_cd1 : ContDiffOn ℝ 1 y' (Ioo a b) := by
        rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin huo, contDiffOn_zero]
        exact ⟨fun t ht ↦ (hd_y'_ioo t ht).differentiableAt.differentiableWithinAt, by simp,
          hg_cont.congr fun t ht ↦ (hd_y'_ioo t ht).hasDerivWithinAt.derivWithin (huo t ht)⟩
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin huo]
      exact ⟨fun t ht ↦ (hd_y_ioo t ht).differentiableAt.differentiableWithinAt, by simp,
        hy'_cd1.congr fun t ht ↦ (hd_y_ioo t ht).hasDerivWithinAt.derivWithin (huo t ht)⟩
    refine ⟨hab, hlam, hy_cd1, hy_cd2, fun t ht ↦ ?_, ?_, hyb⟩
    · rw [(hd2_ioo t ht).deriv]; dsimp only [g]; field_simp [hlam.ne']
    · rw [hdw_eq (left_mem_Icc.mpr hab.le), hy'a]
  · rintro ⟨hab, hlam, hy_cd1, hy_cd2, hode, hya, hyb⟩
    let y' : ℝ → ℝ := derivWithin y (Icc a b)
    have hdy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t :=
      fun t ht ↦ (hy_cd1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hy'_cont : ContinuousOn y' (Icc a b) :=
      hy_cd1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy'_cont
    have hy_ac : AbsolutelyContinuousOnInterval y a b := by
      refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (max M 0)) ?_
      rw [uIcc_of_le hab.le]
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
        (fun t ht ↦ hdy t ht) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
      exact (hM t ht).trans (le_max_left M 0)
    let g : ℝ → ℝ := fun t ↦ -(lam⁻¹ * w t * y t)
    have hg_int : IntegrableOn g (Icc a b) :=
      Integrable.congr (((integrableOn_mul_continuousOn_Icc hw_int hy_cd1.continuousOn).const_mul
        lam⁻¹).neg) (Eventually.of_forall fun t ↦ by dsimp only [g, Pi.neg_apply]; ring)
    have hd_y'_ioo : ∀ t ∈ Ioo a b, HasDerivAt y' (g t) t := fun t ht ↦ by
      have hcd_dy : ContDiffOn ℝ 1 (deriv y) (Ioo a b) :=
        (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo a b)).mp
          (show ContDiffOn ℝ (1 + 1) y (Ioo a b) from hy_cd2)).2.2).congr
          fun u hu ↦ (derivWithin_of_isOpen isOpen_Ioo hu).symm
      have hd_dy := ((hcd_dy.differentiableOn one_ne_zero t ht).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      have hg_eq : deriv (deriv y) t = g t := by
        dsimp only [g]
        have : deriv (deriv y) t = -(w t * y t) / lam := by
          rw [eq_div_iff hlam.ne']; linarith [hode t ht]
        rw [this]; ring
      rw [← hg_eq]
      refine hd_dy.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact ((hdy u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv.symm
    have hy'_ac := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (uIcc_of_le hab.le ▸ hy'_cont) countable_empty
      (fun t ht ↦ hd_y'_ioo t ⟨by simpa [min_eq_left hab.le] using ht.1.1,
        by simpa [max_eq_right hab.le] using ht.1.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg_int)
    refine ⟨hab, hlam, y', hy_ac, hy'_ac, hdy, hya, hyb,
      ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hd_y'_ioo t ht

/-- **Positivity of the weighted `L²` integral.** -/
theorem integral_sq_mul_weight_pos {w y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hy : ContinuousOn y (Icc a b)) (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    0 < ∫ t in a..b, y t ^ 2 * w t := by
  obtain ⟨t₀, ht₀, hyt₀⟩ := hne
  have hne_ioo : ∃ t₁ ∈ Ioo a b, y t₁ ≠ 0 := by
    by_contra! hall
    let Y : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict y)
    have hzero : EqOn Y 0 (Icc a b) := by
      rw [← closure_Ioo hab.ne]
      exact EqOn.closure
        (fun t ht ↦ by
          dsimp only [Y]; rw [IccExtend_of_mem hab.le _ (Ioo_subset_Icc_self ht)]; exact hall t ht)
        hy.domRestrict.Icc_extend' continuous_const
    have h0 := hzero ht₀
    dsimp only [Y, Pi.zero_apply] at h0
    rw [IccExtend_of_mem hab.le _ ht₀] at h0; exact hyt₀ h0
  obtain ⟨t₁, ht₁, hyt₁⟩ := hne_ioo
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hy.continuousAt (Icc_mem_nhds ht₁.1 ht₁.2)).eventually_ne hyt₁)
  let c : ℝ := max a (t₁ - δ / 2)
  let d : ℝ := min b (t₁ + δ / 2)
  have hcd : c < d := max_lt (lt_min hab (by linarith [ht₁.1]))
    (lt_min (by linarith [ht₁.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hf_int : IntegrableOn (fun t ↦ y t ^ 2 * w t) (Icc a b) :=
    Integrable.congr (integrableOn_mul_continuousOn_Icc hw_int (fun t ht ↦ (hy t ht).pow 2))
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  have hf_nn : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ y t ^ 2 * w t := by
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (sq_nonneg _) (hw_pos t ht).le
  have hi1 := intervalIntegrable_of_integrableOn_sub hf_int
    (left_mem_Icc.mpr hab.le) ⟨hc_ge, hcd.le.trans hd_le⟩ hc_ge
  have hi2 := intervalIntegrable_of_integrableOn_sub hf_int
    ⟨hc_ge, hcd.le.trans hd_le⟩ ⟨hc_ge.trans hcd.le, hd_le⟩ hcd.le
  have hi3 := intervalIntegrable_of_integrableOn_sub hf_int
    ⟨hc_ge.trans hcd.le, hd_le⟩ (right_mem_Icc.mpr hab.le) hd_le
  have hpos_cd : 0 < ∫ t in c..d, y t ^ 2 * w t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi2 (fun t ht ↦ ?_) hcd
    have hdist : dist t t₁ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right a (t₁ - δ / 2)],
        by linarith [ht.2, min_le_right b (t₁ + δ / 2)]⟩
    exact mul_pos (sq_pos_of_ne_zero (hball hdist))
      (hw_pos t ⟨hc_ge.trans_lt ht.1, ht.2.trans_le hd_le⟩)
  have hnn1 : 0 ≤ ∫ t in a..c, y t ^ 2 * w t := by
    rw [intervalIntegral.integral_of_le hc_ge]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (hcd.le.trans hd_le)) hf_nn)
  have hnn3 : 0 ≤ ∫ t in d..b, y t ^ 2 * w t := by
    rw [intervalIntegral.integral_of_le hd_le]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (hc_ge.trans hcd.le)) hf_nn)
  have hsum : (∫ t in a..c, y t ^ 2 * w t) + (∫ t in c..d, y t ^ 2 * w t) +
      (∫ t in d..b, y t ^ 2 * w t) = ∫ t in a..b, y t ^ 2 * w t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-- **Green's integration-by-parts identity for mixed-endpoint Sturm–Liouville solutions.** -/
theorem integral_derivWithin_mul_eq_inv_mul_integral_weight {w y₁ y₂ : ℝ → ℝ}
    {a b lam₁ lam₂ : ℝ} (hy₁ : IsCaratheodorySLMixedSol w a b lam₁ y₁)
    (hy₂ : IsCaratheodorySLMixedSol w a b lam₂ y₂) :
    (∫ t in a..b, derivWithin y₁ (Icc a b) t * derivWithin y₂ (Icc a b) t) =
      lam₁⁻¹ * ∫ t in a..b, y₁ t * y₂ t * w t := by
  rcases hy₁ with ⟨hab, -, y₁', -, hy₁'_ac, hdy₁, hy₁'a, -, hdy₁'⟩
  rcases hy₂ with ⟨-, -, y₂', hy₂_ac, -, hdy₂, -, hy₂b, -⟩
  have huniq := uniqueDiffOn_Icc hab
  have hcongr : ∀ t ∈ uIcc a b,
      derivWithin y₁ (Icc a b) t * derivWithin y₂ (Icc a b) t = y₁' t * y₂' t := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ by rw [(hdy₁ t ht).derivWithin (huniq t ht),
      (hdy₂ t ht).derivWithin (huniq t ht)]
  have hd_y₂_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt y₂ (y₂' t) t := by
    rw [uIoc_of_le hab.le]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t htb ht
    exact (hdy₂ t (Ioc_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
  have hibp := hy₁'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hy₂_ac
    (ae_uIoc_of_ae_restrict_Icc hab.le hdy₁') hd_y₂_ae
  rw [intervalIntegral.integral_congr hcongr, hibp, hy₂b, hy₁'a, mul_zero, zero_mul, sub_zero,
    zero_sub, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Weighted `L²([a, b], w)` orthogonality at distinct eigenvalues.** -/
theorem integral_mul_weight_eq_zero_of_ne {w y₁ y₂ : ℝ → ℝ} {a b lam₁ lam₂ : ℝ}
    (hy₁ : IsCaratheodorySLMixedSol w a b lam₁ y₁)
    (hy₂ : IsCaratheodorySLMixedSol w a b lam₂ y₂) (hne : lam₁ ≠ lam₂) :
    (∫ t in a..b, y₁ t * y₂ t * w t) = 0 := by
  have h1 := integral_derivWithin_mul_eq_inv_mul_integral_weight hy₁ hy₂
  have h2 := integral_derivWithin_mul_eq_inv_mul_integral_weight hy₂ hy₁
  have hsymm1 : (∫ t in a..b, derivWithin y₁ (Icc a b) t * derivWithin y₂ (Icc a b) t) =
      ∫ t in a..b, derivWithin y₂ (Icc a b) t * derivWithin y₁ (Icc a b) t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hsymm2 : (∫ t in a..b, y₂ t * y₁ t * w t) = ∫ t in a..b, y₁ t * y₂ t * w t :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsymm1, h2, hsymm2] at h1
  have hsub : (lam₁⁻¹ - lam₂⁻¹) * (∫ t in a..b, y₁ t * y₂ t * w t) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hne (inv_inj.mp h))

/-- **Derivative `L²([a, b])` orthogonality at distinct eigenvalues.** -/
theorem integral_derivWithin_mul_eq_zero_of_ne {w y₁ y₂ : ℝ → ℝ} {a b lam₁ lam₂ : ℝ}
    (hy₁ : IsCaratheodorySLMixedSol w a b lam₁ y₁)
    (hy₂ : IsCaratheodorySLMixedSol w a b lam₂ y₂) (hne : lam₁ ≠ lam₂) :
    (∫ t in a..b, derivWithin y₁ (Icc a b) t * derivWithin y₂ (Icc a b) t) = 0 := by
  rw [integral_derivWithin_mul_eq_inv_mul_integral_weight hy₁ hy₂,
    integral_mul_weight_eq_zero_of_ne hy₁ hy₂ hne, mul_zero]

/-- **Exclusion of nontrivial mixed-endpoint solutions for `λ ≤ 0`.** -/
theorem eqOn_zero_of_nonpos_slMixed {w y y' : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hlam : lam ≤ 0) (hy_ac : AbsolutelyContinuousOnInterval y a b)
    (hy'_ac : AbsolutelyContinuousOnInterval y' a b)
    (hdy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hy'a : y' a = 0) (hyb : y b = 0)
    (hode : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ z, HasDerivAt y' z t ∧ -lam * z = w t * y t) :
    EqOn y 0 (Icc a b) := by
  have hd_y_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt y (y' t) t := by
    rw [uIoc_of_le hab.le]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t htb ht
    exact (hdy t (Ioc_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
  have hd_y'_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt y' (deriv y' t) t := by
    filter_upwards [ae_uIoc_of_ae_restrict_Icc hab.le hode] with t ht hmem
    obtain ⟨z, hz, -⟩ := ht hmem; exact hz.deriv ▸ hz
  have hibp := hy'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hy_ac hd_y'_ae hd_y_ae
  rw [hyb, hy'a, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hae_eq : ∀ᵐ t, t ∈ uIoc a b → y t ^ 2 * w t = -lam * (deriv y' t * y t) := by
    filter_upwards [ae_uIoc_of_ae_restrict_Icc hab.le hode] with t ht hmem
    obtain ⟨z, hz, heq⟩ := ht hmem; rw [hz.deriv]; linear_combination -(y t * heq)
  have hint_rhs : (∫ t in a..b, y t ^ 2 * w t) = lam * ∫ t in a..b, y' t * y' t := by
    rw [intervalIntegral.integral_congr_ae hae_eq, intervalIntegral.integral_const_mul, hibp]; ring
  have hle : (∫ t in a..b, y t ^ 2 * w t) ≤ 0 := hint_rhs ▸ mul_nonpos_of_nonpos_of_nonneg hlam
    (intervalIntegral.integral_nonneg hab.le fun t _ ↦ mul_self_nonneg (y' t))
  by_contra hnot
  have hne : ∃ t ∈ Icc a b, y t ≠ 0 := by rw [EqOn] at hnot; push Not at hnot; exact hnot
  linarith [integral_sq_mul_weight_pos hab hw_int hw_pos (uIcc_of_le hab.le ▸ hy_ac.continuousOn)
    hne]

end SolutionsAndGreen

/-! ### Carathéodory Prüfer shooting, linear Cauchy uniqueness, and monotonicity -/

section PruferShooting

/-- Right-hand side `F(t, θ) = sin² θ + μ w(t) cos² θ` of the Carathéodory Prüfer phase ODE. -/
@[expose] noncomputable def slMixedPruferPhaseRHS (w : ℝ → ℝ) (μ : ℝ) (t θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 + μ * w t * Real.cos θ ^ 2

/-- Definitional unfolding of `ODE.slMixedPruferPhaseRHS`. -/
theorem slMixedPruferPhaseRHS_def (w : ℝ → ℝ) (μ t θ : ℝ) :
    slMixedPruferPhaseRHS w μ t θ = Real.sin θ ^ 2 + μ * w t * Real.cos θ ^ 2 := rfl

@[simp, grind =]
theorem slMixedPruferPhaseRHS_apply (w : ℝ → ℝ) (μ t θ : ℝ) :
    slMixedPruferPhaseRHS w μ t θ = Real.sin θ ^ 2 + μ * w t * Real.cos θ ^ 2 := rfl

private lemma abs_sin_sq_sub_sin_sq_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hid : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (Real.sin y ^ 2) * Real.sin_sq_add_cos_sq x -
      (Real.sin x ^ 2) * Real.sin_sq_add_cos_sq y
  rw [hid, abs_mul]
  simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
    (abs_nonneg _) zero_le_one

/-- `ODE.slMixedPruferPhaseRHS w μ` is `$L^1$-Carathéodory-Lipschitz` on `[a, b]` with weight
`1 + |μ| * |w t|`. -/
theorem isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    IsCaratheodoryLipschitzOn (slMixedPruferPhaseRHS w μ) a b (fun t ↦ 1 + |μ| * |w t|) := by
  refine ⟨hab, (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.add (hw.norm.const_mul |μ|),
    Eventually.of_forall fun _ ↦ by positivity,
    fun θ ↦ aestronglyMeasurable_const.add
      ((hw.aestronglyMeasurable.const_mul μ).mul_const (Real.cos θ ^ 2)),
    Integrable.congr (hw.const_mul μ)
      (Eventually.of_forall fun t ↦ by simp [slMixedPruferPhaseRHS_apply]),
    Eventually.of_forall fun t x y ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, slMixedPruferPhaseRHS_apply, slMixedPruferPhaseRHS_apply]
  have hsub : (Real.sin x ^ 2 + μ * w t * Real.cos x ^ 2) -
      (Real.sin y ^ 2 + μ * w t * Real.cos y ^ 2) =
      (1 - μ * w t) * (Real.sin x ^ 2 - Real.sin y ^ 2) := by
    linear_combination (μ * w t) * Real.sin_sq_add_cos_sq x -
      (μ * w t) * Real.sin_sq_add_cos_sq y
  rw [hsub, abs_mul]
  have h1 : |1 - μ * w t| ≤ 1 + |μ| * |w t| :=
    (abs_sub 1 (μ * w t)).trans_eq (by rw [abs_one, abs_mul])
  exact mul_le_mul h1 (abs_sin_sq_sub_sin_sq_le x y) (abs_nonneg _) (by positivity)

/-- The Carathéodory Prüfer shooting phase `θ_μ` on `[a, b]` solving
`θ_μ(t) = ∫ s in a..t, (sin²(θ_μ s) + μ w(s) cos²(θ_μ s))` (and `0` outside valid data). -/
noncomputable def slMixedPruferPhase (w : ℝ → ℝ) (a b μ t : ℝ) : ℝ := by
  classical
  exact if h : a ≤ b ∧ IntegrableOn w (Icc a b) then
    (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS h.1 h.2 μ).forwardSol 0 t
  else 0

/-- Definitional characterization of `ODE.slMixedPruferPhase` under `a ≤ b` and `w ∈ L¹([a, b])`. -/
theorem slMixedPruferPhase_eq_forwardSol {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    slMixedPruferPhase w a b μ =
      (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ).forwardSol 0 := by
  ext t; simp [slMixedPruferPhase, hab, hw]

@[simp, grind =]
theorem slMixedPruferPhase_initial (w : ℝ → ℝ) (a b μ : ℝ) :
    slMixedPruferPhase w a b μ a = 0 := by
  by_cases h : a ≤ b ∧ IntegrableOn w (Icc a b) <;> simp [slMixedPruferPhase, h]

/-- Continuity of `ODE.slMixedPruferPhase w a b μ` on `[a, b]`. -/
theorem continuousOn_slMixedPruferPhase {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    ContinuousOn (slMixedPruferPhase w a b μ) (Icc a b) := by
  rw [slMixedPruferPhase_eq_forwardSol hab hw μ]
  exact (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ).continuousOn_forwardSol 0

/-- Absolute continuity of `ODE.slMixedPruferPhase w a b μ` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_slMixedPruferPhase {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    AbsolutelyContinuousOnInterval (slMixedPruferPhase w a b μ) a b := by
  rw [slMixedPruferPhase_eq_forwardSol hab hw μ]
  exact (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS
    hab hw μ).absolutelyContinuousOnInterval_forwardSol 0

/-- Integral equation satisfied by `ODE.slMixedPruferPhase w a b μ` on `[a, b]`. -/
theorem slMixedPruferPhase_eq_intervalIntegral {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    ∀ t ∈ Icc a b, slMixedPruferPhase w a b μ t =
      ∫ s in a..t, slMixedPruferPhaseRHS w μ s (slMixedPruferPhase w a b μ s) := by
  intro t ht
  rw [slMixedPruferPhase_eq_forwardSol hab hw μ]
  have hCL := isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ
  simpa only [zero_add] using hCL.forwardSol_eq_add_intervalIntegral 0 t ht

/-- Almost-everywhere differential equation satisfied by `ODE.slMixedPruferPhase w a b μ` on
`[a, b]`. -/
theorem ae_hasDerivAt_slMixedPruferPhase {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (slMixedPruferPhase w a b μ)
        (slMixedPruferPhaseRHS w μ t (slMixedPruferPhase w a b μ t)) t := by
  rw [slMixedPruferPhase_eq_forwardSol hab hw μ]
  exact (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ).ae_hasDerivAt_forwardSol 0

/-- At `μ = 0`, the Prüfer phase starting at `0` vanishes identically on `[a, b]`. -/
theorem eqOn_slMixedPruferPhase_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) :
    EqOn (slMixedPruferPhase w a b 0) (fun _ ↦ 0) (Icc a b) := by
  rw [slMixedPruferPhase_eq_forwardSol hab hw 0]
  exact ((isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS
    hab hw 0).eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const
    fun t _ ↦ by simp).symm

@[simp, grind =]
theorem slMixedPruferPhase_zero_endpoint {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) :
    slMixedPruferPhase w a b 0 b = 0 :=
  eqOn_slMixedPruferPhase_zero hab hw (right_mem_Icc.mpr hab)

/-- **Continuity of the Prüfer shooting endpoint `μ ↦ θ_μ(b)` on `ℝ`.** -/
theorem continuous_slMixedPruferPhase_endpoint {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) :
    Continuous (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  have hf₀ := isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ₀
  let C₀ : ℝ := (∫ s in a..b, |w s|) * Real.exp (∫ s in a..b, (1 + |μ₀| * |w s|))
  have hlip_at :
      ∀ μ : ℝ, |slMixedPruferPhase w a b μ b - slMixedPruferPhase w a b μ₀ b| ≤ C₀ * |μ - μ₀| :=
        fun μ ↦ by
    have hfμ := isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab hw μ
    have hbound := norm_sub_le_of_eq_add_intervalIntegral hf₀
      (continuousOn_slMixedPruferPhase hab hw μ₀) (continuousOn_slMixedPruferPhase hab hw μ)
      (hfμ.integrableOn_comp (continuousOn_slMixedPruferPhase hab hw μ))
      (fun t ht ↦ by
        rw [slMixedPruferPhase_initial, zero_add]
        exact slMixedPruferPhase_eq_intervalIntegral hab hw μ₀ t ht)
      (fun t ht ↦ by
        rw [slMixedPruferPhase_initial, zero_add]
        exact slMixedPruferPhase_eq_intervalIntegral hab hw μ t ht)
      b (right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs, abs_sub_comm (slMixedPruferPhase w a b μ₀ b)] at hbound
    simp only [slMixedPruferPhase_initial, sub_self, norm_zero, zero_add] at hbound
    have hdiff_int := ((hf₀.integrableOn_comp (continuousOn_slMixedPruferPhase hab hw μ)).sub
      (hfμ.integrableOn_comp (continuousOn_slMixedPruferPhase hab hw μ))).norm
    have hdiff_le : (∫ s in a..b, ‖slMixedPruferPhaseRHS w μ₀ s (slMixedPruferPhase w a b μ s) -
        slMixedPruferPhaseRHS w μ s (slMixedPruferPhase w a b μ s)‖) ≤
          |μ - μ₀| * ∫ s in a..b, |w s| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdiff_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw.norm.const_mul |μ - μ₀|))
        fun s _ ↦ ?_
      rw [Real.norm_eq_abs, slMixedPruferPhaseRHS_apply, slMixedPruferPhaseRHS_apply,
        show (Real.sin (slMixedPruferPhase w a b μ s) ^ 2 +
          μ₀ * w s * Real.cos (slMixedPruferPhase w a b μ s) ^ 2) -
          (Real.sin (slMixedPruferPhase w a b μ s) ^ 2 +
          μ * w s * Real.cos (slMixedPruferPhase w a b μ s) ^ 2) =
          -((μ - μ₀) * w s) * Real.cos (slMixedPruferPhase w a b μ s) ^ 2 by ring,
        abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (sq_nonneg (Real.cos (slMixedPruferPhase w a b μ s)))]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)
    exact (hbound.trans (mul_le_mul_of_nonneg_right hdiff_le (Real.exp_nonneg _))).trans_eq
      (by dsimp only [C₀]; ring)
  rw [Metric.continuousAt_iff]
  refine fun ε hε ↦ ⟨ε / (max C₀ 0 + 1), div_pos hε (by positivity), fun {μ} hμ ↦ ?_⟩
  rw [Real.dist_eq] at hμ ⊢
  calc |slMixedPruferPhase w a b μ b - slMixedPruferPhase w a b μ₀ b|
    _ ≤ (max C₀ 0 + 1) * |μ - μ₀| := (hlip_at μ).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_max_left C₀ 0]) (abs_nonneg _))
    _ < (max C₀ 0 + 1) * (ε / (max C₀ 0 + 1)) := mul_lt_mul_of_pos_left hμ (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- The Carathéodory Prüfer shooting amplitude `r_μ(t)` on `[a, b]` with `r_μ(a) = 1`. -/
noncomputable def slMixedPruferAmp (w : ℝ → ℝ) (a b μ t : ℝ) : ℝ :=
  Real.exp (∫ s in a..t, (μ * w s - 1) * Real.sin (slMixedPruferPhase w a b μ s) *
    Real.cos (slMixedPruferPhase w a b μ s))

/-- Definitional unfolding of `ODE.slMixedPruferAmp`. -/
theorem slMixedPruferAmp_def (w : ℝ → ℝ) (a b μ t : ℝ) :
    slMixedPruferAmp w a b μ t = Real.exp (∫ s in a..t,
      (μ * w s - 1) * Real.sin (slMixedPruferPhase w a b μ s) *
        Real.cos (slMixedPruferPhase w a b μ s)) := by
  rfl

/-- Strict positivity of `ODE.slMixedPruferAmp`. -/
theorem slMixedPruferAmp_pos (w : ℝ → ℝ) (a b μ t : ℝ) : 0 < slMixedPruferAmp w a b μ t :=
    Real.exp_pos _

/-- The Carathéodory Prüfer shooting solution `u_μ(t) = r_μ(t) cos(θ_μ(t))`. -/
noncomputable def slShootingSol (w : ℝ → ℝ) (a b μ t : ℝ) : ℝ :=
  slMixedPruferAmp w a b μ t * Real.cos (slMixedPruferPhase w a b μ t)

/-- Definitional unfolding of `ODE.slShootingSol`. -/
theorem slShootingSol_def (w : ℝ → ℝ) (a b μ t : ℝ) :
    slShootingSol w a b μ t =
      slMixedPruferAmp w a b μ t * Real.cos (slMixedPruferPhase w a b μ t) := by rfl

@[simp, grind =] theorem slShootingSol_initial (w : ℝ → ℝ) (a b μ : ℝ) :
    slShootingSol w a b μ a = 1 := by simp [slShootingSol, slMixedPruferAmp]

/-- The Carathéodory Prüfer shooting derivative `v_μ(t) = -r_μ(t) sin(θ_μ(t))`. -/
noncomputable def slShootingDeriv (w : ℝ → ℝ) (a b μ t : ℝ) : ℝ :=
  -slMixedPruferAmp w a b μ t * Real.sin (slMixedPruferPhase w a b μ t)

/-- Definitional unfolding of `ODE.slShootingDeriv`. -/
theorem slShootingDeriv_def (w : ℝ → ℝ) (a b μ t : ℝ) :
    slShootingDeriv w a b μ t =
      -slMixedPruferAmp w a b μ t * Real.sin (slMixedPruferPhase w a b μ t) := by
  rfl

@[simp, grind =] theorem slShootingDeriv_initial (w : ℝ → ℝ) (a b μ : ℝ) :
    slShootingDeriv w a b μ a = 0 := by simp [slShootingDeriv]

/-- Absolute continuity and Carathéodory linear system satisfied by `(u_μ, v_μ)` on `[a, b]`. -/
theorem slShooting_ac_and_deriv {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    AbsolutelyContinuousOnInterval (slShootingSol w a b μ) a b ∧
    AbsolutelyContinuousOnInterval (slShootingDeriv w a b μ) a b ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt (slShootingSol w a b μ)
      (slShootingDeriv w a b μ t) (Icc a b) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (slShootingDeriv w a b μ) (-(μ * w t * slShootingSol w a b μ t)) t) := by
  set θ := slMixedPruferPhase w a b μ; set r := slMixedPruferAmp w a b μ
  have hθ_ac := absolutelyContinuousOnInterval_slMixedPruferPhase hab hw μ
  have hθ_cont := continuousOn_slMixedPruferPhase hab hw μ
  let q : ℝ → ℝ := fun s ↦ (μ * w s - 1) * Real.sin (θ s) * Real.cos (θ s)
  have hsc : ContinuousOn (fun s ↦ Real.sin (θ s) * Real.cos (θ s)) (Icc a b) :=
    fun s hs ↦ (Real.continuous_sin.continuousAt.comp_continuousWithinAt (hθ_cont s hs)).mul
      (Real.continuous_cos.continuousAt.comp_continuousWithinAt (hθ_cont s hs))
  have hq_int : IntegrableOn q (Icc a b) := Integrable.congr
    (integrableOn_mul_continuousOn_Icc
      ((hw.const_mul μ).sub (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc) hsc)
    (Eventually.of_forall fun s ↦ by simp only [q, Pi.sub_apply]; ring)
  have hq_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hq_int
  have hr_ac : AbsolutelyContinuousOnInterval r a b :=
    (hq_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hu_ac := ac_mul hr_ac
    (hθ_ac.comp_of_contDiffAt (φ := Real.cos) fun _ _ ↦ Real.contDiff_cos.contDiffAt)
  have hv_ac := ac_mul hr_ac.neg
    (hθ_ac.comp_of_contDiffAt (φ := Real.sin) fun _ _ ↦ Real.contDiff_sin.contDiffAt)
  have hr_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt r (r t * q t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hq_ii] with t ht hmem
    exact (ht (uIcc_of_le hab ▸ hmem) a left_mem_uIcc).exp
  have hu_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (slShootingSol w a b μ) (slShootingDeriv w a b μ t) t := by
    filter_upwards [hr_deriv, ae_hasDerivAt_slMixedPruferPhase hab hw μ] with t htr htθ
    refine (htr.mul htθ.cos).congr_deriv ?_
    simp only [slShootingDeriv, q, slMixedPruferPhaseRHS_apply, r, θ]
    linear_combination -(slMixedPruferAmp w a b μ t * Real.sin (slMixedPruferPhase w a b μ t)) *
      Real.sin_sq_add_cos_sq (slMixedPruferPhase w a b μ t)
  have hv_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (slShootingDeriv w a b μ) (-(μ * w t * slShootingSol w a b μ t)) t := by
    filter_upwards [hr_deriv, ae_hasDerivAt_slMixedPruferPhase hab hw μ] with t htr htθ
    refine (htr.neg.mul htθ.sin).congr_deriv ?_
    simp only [slShootingSol, q, slMixedPruferPhaseRHS_apply, r, θ, Pi.neg_apply]
    linear_combination -(μ * w t * slMixedPruferAmp w a b μ t *
        Real.cos (slMixedPruferPhase w a b μ t)) *
      Real.sin_sq_add_cos_sq (slMixedPruferPhase w a b μ t)
  have hv_cont : ContinuousOn (slShootingDeriv w a b μ) (Icc a b) :=
    uIcc_of_le hab ▸ hv_ac.continuousOn
  have hu_eq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    hv_cont.integrableOn_Icc).mp ⟨hu_ac, hu_ae⟩
  exact ⟨hu_ac, hv_ac, hasDerivWithinAt_Icc_of_eq_add_integral hab hv_cont hu_eq, hv_ae⟩

private def slLinearField (w : ℝ → ℝ) (μ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -(μ * w t * p.1))

private lemma isCaratheodoryLipschitzOn_slLinearField {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Icc a b)) (μ : ℝ) :
    IsCaratheodoryLipschitzOn (slLinearField w μ) a b (fun t ↦ 1 + |μ| * |w t|) := by
  refine ⟨hab, (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.add (hw.norm.const_mul |μ|),
    Eventually.of_forall fun _ ↦ by positivity,
    fun p ↦ aestronglyMeasurable_const.prodMk
      ((hw.aestronglyMeasurable.const_mul μ).mul_const p.1).neg,
    by simp [slLinearField], Eventually.of_forall fun t p q ↦ ?_⟩
  change max |p.2 - q.2| |-(μ * w t * p.1) - -(μ * w t * q.1)| ≤
    (1 + |μ| * |w t|) * max |p.1 - q.1| |p.2 - q.2|
  have hm_nn : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmw_nn : 0 ≤ |μ| * |w t| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine max_le ?_ ?_
  · exact (show |p.2 - q.2| ≤ 1 * max |p.1 - q.1| |p.2 - q.2| by
      rw [one_mul]; exact le_max_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith) hm_nn)
  · rw [show -(μ * w t * p.1) - -(μ * w t * q.1) = -(μ * w t * (p.1 - q.1)) by ring,
      abs_neg, abs_mul, abs_mul]
    exact (by gcongr; exact le_max_left _ _ : |μ| * |w t| * |p.1 - q.1| ≤ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) hm_nn)

/-- **Linear Cauchy uniqueness**: every Carathéodory mixed-endpoint solution `y` equals
`y(a) * u_{λ⁻¹}` on `[a, b]`, with `derivWithin y (Icc a b) = y(a) * v_{λ⁻¹}` on `[a, b]`. -/
theorem eq_mul_slShootingSol_of_isCaratheodorySLMixedSol {w y : ℝ → ℝ} {a b lam : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hy : IsCaratheodorySLMixedSol w a b lam y) :
    EqOn y (fun t ↦ y a * slShootingSol w a b lam⁻¹ t) (Icc a b) ∧
      EqOn (derivWithin y (Icc a b)) (fun t ↦ y a * slShootingDeriv w a b lam⁻¹ t) (Icc a b) := by
  rcases hy with ⟨hab, _, y', hy_ac, hy'_ac, hdy, hy'a, -, hdy'⟩
  obtain ⟨hu_ac, hv_ac, hdu, hdv⟩ := slShooting_ac_and_deriv hab.le hw lam⁻¹
  let P₁ : ℝ → ℝ × ℝ := fun t ↦ (y t, y' t)
  let P₂ : ℝ → ℝ × ℝ := fun t ↦
    (y a * slShootingSol w a b lam⁻¹ t, y a * slShootingDeriv w a b lam⁻¹ t)
  have hf := isCaratheodoryLipschitzOn_slLinearField hab.le hw lam⁻¹
  have hP₁_ac : AbsolutelyContinuousOnInterval P₁ a b := hy_ac.prodMk hy'_ac
  have hP₂_ac : AbsolutelyContinuousOnInterval P₂ a b :=
    (hu_ac.const_mul (y a)).prodMk (hv_ac.const_mul (y a))
  have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have hP₁_ae :
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt P₁ (slLinearField w lam⁻¹ t (P₁ t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdy', hne_a, hne_b]
      with t hty' hta htb ht
    exact ((hdy t ht).hasDerivAt (Icc_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb))).prodMk
      (hty' ht)
  have hP₂_ae :
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt P₂ (slLinearField w lam⁻¹ t (P₂ t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdv, hne_a, hne_b]
      with t htv hta htb ht
    refine (((hdu t ht).hasDerivAt
      (Icc_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb))).const_mul (y a)).prodMk
      (((htv ht).const_mul (y a)).congr_deriv ?_)
    simp only [slLinearField, P₂]; ring
  have hP₁_cont : ContinuousOn P₁ (Icc a b) := uIcc_of_le hab.le ▸ hP₁_ac.continuousOn
  have hP₂_cont : ContinuousOn P₂ (Icc a b) := uIcc_of_le hab.le ▸ hP₂_ac.continuousOn
  have hP₁_int := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab.le (hf.integrableOn_comp hP₁_cont)).mp ⟨hP₁_ac, hP₁_ae⟩
  have hP₂_int := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab.le (hf.integrableOn_comp hP₂_cont)).mp ⟨hP₂_ac, hP₂_ae⟩
  have hinit : P₁ a = (y a, 0) ∧ P₂ a = (y a, 0) := by
    simp [P₁, P₂, hy'a, slShootingSol_initial, slShootingDeriv_initial]
  have heq₁ := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hP₁_cont
    fun t ht ↦ hinit.1 ▸ hP₁_int t ht
  have heq₂ := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hP₂_cont
    fun t ht ↦ hinit.2 ▸ hP₂_int t ht
  refine ⟨fun t ht ↦ congrArg Prod.fst ((heq₁ ht).trans (heq₂ ht).symm), fun t ht ↦ ?_⟩
  rw [(hdy t ht).derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact congrArg Prod.snd ((heq₁ ht).trans (heq₂ ht).symm)

/-- When `cos(θ_{λ⁻¹}(b)) = 0`, `u_{λ⁻¹}` is a Carathéodory mixed-endpoint solution. -/
theorem isCaratheodorySLMixedSol_slShootingSol {w : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hw : IntegrableOn w (Icc a b)) (hlam : 0 < lam)
    (hcos : Real.cos (slMixedPruferPhase w a b lam⁻¹ b) = 0) :
    IsCaratheodorySLMixedSol w a b lam (slShootingSol w a b lam⁻¹) := by
  obtain ⟨hu_ac, hv_ac, hdu, hdv⟩ := slShooting_ac_and_deriv hab.le hw lam⁻¹
  exact ⟨hab, hlam, slShootingDeriv w a b lam⁻¹, hu_ac, hv_ac, hdu,
    slShootingDeriv_initial w a b lam⁻¹, by simp [slShootingSol, hcos], hdv⟩

/-- Prüfer endpoint characterization of nontrivial Carathéodory mixed-endpoint solutions. -/
theorem exists_nontrivial_isCaratheodorySLMixedSol_iff_cos_eq_zero {w : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hlam : 0 < lam) :
    (∃ y, IsCaratheodorySLMixedSol w a b lam y ∧ ¬ EqOn y 0 (Icc a b)) ↔
      Real.cos (slMixedPruferPhase w a b lam⁻¹ b) = 0 := by
  constructor
  · rintro ⟨y, hy, hne⟩
    have heq := (eq_mul_slShootingSol_of_isCaratheodorySLMixedSol hw hy).1
    have hya : y a ≠ 0 := fun h0 ↦ hne fun t ht ↦ by simp [heq ht, h0]
    have hyb : y b = 0 := hy.2.2.choose_spec.2.2.2.2.1
    have hmul0 : y a * (slMixedPruferAmp w a b lam⁻¹ b *
        Real.cos (slMixedPruferPhase w a b lam⁻¹ b)) = 0 := by
      simpa only [slShootingSol] using (heq (right_mem_Icc.mpr hab.le)).symm.trans hyb
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hya)).resolve_left
      (slMixedPruferAmp_pos w a b lam⁻¹ b).ne'
  · intro hcos
    refine ⟨slShootingSol w a b lam⁻¹, isCaratheodorySLMixedSol_slShootingSol hab hw hlam hcos,
      fun h0 ↦ ?_⟩
    have h1 := h0 (left_mem_Icc.mpr hab.le); simp at h1

/-- **Strict spatial monotonicity of the Prüfer phase `t ↦ θ_μ(t)` on `[a, b]` for `μ > 0`.** -/
theorem strictMonoOn_slMixedPruferPhase {w : ℝ → ℝ} {a b μ : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hμ : 0 < μ) :
    StrictMonoOn (slMixedPruferPhase w a b μ) (Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hgi := (isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS hab.le hw_int μ).integrableOn_comp
    (continuousOn_slMixedPruferPhase hab.le hw_int μ)
  have hi1 := intervalIntegrable_of_integrableOn_sub hgi (left_mem_Icc.mpr hab.le) ht₁ ht₁.1
  have hi2 := intervalIntegrable_of_integrableOn_sub hgi ht₁ ht₂ hlt.le
  rw [← sub_pos, slMixedPruferPhase_eq_intervalIntegral hab.le hw_int μ t₂ ht₂,
    slMixedPruferPhase_eq_intervalIntegral hab.le hw_int μ t₁ ht₁,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi2 (fun s hs ↦ ?_) hlt
  have hm_pos : 0 < min 1 (μ * w s) :=
    lt_min zero_lt_one (mul_pos hμ (hw_pos s ⟨ht₁.1.trans_lt hs.1, hs.2.trans_le ht₂.2⟩))
  rw [slMixedPruferPhaseRHS_apply]
  have h1 := mul_le_of_le_one_left (sq_nonneg (Real.sin (slMixedPruferPhase w a b μ s)))
    (min_le_left 1 (μ * w s))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (μ * w s))
    (sq_nonneg (Real.cos (slMixedPruferPhase w a b μ s)))
  nlinarith [Real.sin_sq_add_cos_sq (slMixedPruferPhase w a b μ s)]

/-- **Strict spectral monotonicity of the Prüfer endpoint `μ ↦ θ_μ(b)` on `[0, ∞)`.** -/
theorem strictMonoOn_slMixedPruferPhase_endpoint {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    StrictMonoOn (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b) (Ici 0) := by
  intro μ₁ _ μ₂ _ hlt
  set θ₁ := slMixedPruferPhase w a b μ₁
  set θ₂ := slMixedPruferPhase w a b μ₂
  let Δ : ℝ → ℝ := fun t ↦ θ₂ t - θ₁ t
  have hθ₁_cont := continuousOn_slMixedPruferPhase hab.le hw_int μ₁
  have hθ₂_cont := continuousOn_slMixedPruferPhase hab.le hw_int μ₂
  let β : ℝ → ℝ := fun t ↦
    if Δ t = 0 then 0 else (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) / Δ t
  have hβ_mul (t : ℝ) : β t * Δ t = Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2 := by
    dsimp only [β]
    split_ifs with h0
    · simp [sub_eq_zero.mp h0]
    · exact div_mul_cancel₀ _ h0
  have hβ_abs (t : ℝ) : |β t| ≤ 1 := by
    dsimp only [β]
    split_ifs with h0
    · simp
    · rw [abs_div]; exact (div_le_one (abs_pos.mpr h0)).mpr (abs_sin_sq_sub_sin_sq_le _ _)
  have hβ_asm : AEStronglyMeasurable β (volume.restrict (Icc a b)) := by
    let Θ₁ : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict θ₁)
    let Θ₂ : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict θ₂)
    have hΘ₁_m : Measurable Θ₁ := hθ₁_cont.domRestrict.Icc_extend'.measurable
    have hΘ₂_m : Measurable Θ₂ := hθ₂_cont.domRestrict.Icc_extend'.measurable
    have hm : Measurable (fun t ↦ if Θ₂ t - Θ₁ t = 0 then (0 : ℝ)
        else (Real.sin (Θ₂ t) ^ 2 - Real.sin (Θ₁ t) ^ 2) / (Θ₂ t - Θ₁ t)) :=
      Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage (hΘ₂_m.sub hΘ₁_m))
        measurable_const ((((Real.continuous_sin.measurable.comp hΘ₂_m).pow_const 2).sub
          ((Real.continuous_sin.measurable.comp hΘ₁_m).pow_const 2)).div (hΘ₂_m.sub hΘ₁_m))
    refine hm.aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_))
    simp only [β, Θ₁, Θ₂, Δ, IccExtend_of_mem hab.le _ ht]; rfl
  let p : ℝ → ℝ := fun t ↦ (1 - μ₂ * w t) * β t
  have hp_int : IntegrableOn p (Icc a b) := by
    refine ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.add
      (hw_int.norm.const_mul |μ₂|)).mono'
      ((aestronglyMeasurable_const.sub
        (hw_int.aestronglyMeasurable.const_mul μ₂)).mul hβ_asm) ?_
    filter_upwards with t
    change ‖p t‖ ≤ 1 + |μ₂| * ‖w t‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_sub _ _) (hβ_abs t) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [abs_one, abs_mul, mul_one])
  have hp_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hp_int
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(∫ s in a..t, p s))
  have hE_ac : AbsolutelyContinuousOnInterval E a b :=
    (hp_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hΔ_ac : AbsolutelyContinuousOnInterval Δ a b :=
    (absolutelyContinuousOnInterval_slMixedPruferPhase hab.le hw_int μ₂).sub
      (absolutelyContinuousOnInterval_slMixedPruferPhase hab.le hw_int μ₁)
  have hΦ_ac := ac_mul hE_ac hΔ_ac
  have hΦ_deriv : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ E s * Δ s) (E t * (μ₂ - μ₁) * w t * Real.cos (θ₁ t) ^ 2) t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hp_ii,
      ae_uIoc_of_ae_restrict_Icc hab.le (ae_hasDerivAt_slMixedPruferPhase hab.le hw_int μ₁),
      ae_uIoc_of_ae_restrict_Icc hab.le (ae_hasDerivAt_slMixedPruferPhase hab.le hw_int μ₂)]
      with t htp ht1 ht2 hmem
    have hdE : HasDerivAt E (E t * (-p t)) t :=
      (htp (uIoc_subset_uIcc hmem) a left_mem_uIcc).neg.exp
    have hdΔ : HasDerivAt Δ (slMixedPruferPhaseRHS w μ₂ t (θ₂ t) -
      slMixedPruferPhaseRHS w μ₁ t (θ₁ t)) t :=
      (ht2 hmem).sub (ht1 hmem)
    refine (hdE.mul hdΔ).congr_deriv ?_
    have hbm := hβ_mul t
    simp only [slMixedPruferPhaseRHS_apply, p, Δ] at hbm ⊢
    linear_combination E t * (1 - μ₂ * w t) * (-hbm) +
      E t * μ₂ * w t * Real.sin_sq_add_cos_sq (θ₂ t) -
      E t * μ₂ * w t * Real.sin_sq_add_cos_sq (θ₁ t)
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_deriv
  have hΦa : E a * Δ a = 0 := by simp [Δ, θ₁, θ₂]
  rw [hΦa, sub_zero] at hftc
  have hcont_cos : ContinuousWithinAt (fun t ↦ Real.cos (θ₁ t)) (Icc a b) a :=
    Real.continuous_cos.continuousAt.comp_continuousWithinAt
      (hθ₁_cont a (left_mem_Icc.mpr hab.le))
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (θ₁ a) := by
    rw [show θ₁ a = 0 from slMixedPruferPhase_initial w a b μ₁, Real.cos_zero]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hcont_cos.eventually (Ioi_mem_nhds hcos_gt)))
  let c : ℝ := min b (a + δ / 2)
  have hac : a < c := lt_min hab (by linarith)
  have hcb : c ≤ b := min_le_left _ _
  let rhs : ℝ → ℝ := fun t ↦ E t * (μ₂ - μ₁) * w t * Real.cos (θ₁ t) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := uIcc_of_le hab.le ▸ hE_ac.continuousOn
  have hrhs_int : IntegrableOn rhs (Icc a b) :=
    Integrable.congr (integrableOn_mul_continuousOn_Icc hw_int
      (fun t ht ↦ ((hE_cont t ht).mul
        (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ μ₂ - μ₁) (Icc a b) t)).mul
        ((Real.continuous_cos.continuousAt.comp_continuousWithinAt (hθ₁_cont t ht)).pow 2)))
      (Eventually.of_forall fun t ↦ by
        simp only [rhs, θ₁, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]; ring)
  have hi1 := intervalIntegrable_of_integrableOn_sub hrhs_int
    (left_mem_Icc.mpr hab.le) ⟨hac.le, hcb⟩ hac.le
  have hi2 := intervalIntegrable_of_integrableOn_sub hrhs_int
    ⟨hac.le, hcb⟩ (right_mem_Icc.mpr hab.le) hcb
  have hpos1 : 0 < ∫ t in a..c, rhs t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi1 (fun t ht ↦ ?_) hac
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, min_le_right b (a + δ / 2)]
    have hcos_pos : 1 / 2 < Real.cos (θ₁ t) := hball hdist ⟨ht.1.le, ht.2.le.trans hcb⟩
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hlt))
      (hw_pos t ⟨ht.1, ht.2.trans_le hcb⟩)) (sq_pos_of_pos (by linarith))
  have hnn2 : 0 ≤ ∫ t in c..b, rhs t := by
    rw [intervalIntegral.integral_of_le hcb]
    refine setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_pos.mpr hlt).le)
      (hw_pos t ⟨hac.trans ht.1, ht.2⟩).le) (sq_nonneg _)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < E b * Δ b) (Real.exp_pos _).le)

end PruferShooting

/-! ### Angle-rescaling diffeomorphism and Atkinson–Mingarelli Weyl asymptotics -/

section AngleRescaleAndWeyl

private noncomputable def slAngleRescaleDeriv (ν s : ℝ) : ℝ :=
  ν / (ν ^ 2 * Real.cos s ^ 2 + Real.sin s ^ 2)

private lemma slAngleRescaleDenom_pos {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    0 < ν ^ 2 * Real.cos s ^ 2 + Real.sin s ^ 2 := by
  have hm : 0 < min (ν ^ 2) 1 := lt_min (sq_pos_of_pos hν) zero_lt_one
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (ν ^ 2) 1) (sq_nonneg (Real.cos s))
  have h2 := mul_le_of_le_one_left (sq_nonneg (Real.sin s)) (min_le_right (ν ^ 2) 1)
  nlinarith [Real.sin_sq_add_cos_sq s]

private lemma continuous_slAngleRescaleDeriv {ν : ℝ} (hν : 0 < ν) :
    Continuous (slAngleRescaleDeriv ν) :=
  continuous_const.div
    ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
    fun s ↦ (slAngleRescaleDenom_pos hν s).ne'

private noncomputable def slAngleRescale (ν θ : ℝ) : ℝ := ∫ s in (0 : ℝ)..θ, slAngleRescaleDeriv ν s

private lemma slAngleRescale_zero (ν : ℝ) : slAngleRescale ν 0 = 0 := intervalIntegral.integral_same

private lemma hasDerivAt_slAngleRescale {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (slAngleRescale ν) (slAngleRescaleDeriv ν θ) θ := by
  have hc := continuous_slAngleRescaleDeriv hν
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

private lemma contDiff_slAngleRescale {ν : ℝ} (hν : 0 < ν) : ContDiff ℝ 1 (slAngleRescale ν) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_zero]
  exact ⟨fun θ ↦ (hasDerivAt_slAngleRescale hν θ).differentiableAt, by simp,
    (continuous_slAngleRescaleDeriv hν).congr fun θ ↦ (hasDerivAt_slAngleRescale hν θ).deriv.symm⟩

private lemma strictMono_slAngleRescale {ν : ℝ} (hν : 0 < ν) : StrictMono (slAngleRescale ν) :=
  strictMono_of_deriv_pos fun θ ↦
    (hasDerivAt_slAngleRescale hν θ).deriv ▸ div_pos hν (slAngleRescaleDenom_pos hν θ)

private lemma slAngleRescale_neg {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    slAngleRescale ν (-θ) = -slAngleRescale ν θ := by
  let g : ℝ → ℝ := fun x ↦ slAngleRescale ν x + slAngleRescale ν (-x)
  have hdg : ∀ x, HasDerivAt g 0 x := fun x ↦
    ((hasDerivAt_slAngleRescale hν x).add ((hasDerivAt_slAngleRescale hν (-x)).comp x
      (hasDerivAt_id x).neg)).congr_deriv (by simp [slAngleRescaleDeriv])
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hdg x).differentiableAt)
    (fun x ↦ (hdg x).deriv) θ 0
  linarith [show g θ = 0 from hconst.trans (by simp [g, slAngleRescale_zero])]

private lemma slAngleRescale_eq_arctan_on_Ioo {ν : ℝ} (hν : 0 < ν) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    slAngleRescale ν θ = Real.arctan (Real.tan θ / ν) := by
  let d : ℝ → ℝ := fun x ↦ slAngleRescale ν x - Real.arctan (Real.tan x / ν)
  have hdd : ∀ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivWithinAt d 0
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) x := fun x hx ↦ by
    have hcx := Real.cos_pos_of_mem_Ioo hx
    have harc := (Real.hasDerivAt_arctan (Real.tan x / ν)).comp x
      ((Real.hasDerivAt_tan_of_mem_Ioo hx).div_const ν)
    refine ((hasDerivAt_slAngleRescale hν x).sub harc).hasDerivWithinAt.congr_deriv ?_
    rw [slAngleRescaleDeriv, Real.tan_eq_sin_div_cos]
    field_simp [hν.ne', hcx.ne', (slAngleRescaleDenom_pos hν x).ne']; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx ↦ hdd x hx) (fun _ _ ↦ by simp) (convex_Ioo _ _) h0_mem hθ
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  linarith [hnorm, show d 0 = 0 by simp [d, slAngleRescale_zero]]

private lemma slAngleRescale_pi_div_two {ν : ℝ} (hν : 0 < ν) :
    slAngleRescale ν (Real.pi / 2) = Real.pi / 2 := by
  have hneBot : (𝓝[<] (Real.pi / 2)).NeBot := nhdsLT_neBot (Real.pi / 2)
  have ht1 := ((contDiff_slAngleRescale hν).continuous.tendsto (Real.pi / 2)).mono_left
    (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
  have ht_arc : Tendsto (fun x ↦ Real.arctan (Real.tan x / ν)) (𝓝[<] (Real.pi / 2))
      (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))).comp
      (Real.tendsto_tan_pi_div_two.atTop_div_const hν)
  refine @tendsto_nhds_unique _ _ _ _ _ _ _ _ hneBot ht1 (ht_arc.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
    with x hx using (slAngleRescale_eq_arctan_on_Ioo hν hx).symm

private lemma slAngleRescale_add_pi {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    slAngleRescale ν (θ + Real.pi) = slAngleRescale ν θ + Real.pi := by
  let p : ℝ → ℝ := fun x ↦ slAngleRescale ν (x + Real.pi) - slAngleRescale ν x
  have hdp : ∀ x, HasDerivAt p 0 x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ slAngleRescale ν (y + Real.pi))
        (slAngleRescaleDeriv ν (x + Real.pi) * 1) x :=
      ((hasDerivAt_slAngleRescale hν (x + Real.pi)).comp x
        ((hasDerivAt_id x).add_const Real.pi)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (h1.sub (hasDerivAt_slAngleRescale hν x)).congr_deriv
      (by simp [slAngleRescaleDeriv, Real.cos_add_pi, Real.sin_add_pi])
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hdp x).differentiableAt)
    (fun x ↦ (hdp x).deriv) θ (-(Real.pi / 2))
  have hp0 : p (-(Real.pi / 2)) = Real.pi := by
    dsimp only [p]; rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
      slAngleRescale_neg hν (Real.pi / 2), slAngleRescale_pi_div_two hν]; ring
  linarith [hconst.trans hp0]

private lemma slAngleRescale_sub_periodic {ν : ℝ} (hν : 0 < ν) (θ : ℝ) (k : ℤ) :
    slAngleRescale ν (θ + k * Real.pi) - (θ + k * Real.pi) = slAngleRescale ν θ - θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    have ih' : slAngleRescale ν (θ + (n : ℝ) * Real.pi) - (θ + (n : ℝ) * Real.pi) =
        slAngleRescale ν θ - θ := by simpa only [Int.cast_natCast] using ih
    rw [show θ + ((n : ℝ) + 1) * Real.pi = (θ + (n : ℝ) * Real.pi) + Real.pi by ring,
      slAngleRescale_add_pi hν]; linarith
  | pred n ih =>
    push_cast
    have hstep := slAngleRescale_add_pi hν (θ + (-(n : ℝ) - 1) * Real.pi)
    rw [show θ + (-(n : ℝ) - 1) * Real.pi + Real.pi = θ + -(n : ℝ) * Real.pi by ring] at hstep
    have ih' : slAngleRescale ν (θ + -(n : ℝ) * Real.pi) - (θ + -(n : ℝ) * Real.pi) =
        slAngleRescale ν θ - θ := by simpa only [Int.cast_neg, Int.cast_natCast] using ih
    linarith

private lemma abs_slAngleRescale_sub_le_pi_div_two {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    |slAngleRescale ν θ - θ| ≤ Real.pi / 2 := by
  have hbase : ∀ x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      |slAngleRescale ν x - x| ≤ Real.pi / 2 := fun x ⟨hx1, hx2⟩ ↦ by
    have hmono := (strictMono_slAngleRescale hν).monotone
    rcases le_total 0 x with hx0 | hx0
    · have h0 : 0 ≤ slAngleRescale ν x := by simpa only [slAngleRescale_zero] using hmono hx0
      have h1 : slAngleRescale ν x ≤ Real.pi / 2 := by
        simpa only [slAngleRescale_pi_div_two hν] using hmono hx2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · have h0 : slAngleRescale ν x ≤ 0 := by simpa only [slAngleRescale_zero] using hmono hx0
      have h1 : -(Real.pi / 2) ≤ slAngleRescale ν x := by
        have := hmono hx1; rwa [slAngleRescale_neg hν, slAngleRescale_pi_div_two hν] at this
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let k : ℤ := ⌊(θ + Real.pi / 2) / Real.pi⌋; let x : ℝ := θ - k * Real.pi
  have hx_mem : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hfl1 := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((θ + Real.pi / 2) / Real.pi))
    have hfl2 := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((θ + Real.pi / 2) / Real.pi))
    exact ⟨by dsimp only [x, k]; linarith, by dsimp only [x, k]; linarith⟩
  have hper := slAngleRescale_sub_periodic hν x k
  rw [show x + k * Real.pi = θ by dsimp only [x]; ring] at hper
  exact hper.symm ▸ hbase x hx_mem

private lemma abs_slMixedPruferPhase_sub_le_on_subinterval {w : ℝ → ℝ} {a b c d μ α : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hcd : c ≤ d) (hμ : 0 < μ) (hα : 0 < α) :
    |slMixedPruferPhase w a b μ d - slMixedPruferPhase w a b μ c - Real.sqrt μ * α * (d - c)| ≤
      Real.pi + (Real.sqrt μ / α) * ∫ s in c..d, |w s - α ^ 2| := by
  let ν : ℝ := Real.sqrt μ * α
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hν : 0 < ν := mul_pos hsqrt_pos hα
  set θ := slMixedPruferPhase w a b μ; let φ : ℝ → ℝ := fun t ↦ slAngleRescale ν (θ t)
  have hθ_ac_cd : AbsolutelyContinuousOnInterval θ c d :=
    (absolutelyContinuousOnInterval_slMixedPruferPhase hab hw μ).mono
      (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hc.1 hd.2)
  have hφ_ac : AbsolutelyContinuousOnInterval φ c d :=
    hθ_ac_cd.comp_of_contDiffAt fun _ _ ↦ (contDiff_slAngleRescale hν).contDiffAt
  have hφ_deriv : ∀ᵐ t, t ∈ uIoc c d →
      HasDerivAt φ (slAngleRescaleDeriv ν (θ t) * slMixedPruferPhaseRHS w μ t (θ t)) t := by
    rw [uIoc_of_le hcd]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_slMixedPruferPhase hab hw μ)] with t ht hmem
    exact (hasDerivAt_slAngleRescale hν (θ t)).comp t (ht ⟨hc.1.trans hmem.1.le, hmem.2.trans hd.2⟩)
  have hftc := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv
  have hφ_diff : φ d - φ c - ν * (d - c) =
      ∫ t in c..d, (slAngleRescaleDeriv ν (θ t) * slMixedPruferPhaseRHS w μ t (θ t) - ν) := by
    rw [← hftc, ← show (∫ _ in c..d, ν) = ν * (d - c) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← intervalIntegral.integral_sub (hφ_ac.intervalIntegrable_of_ae_hasDerivAt hφ_deriv)
        intervalIntegrable_const]
  have hdom_int : IntervalIntegrable (fun s ↦ (Real.sqrt μ / α) * |w s - α ^ 2|) volume c d :=
    intervalIntegrable_of_integrableOn_sub
      (((hw.sub (continuousOn_const (c := α ^ 2)).integrableOn_Icc).norm).const_mul
        (Real.sqrt μ / α)) hc hd hcd
  have hpt : ∀ᵐ s, s ∈ Ioc c d →
      ‖slAngleRescaleDeriv ν (θ s) * slMixedPruferPhaseRHS w μ s (θ s) - ν‖ ≤
        (Real.sqrt μ / α) * |w s - α ^ 2| := Eventually.of_forall fun s _ ↦ by
    rw [Real.norm_eq_abs, slAngleRescaleDeriv, slMixedPruferPhaseRHS_apply]
    have hden := slAngleRescaleDenom_pos hν (θ s)
    have halg : ν / (ν ^ 2 * Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) *
        (Real.sin (θ s) ^ 2 + μ * w s * Real.cos (θ s) ^ 2) - ν =
        ((Real.sqrt μ * (w s - α ^ 2)) / α) *
          ((ν ^ 2 * Real.cos (θ s) ^ 2) / (ν ^ 2 * Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2)) := by
      have hν2 : ν ^ 2 = μ * α ^ 2 := by dsimp only [ν]; rw [mul_pow, Real.sq_sqrt hμ.le]
      have hden' : μ * α ^ 2 * Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 := hν2 ▸ hden.ne'
      rw [hν2]; field_simp [hden', hα.ne']; dsimp only [ν]; ring
    rw [halg, abs_mul, abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hα]
    have hfrac_le : |ν ^ 2 * Real.cos (θ s) ^ 2 /
        (ν ^ 2 * Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le)]
      exact (div_le_one hden).mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact (mul_le_of_le_one_right (by positivity) hfrac_le).trans_eq (by ring)
  have hφ_err : |φ d - φ c - ν * (d - c)| ≤ (Real.sqrt μ / α) * ∫ s in c..d, |w s - α ^ 2| := by
    rw [← Real.norm_eq_abs, hφ_diff]
    exact (intervalIntegral.norm_integral_le_of_norm_le hcd hpt hdom_int).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  have hb1 := abs_slAngleRescale_sub_le_pi_div_two hν (θ d)
  have hb2 := abs_slAngleRescale_sub_le_pi_div_two hν (θ c)
  have h1 := abs_add_le (-(φ d - θ d) + (φ c - θ c)) (φ d - φ c - ν * (d - c))
  have h2 := abs_add_le (-(φ d - θ d)) (φ c - θ c); rw [abs_neg] at h2
  have heq : θ d - θ c - ν * (d - c) =
      -(φ d - θ d) + (φ c - θ c) + (φ d - φ c - ν * (d - c)) := by ring
  dsimp only [φ, ν] at heq h1 h2 hb1 hb2 hφ_err ⊢; linarith [heq ▸ h1]

/-- Square-root integrability `√w ∈ L¹([a, b])` whenever `w ∈ L¹([a, b])`. -/
theorem integrableOn_sqrt_of_integrableOn {w : ℝ → ℝ} {a b : ℝ} (hw : IntegrableOn w (Icc a b)) :
    IntegrableOn (fun t ↦ Real.sqrt (w t)) (Icc a b) := by
  refine ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.add hw.norm).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable) ?_
  filter_upwards with t; change ‖Real.sqrt (w t)‖ ≤ 1 + ‖w t‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  rcases le_or_gt (w t) 0 with h0 | h0
  · rw [Real.sqrt_eq_zero_of_nonpos h0]; positivity
  · nlinarith [sq_nonneg (Real.sqrt (w t) - 1), Real.sq_sqrt h0.le, le_abs_self (w t)]

private lemma abs_sqrt_sub_sqrt_le {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 < η) :
    |Real.sqrt x - Real.sqrt y| ≤ η / 2 + |x - y| / (2 * η) := by
  have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [sq_abs]; rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sq_sqrt hx, Real.sq_sqrt hy,
        Real.sqrt_le_sqrt hxy]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sq_sqrt hx, Real.sq_sqrt hy,
        Real.sqrt_le_sqrt hyx]
  have hgoal : 2 * η * |Real.sqrt x - Real.sqrt y| ≤ η ^ 2 + |x - y| := by
    nlinarith [sq_nonneg (|Real.sqrt x - Real.sqrt y| - η)]
  calc |Real.sqrt x - Real.sqrt y|
    _ = (2 * η * |Real.sqrt x - Real.sqrt y|) / (2 * η) := by field_simp [hη.ne']
    _ ≤ (η ^ 2 + |x - y|) / (2 * η) := div_le_div_of_nonneg_right hgoal (by positivity)
    _ = η / 2 + |x - y| / (2 * η) := by field_simp [hη.ne']

private lemma exists_clamped_continuous_approx_weight {w : ℝ → ℝ} {a b η δ : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_nn : ∀ t ∈ Ioo a b, 0 ≤ w t)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ (∀ t, η ^ 2 ≤ q t) ∧
      (∫ t in a..b, |w t - q t|) ≤ η ^ 2 * (b - a) + δ ∧
      |(∫ t in a..b, Real.sqrt (q t)) - ∫ t in a..b, Real.sqrt (w t)| ≤
        η * (b - a) + δ / (2 * η) := by
  have hw_ind : Integrable ((Icc a b).indicator w) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hw_int
  obtain ⟨g, hg_supp, hg_err, hg_cont, -⟩ := hw_ind.exists_hasCompactSupport_integral_sub_le hδ
  have hwg_int : IntegrableOn (fun t ↦ |w t - g t|) (Icc a b) :=
    (hw_int.sub hg_cont.continuousOn.integrableOn_Icc).norm
  have hwg_le : (∫ t in a..b, |w t - g t|) ≤ δ := by
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_congr_fun measurableSet_Ioc
      (g := fun t ↦ ‖(Icc a b).indicator w t - g t‖) fun t ht ↦ by
      simp only [Set.indicator_of_mem (Ioc_subset_Icc_self ht), Real.norm_eq_abs]]
    exact (setIntegral_le_integral
      (hw_ind.sub (hg_cont.integrable_of_hasCompactSupport hg_supp)).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hg_err
  let q : ℝ → ℝ := fun t ↦ max (g t) (η ^ 2)
  have hq_cont : Continuous q := hg_cont.max continuous_const
  have hwq_ae : ∀ᵐ t ∂volume.restrict (Icc a b), |w t - q t| ≤ η ^ 2 + |w t - g t| := by
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : |w t - max (w t) (η ^ 2)| ≤ η ^ 2 := by
      rcases le_total (w t) (η ^ 2) with hle | hge
      · rw [max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hw_nn t ht]
      · rw [max_eq_left hge, sub_self, abs_zero]; positivity
    exact (by rw [show w t - q t =
      (w t - max (w t) (η ^ 2)) + (max (w t) (η ^ 2) - max (g t) (η ^ 2)) by dsimp [q]; ring] :
      |w t - q t| = _).trans_le ((abs_add_le _ _).trans
      (add_le_add h1 (abs_max_sub_max_le_abs (w t) (g t) (η ^ 2))))
  have hwq_int : IntegrableOn (fun t ↦ |w t - q t|) (Icc a b) :=
    (hw_int.sub hq_cont.continuousOn.integrableOn_Icc).norm
  have hwq_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hwq_int
  have hwg_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hwg_int
  have hwq_le : (∫ t in a..b, |w t - q t|) ≤ η ^ 2 * (b - a) + δ := by
    have h1 := intervalIntegral.integral_mono_ae_restrict hab.le hwq_ii
      (intervalIntegrable_const.add hwg_ii) hwq_ae
    rw [intervalIntegral.integral_add intervalIntegrable_const hwg_ii,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at h1; linarith
  refine ⟨q, hq_cont, fun _ ↦ le_max_right _ _, hwq_le, ?_⟩
  have hsw_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
    (integrableOn_sqrt_of_integrableOn hw_int)
  have hα_cont : Continuous (fun t ↦ Real.sqrt (q t)) := Real.continuous_sqrt.comp hq_cont
  rw [← intervalIntegral.integral_sub (hα_cont.intervalIntegrable a b) hsw_ii, ← Real.norm_eq_abs]
  have hpt : ∀ᵐ t, t ∈ Ioc a b →
      ‖Real.sqrt (q t) - Real.sqrt (w t)‖ ≤ η / 2 + |w t - q t| / (2 * η) := by
    have hioo : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ w t := by
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hw_nn t ht
    rw [ae_restrict_iff' measurableSet_Ioc] at hioo
    filter_upwards [hioo] with t ht hmem; rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_sqrt_sub_sqrt_le (ht hmem) (le_trans (sq_nonneg η) (le_max_right _ _)) hη
  calc ‖∫ t in a..b, (Real.sqrt (q t) - Real.sqrt (w t))‖
    _ ≤ ∫ t in a..b, (η / 2 + |w t - q t| / (2 * η)) :=
        intervalIntegral.norm_integral_le_of_norm_le hab.le hpt
          (intervalIntegrable_const.add (hwq_ii.div_const (2 * η)))
    _ = (η / 2) * (b - a) + (∫ t in a..b, |w t - q t|) / (2 * η) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hwq_ii.div_const _),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
          intervalIntegral.integral_div]
    _ ≤ (η / 2) * (b - a) + (η ^ 2 * (b - a) + δ) / (2 * η) := by gcongr
    _ = η * (b - a) + δ / (2 * η) := by field_simp [hη.ne']; ring

/-- **Atkinson–Mingarelli step-function Weyl asymptotic for the Carathéodory Prüfer phase.**
For `a < b` and `w ∈ L¹([a, b])` nonnegative on `(a, b)`,
`θ_μ(b) / √μ → ∫ t in a..b, √(w t)` as `μ → +∞`. -/
theorem tendsto_slMixedPruferPhase_div_sqrt_atTop {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_nn : ∀ t ∈ Ioo a b, 0 ≤ w t) :
    Tendsto (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b / Real.sqrt μ)
      atTop (𝓝 (∫ t in a..b, Real.sqrt (w t))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  let η : ℝ := ε / (8 * (b - a))
  have hη : 0 < η := div_pos hε (by positivity)
  let D_δ : ℝ := (b - a) + 1 / (2 * η) + (1 + (b - a)) / η
  have hden_δ : 0 < D_δ := by positivity
  let δ : ℝ := min 1 ((ε / 8) / D_δ)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) hden_δ)
  have hδ_err : δ * (b - a) + δ / (2 * η) + δ * (1 + (b - a)) / η ≤ ε / 8 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 ((ε / 8) / D_δ)) hden_δ.le
    rw [div_mul_cancel₀ _ hden_δ.ne'] at hmul
    linarith [show δ * (b - a) + δ / (2 * η) + δ * (1 + (b - a)) / η = δ * D_δ by
      dsimp only [D_δ]; ring]
  obtain ⟨q, hq_cont, hq_ge, hwq_le, hsqrt_diff_le⟩ :=
    exists_clamped_continuous_approx_weight hab hw_int hw_nn hη hδ
  let α_fn : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
  have hα_cont : Continuous α_fn := Real.continuous_sqrt.comp hq_cont
  have hα_ge (t : ℝ) : η ≤ α_fn t :=
    (Real.sqrt_sq hη.le).symm.trans_le (Real.sqrt_le_sqrt (hq_ge t))
  have hwq_int : IntegrableOn (fun t ↦ |w t - q t|) (Icc a b) :=
    (hw_int.sub hq_cont.continuousOn.integrableOn_Icc).norm
  obtain ⟨r₁, hr₁, huc_q⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hq_cont.continuousOn) δ hδ
  obtain ⟨r₂, hr₂, huc_α⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hα_cont.continuousOn) δ hδ
  have hr₀ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((b - a) / min r₁ r₂)
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_z : (m : ℝ) = 0 := by simp [Nat.le_zero.mp hm0]
    linarith [div_pos hba hr₀]
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hstep_lt : (b - a) / (m : ℝ) < min r₁ r₂ := (div_lt_iff₀ hm_pos_r).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hr₀).mp hm_gt)
  let node : ℕ → ℝ := fun k ↦ a + (k : ℝ) / (m : ℝ) * (b - a)
  have hnode_0 : node 0 = a := by simp [node]
  have hnode_m : node m = b := by
    dsimp only [node]; rw [div_self hm_pos_r.ne', one_mul, add_sub_cancel]
  have hnode_le {k : ℕ} (hk : k ≤ m) : node k ∈ Icc a b := by
    have hk0 : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hk1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos_r).mpr (Nat.cast_le.mpr hk)
    exact ⟨by dsimp only [node]; nlinarith, by dsimp only [node]; nlinarith⟩
  have hnode_step (k : ℕ) : node (k + 1) - node k = (b - a) / (m : ℝ) := by
    dsimp only [node]; push_cast; field_simp [hm_pos_r.ne']; ring
  have hnode_mono (k : ℕ) : node k ≤ node (k + 1) :=
    by linarith [hnode_step k, div_pos hba hm_pos_r]
  let S : ℝ := ∑ k ∈ Finset.range m, α_fn (node k) * (node (k + 1) - node k)
  have hS_err : |S - ∫ t in a..b, α_fn t| ≤ δ * (b - a) := by
    have hsplit : (∫ t in a..b, α_fn t) =
        ∑ k ∈ Finset.range m, ∫ t in node k..node (k + 1), α_fn t := by
      rw [← hnode_0, ← hnode_m]
      exact (intervalIntegral.sum_integral_adjacent_intervals
        fun k _ ↦ hα_cont.intervalIntegrable _ _).symm
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ δ * ((b - a) / (m : ℝ))) fun k hk ↦ ?_).trans_eq ?_)
    · have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      rw [show α_fn (node k) * (node (k + 1) - node k) =
        ∫ _t in node k..node (k + 1), α_fn (node k) by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
        ← intervalIntegral.integral_sub intervalIntegrable_const (hα_cont.intervalIntegrable _ _),
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le (hnode_mono k)
        (Eventually.of_forall fun t ht ↦ ?_) (intervalIntegrable_const (c := δ))).trans_eq ?_
      · have hdist : dist (node k) t < r₂ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
          exact (by linarith [ht.2, hnode_step k] : t - node k ≤ (b - a) / (m : ℝ)).trans_lt
            (hstep_lt.trans_le (min_le_right _ _))
        exact (Real.dist_eq (α_fn (node k)) (α_fn t) ▸
          huc_α (node k) (hnode_le (Nat.le_of_succ_le hkm)) t
            ⟨(hnode_le (Nat.le_of_succ_le hkm)).1.trans ht.1.le,
              ht.2.trans (hnode_le hkm).2⟩ hdist).le
      · rw [intervalIntegral.integral_const, smul_eq_mul, hnode_step k, mul_comm]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos_r.ne']
  refine ⟨max 1 (((4 * (m : ℝ) * Real.pi) / ε) ^ 2), fun μ hμM ↦ ?_⟩
  have hμ : 0 < μ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hμM)
  have hsqrt_μ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hmp_le : (m : ℝ) * Real.pi / Real.sqrt μ ≤ ε / 4 := by
    have hge : (4 * (m : ℝ) * Real.pi) / ε ≤ Real.sqrt μ :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt ((le_max_right _ _).trans hμM))
    rw [div_le_iff₀ hsqrt_μ]; linarith [(div_le_iff₀ hε).mp hge]
  have htel : slMixedPruferPhase w a b μ b - Real.sqrt μ * S =
      ∑ k ∈ Finset.range m, (slMixedPruferPhase w a b μ (node (k + 1)) -
        slMixedPruferPhase w a b μ (node k) -
        Real.sqrt μ * α_fn (node k) * (node (k + 1) - node k)) := by
    have hsum1 := Finset.sum_range_sub (fun k ↦ slMixedPruferPhase w a b μ (node k)) m
    rw [hnode_m, hnode_0, slMixedPruferPhase_initial, sub_zero] at hsum1
    rw [← hsum1, show Real.sqrt μ * S = ∑ k ∈ Finset.range m,
      Real.sqrt μ * α_fn (node k) * (node (k + 1) - node k) by
        dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Finset.sum_sub_distrib]
  have hpanel_sum : |slMixedPruferPhase w a b μ b - Real.sqrt μ * S| ≤
      (m : ℝ) * Real.pi + (Real.sqrt μ / η) * (η ^ 2 * (b - a) + δ * (1 + (b - a))) := by
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun k ↦ Real.pi + (Real.sqrt μ / η) *
        ((∫ s in node k..node (k + 1), |w s - q s|) + δ * ((b - a) / (m : ℝ))))
        fun k hk ↦ ?_).trans ?_)
    · have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hαk : 0 < α_fn (node k) := hη.trans_le (hα_ge (node k))
      have hstep := abs_slMixedPruferPhase_sub_le_on_subinterval hab.le hw_int
        (hnode_le (Nat.le_of_succ_le hkm)) (hnode_le hkm) (hnode_mono k) hμ hαk
      have hi_lhs := intervalIntegrable_of_integrableOn_sub
        ((hw_int.sub (continuousOn_const (c := α_fn (node k) ^ 2)).integrableOn_Icc).norm)
        (hnode_le (Nat.le_of_succ_le hkm)) (hnode_le hkm) (hnode_mono k)
      have hi_wq := intervalIntegrable_of_integrableOn_sub hwq_int
        (hnode_le (Nat.le_of_succ_le hkm)) (hnode_le hkm) (hnode_mono k)
      have hint_w_α : (∫ s in node k..node (k + 1), |w s - α_fn (node k) ^ 2|) ≤
          (∫ s in node k..node (k + 1), |w s - q s|) + δ * ((b - a) / (m : ℝ)) := by
        have hle_int := intervalIntegral.integral_mono_on (hnode_mono k) hi_lhs
          (hi_wq.add (intervalIntegrable_const (c := δ))) fun s hs ↦ by
            rw [Real.sq_sqrt (le_trans (sq_nonneg η) (hq_ge (node k)))]
            have hdist : dist s (node k) < r₁ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
              exact (by linarith [hs.2, hnode_step k] : s - node k ≤ (b - a) / (m : ℝ)).trans_lt
                (hstep_lt.trans_le (min_le_left _ _))
            have hqs : |q s - q (node k)| ≤ δ := (Real.dist_eq (q s) (q (node k)) ▸
              huc_q s ⟨(hnode_le (Nat.le_of_succ_le hkm)).1.trans hs.1,
                hs.2.trans (hnode_le hkm).2⟩ (node k)
                (hnode_le (Nat.le_of_succ_le hkm)) hdist).le
            exact (by rw [show w s - q (node k) = (w s - q s) + (q s - q (node k)) by ring] :
              |w s - q (node k)| = _).trans_le ((abs_add_le _ _).trans (by linarith))
        rwa [intervalIntegral.integral_add hi_wq (intervalIntegrable_const (c := δ)),
          intervalIntegral.integral_const, smul_eq_mul, hnode_step k, mul_comm _ δ] at hle_int
      have hint_nn : 0 ≤ ∫ s in node k..node (k + 1), |w s - α_fn (node k) ^ 2| :=
        intervalIntegral.integral_nonneg (hnode_mono k) fun _ _ ↦ abs_nonneg _
      have hdiv_le : Real.sqrt μ / α_fn (node k) ≤ Real.sqrt μ / η :=
        div_le_div_of_nonneg_left hsqrt_μ.le hη (hα_ge (node k))
      have hm1 := mul_le_mul_of_nonneg_right hdiv_le hint_nn
      have hm2 := mul_le_mul_of_nonneg_left hint_w_α (div_nonneg hsqrt_μ.le hη.le)
      linarith
    · have hadj : (∑ k ∈ Finset.range m, ∫ s in node k..node (k + 1), |w s - q s|) =
          ∫ s in a..b, |w s - q s| := by
        rw [← hnode_0, ← hnode_m]
        exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          intervalIntegrable_of_integrableOn_sub hwq_int
            (hnode_le hk.le) (hnode_le hk) (hnode_mono k)
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hadj, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hm_pos_r.ne']
      have h1 : (∫ s in a..b, |w s - q s|) + δ * (b - a) ≤ η ^ 2 * (b - a) + δ * (1 + (b - a)) :=
        by linarith
      linarith [mul_le_mul_of_nonneg_left h1 (div_nonneg hsqrt_μ.le hη.le)]
  have hdiv_err : |slMixedPruferPhase w a b μ b / Real.sqrt μ - S| ≤
      (m : ℝ) * Real.pi / Real.sqrt μ + η * (b - a) + δ * (1 + (b - a)) / η := by
    rw [show slMixedPruferPhase w a b μ b / Real.sqrt μ - S =
      (slMixedPruferPhase w a b μ b - Real.sqrt μ * S) / Real.sqrt μ by field_simp [hsqrt_μ.ne'],
      abs_div, abs_of_pos hsqrt_μ]
    exact (div_le_div_of_nonneg_right hpanel_sum hsqrt_μ.le).trans_eq
      (by field_simp [hsqrt_μ.ne', hη.ne']; ring)
  have hη_ba : η * (b - a) = ε / 8 := by dsimp only [η]; field_simp [hba.ne']
  rw [Real.dist_eq, show slMixedPruferPhase w a b μ b / Real.sqrt μ -
    (∫ t in a..b, Real.sqrt (w t)) =
    (slMixedPruferPhase w a b μ b / Real.sqrt μ - S) + (S - ∫ t in a..b, α_fn t) +
      ((∫ t in a..b, α_fn t) - ∫ t in a..b, Real.sqrt (w t)) by ring]
  linarith [abs_add_le ((slMixedPruferPhase w a b μ b / Real.sqrt μ - S) +
    (S - ∫ t in a..b, α_fn t))
    ((∫ t in a..b, α_fn t) - ∫ t in a..b, Real.sqrt (w t)),
    abs_add_le (slMixedPruferPhase w a b μ b / Real.sqrt μ - S) (S - ∫ t in a..b, α_fn t)]
end AngleRescaleAndWeyl

/-! ### Unit-interval Prüfer phase and nonpositive-parameter benchmarks -/

/-- Explicit Prüfer shooting phase `θ_1(t) = t` on `[0, 1]` for `w ≡ 1` and `μ = 1`. -/
theorem slMixedPruferPhase_const_one_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slMixedPruferPhase (fun _ ↦ 1) 0 1 1 t = t := by
  have hw : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := continuousOn_const.integrableOn_Icc
  rw [slMixedPruferPhase_eq_forwardSol zero_le_one hw 1]
  refine ((isCaratheodoryLipschitzOn_slMixedPruferPhaseRHS zero_le_one hw
    1).eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_id (fun s _ ↦ ?_) ht).symm
  simp [slMixedPruferPhaseRHS_apply, Real.sin_sq_add_cos_sq]

/-- Unit-interval Weyl phase asymptotic `θ_μ(1) / √μ → 1` as `μ → +∞` for `w ≡ 1`. -/
theorem tendsto_slMixedPruferPhase_const_one_div_sqrt_atTop :
    Tendsto (fun μ : ℝ ↦ slMixedPruferPhase (fun _ ↦ 1) 0 1 μ 1 / Real.sqrt μ) atTop (𝓝 1) := by
  simpa using tendsto_slMixedPruferPhase_div_sqrt_atTop zero_lt_one
    (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc fun _ _ ↦ zero_le_one

/-- **Sharpness of `λ > 0` on `[0, 1]`**: for `λ ≤ 0`, there is no nontrivial `C²([0, 1])` solution
of `-λ y''(t) = y(t)` on `(0, 1)` with `y'(0) = 0` and `y(1) = 0`. -/
theorem not_exists_nontrivial_contDiffOn_slMixed_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, -lam * deriv (deriv y) t = y t) ∧
      derivWithin y (Icc 0 1) 0 = 0 ∧ y 1 = 0 ∧ ¬ EqOn y 0 (Icc 0 1) := by
  rintro ⟨y, hy2, hode, hy0, hy1, hne⟩
  have huniq := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hy1_cd : ContDiffOn ℝ 1 y (Icc 0 1) := hy2.of_le (by norm_num)
  let y' : ℝ → ℝ := derivWithin y (Icc 0 1)
  have hy'1_cd : ContDiffOn ℝ 1 y' (Icc 0 1) :=
    ((contDiffOn_succ_iff_derivWithin huniq).mp
      (show ContDiffOn ℝ (1 + 1) y (Icc 0 1) from hy2)).2.2
  have hac_of_cd1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Icc 0 1) →
      AbsolutelyContinuousOnInterval f 0 1 := fun {f} hf ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_derivWithin huniq le_rfl)
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (max M 0)) ?_
    rw [uIcc_of_le zero_le_one]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 1)
      (fun t ht ↦ (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt) fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
    exact (hM t ht).trans (le_max_left M 0)
  refine hne (eqOn_zero_of_nonpos_slMixed zero_lt_one
    (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc (fun _ _ ↦ zero_lt_one) hlam
    (hac_of_cd1 hy1_cd) (hac_of_cd1 hy'1_cd)
    (fun t ht ↦ (hy1_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt) hy0 hy1
    (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc ?_))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine ⟨deriv (deriv y) t, ?_, by simp [hode t ht]⟩
  have hdd := ((hy'1_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
    (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have heq : y' =ᶠ[𝓝 t] deriv y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact ((hy1_cd.differentiableOn one_ne_zero u
      (Ioo_subset_Icc_self hu)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv.symm
  exact (hdd.congr_of_eventuallyEq heq.symm).deriv ▸ hdd

end ODE
