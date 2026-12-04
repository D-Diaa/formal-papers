/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.SecondVariation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open-Domain Euler–Lagrange Equation, Beltrami Identity, and Witnesses

Open-domain Du Bois-Reymond Euler–Lagrange theory, momentum conservation for ignorable
coordinates, the Beltrami identity for autonomous Lagrangians on open subsets
`U ⊆ ℝ × ℝ × ℝ`, and concrete non-vacuity and sharpness witnesses on `[0, 1]`.

## Main declarations

* `VariationalCalculus.eulerLagrange_integrated_of_firstVariation_eq_zero_on`,
  `VariationalCalculus.eulerLagrange_iff_firstVariation_eq_zero_on`,
  `VariationalCalculus.eulerLagrange_derivWithin_iff_firstVariation_eq_zero_on`,
  `VariationalCalculus.const_momentum_of_ignorable_coord`,
  `VariationalCalculus.const_momentum_of_ignorable_coord_of_firstVariation_eq_zero`,
  `VariationalCalculus.beltrami_const_of_x_indep`,
  `VariationalCalculus.beltrami_const_of_firstVariation_eq_zero`,
  `VariationalCalculus.beltrami_const_of_contDiffOn`: open-domain Euler–Lagrange and Beltrami
  theory.
* `VariationalCalculus.strict_local_min_dirichlet_witness`,
  `VariationalCalculus.saddle_cubic_witness`,
  `VariationalCalculus.open_domain_reciprocal_quadratic_witness`,
  `VariationalCalculus.open_domain_beltrami_extremal_witness`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

open TauCeti

namespace VariationalCalculus

/-! ### 1. Open-Domain Euler–Lagrange Equation, Ignorable Coordinates, and Beltrami Identity -/

section EulerLagrangeAndBeltrami

private lemma jet_continuousOn_Icc {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ContinuousOn (fun x ↦ (x, u x, derivWithin u (Icc a b) x)) (Icc a b) :=
  continuousOn_id.prodMk
    (hu.continuousOn.prodMk (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..t, f s) (f x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

private lemma integral_mul_derivWithin_eq_sub {F h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    (∫ x in a..b, derivWithin F (Icc a b) x * h x) =
      F b * h b - F a * h a - ∫ x in a..b, F x * derivWithin h (Icc a b) x := by
  have hu := uniqueDiffOn_Icc hab
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun s ↦ F s * h s)
      (derivWithin F (Icc a b) x * h x + F x * derivWithin h (Icc a b) x) x := fun x hx ↦
    (((hF.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.mul
      (hh.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
  have hint₁ : IntervalIntegrable (fun x ↦ derivWithin F (Icc a b) x * h x) volume a b :=
    ((hF.continuousOn_derivWithin hu le_rfl).mul hh.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun x ↦ F x * derivWithin h (Icc a b) x) volume a b :=
    (hF.continuousOn.mul (hh.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF.continuousOn.mul hh.continuousOn) hderiv (hint₁.add hint₂)
  simp only [Pi.mul_apply, intervalIntegral.integral_add hint₁ hint₂] at hsum
  linarith

private lemma isConstOn_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a := fun x hx ↦
  (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hd s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)]; simp)
    hx (left_mem_Icc.2 hab.le)

/-- **Open-domain Du Bois-Reymond integrated Euler–Lagrange equation and `C¹` momentum.** -/
theorem eulerLagrange_integrated_of_firstVariation_eq_zero_on
    {Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hLu : ContinuousOn Lu U) (hLv : ContinuousOn Lv U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hstat : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      firstVariation Lu Lv u h a b = 0) :
    ContDiffOn ℝ 1 (fun x ↦ Lv (x, u x, derivWithin u (Icc a b) x)) (Icc a b) ∧
      ∃ c : ℝ, ∀ x ∈ Icc a b, Lv (x, u x, derivWithin u (Icc a b) x) =
        c + ∫ s in a..x, Lu (s, u s, derivWithin u (Icc a b) s) := by
  have hjet_cont := jet_continuousOn_Icc hab hu
  let fu : ℝ → ℝ := fun x ↦ Lu (x, u x, derivWithin u (Icc a b) x)
  let pu : ℝ → ℝ := fun x ↦ Lv (x, u x, derivWithin u (Icc a b) x)
  have hfu : ContinuousOn fu (Icc a b) := hLu.comp hjet_cont fun _ hx ↦ hjet _ hx
  have hpu : ContinuousOn pu (Icc a b) := hLv.comp hjet_cont fun _ hx ↦ hjet _ hx
  let P : ℝ → ℝ := fun x ↦ ∫ s in a..x, fu s
  have hP' : ∀ x ∈ Icc a b, HasDerivWithinAt P (fu x) (Icc a b) x := fun x hx ↦
    hasDerivWithinAt_primitive_Icc hfu hx
  have hP : ContDiffOn ℝ 1 P (Icc a b) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
      ⟨fun x hx ↦ (hP' x hx).differentiableWithinAt,
        hfu.congr fun x hx ↦ (hP' x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩
  have hdb : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      ∫ x in a..b, ⟪pu x - P x, derivWithin h (Icc a b) x⟫_ℝ = 0 := fun h hh hha hhb ↦ by
    have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hibp := integral_mul_derivWithin_eq_sub hab hP hh
    have hcongr1 : (∫ x in a..b, derivWithin P (Icc a b) x * h x) = ∫ x in a..b, fu x * h x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hab.le] at hx
        rw [(hP' x hx).derivWithin (uniqueDiffOn_Icc hab x hx)]
    rw [hcongr1, hha, hhb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    have hfv : (∫ x in a..b, (fu x * h x + pu x * derivWithin h (Icc a b) x)) = 0 := by
      have h0 := hstat h hh hha hhb; rw [firstVariation_def] at h0
      simpa only [Real.inner_apply] using h0
    rw [intervalIntegral.integral_add ((hfu.fun_mul hh.continuousOn).intervalIntegrable_of_Icc
      hab.le) ((hpu.fun_mul hh').intervalIntegrable_of_Icc hab.le), hibp] at hfv
    have hsub : (∫ x in a..b, ⟪pu x - P x, derivWithin h (Icc a b) x⟫_ℝ) =
        (∫ x in a..b, pu x * derivWithin h (Icc a b) x) -
          ∫ x in a..b, P x * derivWithin h (Icc a b) x := by
      rw [← intervalIntegral.integral_sub ((hpu.fun_mul hh').intervalIntegrable_of_Icc hab.le)
        ((hP.continuousOn.fun_mul hh').intervalIntegrable_of_Icc hab.le)]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [Real.inner_apply]; ring
    linarith
  obtain ⟨c, hc⟩ := (du_bois_reymond_exists_const_iff hab (hpu.sub hP.continuousOn)).1 hdb
  have hconst : ∀ x ∈ Icc a b, pu x = c + P x := fun x hx ↦ eq_add_of_sub_eq (hc x hx)
  exact ⟨(contDiffOn_const.add hP).congr fun x hx ↦ hconst x hx, ⟨c, hconst⟩⟩

/-- **Open-domain Euler–Lagrange characterization.** -/
theorem eulerLagrange_iff_firstVariation_eq_zero_on
    {Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hLu : ContinuousOn Lu U) (hLv : ContinuousOn Lv U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    (∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      firstVariation Lu Lv u h a b = 0) ↔
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s))
        (Lu (x, u x, derivWithin u (Icc a b) x)) (Icc a b) x := by
  have hjet_cont := jet_continuousOn_Icc hab hu
  have hfu : ContinuousOn (fun x ↦ Lu (x, u x, derivWithin u (Icc a b) x)) (Icc a b) :=
    hLu.comp hjet_cont fun _ hx ↦ hjet _ hx
  have hpu : ContinuousOn (fun x ↦ Lv (x, u x, derivWithin u (Icc a b) x)) (Icc a b) :=
    hLv.comp hjet_cont fun _ hx ↦ hjet _ hx
  constructor
  · intro hstat x hx
    obtain ⟨_, c, hc⟩ :=
      eulerLagrange_integrated_of_firstVariation_eq_zero_on hab hLu hLv hu hjet hstat
    have hd : HasDerivWithinAt (fun t ↦ c + ∫ s in a..t, Lu (s, u s, derivWithin u (Icc a b) s))
        (Lu (x, u x, derivWithin u (Icc a b) x)) (Icc a b) x := by
      simpa using (hasDerivWithinAt_const x (Icc a b) c).fun_add
        (hasDerivWithinAt_primitive_Icc hfu hx)
    exact hd.congr (fun s hs ↦ hc s hs) (hc x hx)
  · intro hEL h hh hha hhb
    have hderiv : ∀ x ∈ Ioo a b,
        HasDerivAt (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s) * h s)
          (Lu (x, u x, derivWithin u (Icc a b) x) * h x +
            Lv (x, u x, derivWithin u (Icc a b) x) * derivWithin h (Icc a b) x) x := fun x hx ↦
      ((hEL x (Ioo_subset_Icc_self hx)).mul
        ((hh.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hint : IntervalIntegrable
        (fun x ↦ Lu (x, u x, derivWithin u (Icc a b) x) * h x +
          Lv (x, u x, derivWithin u (Icc a b) x) * derivWithin h (Icc a b) x) volume a b :=
      ((hfu.fun_mul hh.continuousOn).fun_add (hpu.fun_mul hh')).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hpu.fun_mul hh.continuousOn) hderiv hint
    have hcongr : firstVariation Lu Lv u h a b =
        ∫ x in a..b, (Lu (x, u x, derivWithin u (Icc a b) x) * h x +
          Lv (x, u x, derivWithin u (Icc a b) x) * derivWithin h (Icc a b) x) := by
      rw [firstVariation_def]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [Real.inner_apply]
    rw [hcongr, hftc, hha, hhb, mul_zero, mul_zero, sub_self]

/-- **Open-domain `derivWithin` Euler–Lagrange equivalence** when the momentum curve is
differentiable on `[a, b]`. -/
theorem eulerLagrange_derivWithin_iff_firstVariation_eq_zero_on
    {Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hLu : ContinuousOn Lu U) (hLv : ContinuousOn Lv U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hpu_diff : DifferentiableOn ℝ (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s)) (Icc a b)) :
    (∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      firstVariation Lu Lv u h a b = 0) ↔
      ∀ x ∈ Icc a b, derivWithin (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s)) (Icc a b) x =
        Lu (x, u x, derivWithin u (Icc a b) x) := by
  rw [eulerLagrange_iff_firstVariation_eq_zero_on hab hLu hLv hu hjet]
  refine ⟨fun h x hx ↦ (h x hx).derivWithin (uniqueDiffOn_Icc hab x hx), fun h x hx ↦ ?_⟩
  rw [← h x hx]; exact (hpu_diff x hx).hasDerivWithinAt

/-- **Conservation of canonical momentum for an ignorable coordinate.** -/
theorem const_momentum_of_ignorable_coord
    {Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hLu0 : ∀ z ∈ U, Lu z = 0)
    (hEL : ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s))
      (Lu (x, u x, derivWithin u (Icc a b) x)) (Icc a b) x) :
    ∀ x ∈ Icc a b,
      Lv (x, u x, derivWithin u (Icc a b) x) = Lv (a, u a, derivWithin u (Icc a b) a) :=
  isConstOn_Icc_of_hasDerivWithinAt_zero hab fun x hx ↦ by
    simpa only [hLu0 _ (hjet x hx)] using hEL x hx

/-- **Conservation of canonical momentum for an ignorable coordinate (stationary form).** -/
theorem const_momentum_of_ignorable_coord_of_firstVariation_eq_zero
    {Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hLv : ContinuousOn Lv U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hLu0 : ∀ z ∈ U, Lu z = 0)
    (hstat : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      firstVariation Lu Lv u h a b = 0) :
    ∀ x ∈ Icc a b,
      Lv (x, u x, derivWithin u (Icc a b) x) = Lv (a, u a, derivWithin u (Icc a b) a) :=
  const_momentum_of_ignorable_coord hab hjet hLu0
    ((eulerLagrange_iff_firstVariation_eq_zero_on hab
      ((continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ hLu0 z hz) hLv hu hjet).1 hstat)

/-- **Beltrami identity for `x`-independent Lagrangians on an open domain.** -/
theorem beltrami_const_of_x_indep
    {L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : HasPartialDerivsOn L Lx Lu Lv U) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hLx0 : ∀ z ∈ U, Lx z = 0)
    (hEL : ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ Lv (s, u s, derivWithin u (Icc a b) s))
      (Lu (x, u x, derivWithin u (Icc a b) x)) (Icc a b) x) :
    ∀ x ∈ Icc a b,
      derivWithin u (Icc a b) x * Lv (x, u x, derivWithin u (Icc a b) x) -
        L (x, u x, derivWithin u (Icc a b) x) =
      derivWithin u (Icc a b) a * Lv (a, u a, derivWithin u (Icc a b) a) -
        L (a, u a, derivWithin u (Icc a b) a) := by
  let u' := derivWithin u (Icc a b)
  let u'' := derivWithin u' (Icc a b)
  have hu' : ContDiffOn ℝ 1 u' (Icc a b) := hu.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  rw [hasPartialDerivsOn_def] at hL
  refine isConstOn_Icc_of_hasDerivWithinAt_zero hab fun x hx ↦ ?_
  have hd_jet : HasDerivWithinAt (fun s ↦ (s, u s, u' s)) (1, u' x, u'' x) (Icc a b) x :=
    (hasDerivWithinAt_id x (Icc a b)).prodMk
      (((hu.differentiableOn two_ne_zero x hx).hasDerivWithinAt).prodMk
        (hu'.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
  have hd_L : HasDerivWithinAt (fun s ↦ L (s, u s, u' s))
      (Lu (x, u x, u' x) * u' x + Lv (x, u x, u' x) * u'' x) (Icc a b) x := by
    refine ((hL.2.2.2 _ (hjet x hx)).comp_hasDerivWithinAt x hd_jet).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul,
      hLx0 _ (hjet x hx), u', u'']
    ring
  refine (((hu'.differentiableOn one_ne_zero x hx).hasDerivWithinAt.mul
    (hEL x hx)).sub hd_L).congr_deriv (by ring)

/-- **Beltrami identity (stationary first-variation form).** -/
theorem beltrami_const_of_firstVariation_eq_zero
    {L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : HasPartialDerivsOn L Lx Lu Lv U) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hLx0 : ∀ z ∈ U, Lx z = 0)
    (hstat : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc a b) → h a = 0 → h b = 0 →
      firstVariation Lu Lv u h a b = 0) :
    ∀ x ∈ Icc a b,
      derivWithin u (Icc a b) x * Lv (x, u x, derivWithin u (Icc a b) x) -
        L (x, u x, derivWithin u (Icc a b) x) =
      derivWithin u (Icc a b) a * Lv (a, u a, derivWithin u (Icc a b) a) -
        L (a, u a, derivWithin u (Icc a b) a) := by
  have hLuv := hL.hasPartialDerivsUVOn
  rw [hasPartialDerivsUVOn_def] at hLuv
  exact beltrami_const_of_x_indep hab hL hu hjet hLx0
    ((eulerLagrange_iff_firstVariation_eq_zero_on hab hLuv.2.1 hLuv.2.2.1
      (hu.of_le one_le_two) hjet).1 hstat)

/-- **Beltrami identity (`ContDiffOn ℝ 2` + `derivWithin` Euler–Lagrange form).** -/
theorem beltrami_const_of_contDiffOn
    {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hLx0 : ∀ z ∈ U, partialX L z = 0)
    (hEL : ∀ x ∈ Icc a b,
      derivWithin (fun s ↦ partialV L (s, u s, derivWithin u (Icc a b) s)) (Icc a b) x =
        partialU L (x, u x, derivWithin u (Icc a b) x)) :
    ∀ x ∈ Icc a b,
      derivWithin u (Icc a b) x * partialV L (x, u x, derivWithin u (Icc a b) x) -
        L (x, u x, derivWithin u (Icc a b) x) =
      derivWithin u (Icc a b) a * partialV L (a, u a, derivWithin u (Icc a b) a) -
        L (a, u a, derivWithin u (Icc a b) a) := by
  have hL1 := (hL.of_le one_le_two).hasPartialDerivsOn hU
  have hfd1 : ∀ z ∈ U, HasFDerivAt L (fderiv ℝ L z) z := fun z hz ↦
    ((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
  have hpv_def : EqOn (partialV L) (fun z ↦ fderiv ℝ L z (0, 0, 1)) U := fun z hz ↦ by
    rw [partialV_def]
    exact ((hfd1 z hz).comp_hasDerivAt z.2.2
      (HasDerivAt.prodMk (hasDerivAt_const z.2.2 z.1)
        (HasDerivAt.prodMk (hasDerivAt_const z.2.2 z.2.1) (hasDerivAt_id z.2.2)))).deriv
  have hpv_cd : ContDiffOn ℝ 1 (partialV L) U :=
    ((hL.fderiv_of_isOpen hU (by norm_num)).clm_apply
      (contDiffOn_const (c := (0, 0, 1)))).congr hpv_def
  have hjet_cd : ContDiffOn ℝ 1 (fun s ↦ (s, u s, derivWithin u (Icc a b) s)) (Icc a b) :=
    contDiffOn_id.prodMk
      ((hu.of_le one_le_two).prodMk (hu.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)))
  have hpu_diff := (hpv_cd.comp hjet_cd hjet).differentiableOn one_ne_zero
  exact beltrami_const_of_x_indep hab hL1 hu hjet hLx0 fun x hx ↦ by
    rw [← hEL x hx]; exact (hpu_diff x hx).hasDerivWithinAt

end EulerLagrangeAndBeltrami

/-! ### 2. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma derivWithin_Icc_of_hasDerivAt {f : ℝ → ℝ} {f' a b x : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (h : HasDerivAt f f' x) : derivWithin f (Icc a b) x = f' :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma derivWithin_Icc_bump {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t : ℝ ↦ t * (1 - t)) (Icc 0 1) x = 1 - 2 * x :=
  derivWithin_Icc_of_hasDerivAt zero_lt_one hx
    (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
      (by simp; ring))

private lemma open_domain_reciprocal_quadratic_partials :
    IsOpen {z : ℝ × ℝ × ℝ | 0 < z.2.1} ∧
      HasPartialDerivsOn (fun z ↦ z.2.2 ^ 2 / z.2.1) (fun _ ↦ 0)
        (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1) {z | 0 < z.2.1} ∧
      HasSecondPartialDerivsUVOn (fun z ↦ z.2.2 ^ 2 / z.2.1)
        (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1)
        (fun z ↦ 2 * z.2.2 ^ 2 / z.2.1 ^ 3) (fun z ↦ -(2 * z.2.2) / z.2.1 ^ 2)
        (fun z ↦ 2 / z.2.1) {z | 0 < z.2.1} := by
  let U : Set (ℝ × ℝ × ℝ) := {z | 0 < z.2.1}
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2 / z.2.1
  let Lx : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
  let Lu : ℝ × ℝ × ℝ → ℝ := fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2
  let Lv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2 / z.2.1
  let Luu : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2 ^ 2 / z.2.1 ^ 3
  let Luv : ℝ × ℝ × ℝ → ℝ := fun z ↦ -(2 * z.2.2) / z.2.1 ^ 2
  let Lvv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 / z.2.1
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd.fst
  have hne : ∀ z ∈ U, z.2.1 ≠ 0 := fun z hz ↦ ne_of_gt hz
  have hL_cd : ContDiffOn ℝ 2 L U :=
    (contDiffOn_snd.snd.pow 2).div contDiffOn_snd.fst hne
  have hpx : EqOn (partialX L) Lx U := fun z _ ↦ by simp [partialX_def, L, Lx]
  have hpu : EqOn (partialU L) Lu U := fun z hz ↦ by
    rw [partialU_def]
    exact ((HasDerivAt.fun_div (hasDerivAt_const z.2.1 (z.2.2 ^ 2)) (hasDerivAt_id z.2.1)
      (hne z hz)).congr_deriv (by simp [Lu])).deriv
  have hpv : EqOn (partialV L) Lv U := fun z hz ↦ by
    rw [partialV_def]
    have hd := (hasDerivAt_pow 2 z.2.2).div_const z.2.1
    refine hd.deriv.trans ?_
    simp [Lv]
  have hpuu : EqOn (partialU (partialU L)) Luu U := fun z hz ↦ by
    rw [partialU_def]
    have hev : (fun q ↦ partialU L (z.1, q, z.2.2)) =ᶠ[𝓝 z.2.1]
        fun q ↦ -(z.2.2 ^ 2) / q ^ 2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz] with q hq
      exact hpu (x := (z.1, q, z.2.2)) hq
    rw [hev.deriv_eq]
    exact ((HasDerivAt.fun_div (hasDerivAt_const z.2.1 (-(z.2.2 ^ 2))) (hasDerivAt_pow 2 z.2.1)
      (pow_ne_zero 2 (hne z hz))).congr_deriv (by
        simp only [Luu]; field_simp [hne z hz]; ring)).deriv
  have hpvu : EqOn (partialV (partialU L)) Luv U := fun z hz ↦ by
    rw [partialV_def]
    have hev : (fun v ↦ partialU L (z.1, z.2.1, v)) =ᶠ[𝓝 z.2.2]
        fun v ↦ -(v ^ 2) / z.2.1 ^ 2 :=
      Eventually.of_forall fun v ↦ hpu (x := (z.1, z.2.1, v)) hz
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_pow 2 z.2.2).neg.div_const (z.2.1 ^ 2)
    refine hd.deriv.trans ?_
    simp [Luv]
  have hpvv : EqOn (partialV (partialV L)) Lvv U := fun z hz ↦ by
    rw [partialV_def]
    have hev : (fun v ↦ partialV L (z.1, z.2.1, v)) =ᶠ[𝓝 z.2.2]
        fun v ↦ 2 * v / z.2.1 :=
      Eventually.of_forall fun v ↦ hpv (x := (z.1, z.2.1, v)) hz
    rw [hev.deriv_eq]
    exact ((((hasDerivAt_id z.2.2).const_mul 2).div_const z.2.1).congr_deriv
      (by simp [Lvv])).deriv
  exact ⟨hU, ((hL_cd.of_le one_le_two).hasPartialDerivsOn hU).congr hpx hpu hpv,
    (hL_cd.hasSecondPartialDerivsUVOn hU).congr hU hpu hpv hpuu hpvu hpvv⟩

/-- **Strict local minimum witness (`L(x, u, v) = v^2`).** -/
theorem strict_local_min_dirichlet_witness :
    HasSecondPartialDerivsUVOn (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2) (fun _ ↦ 0)
        (fun z ↦ 2 * z.2.2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) univ ∧
      firstVariation (fun _ ↦ 0) (fun z ↦ 2 * z.2.2) (fun x ↦ x) (fun x ↦ x * (1 - x)) 0 1 =
        0 ∧
      secondVariation (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) (fun x ↦ x)
        (fun x ↦ x * (1 - x)) 0 1 = 2 / 3 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        intervalAction (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2) (fun x ↦ x) 0 1 <
          intervalAction (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2)
            (fun x ↦ x + ε * (x * (1 - x))) 0 1 := by
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2
  let Lu : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
  let Lv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2
  let Luu : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
  let Luv : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
  let Lvv : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 2
  let u : ℝ → ℝ := fun x ↦ x
  let h : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hL_cd : ContDiffOn ℝ 2 L univ := (contDiff_snd.snd.pow 2).contDiffOn
  have hpu : EqOn (partialU L) Lu univ := fun z _ ↦ by simp [partialU_def, L, Lu]
  have hpv : EqOn (partialV L) Lv univ := fun z _ ↦ by
    rw [partialV_def]; exact ((hasDerivAt_pow 2 z.2.2).congr_deriv (by simp [Lv])).deriv
  have hpuu : EqOn (partialU (partialU L)) Luu univ := fun z _ ↦ by
    simp [partialU_def, show partialU L = Lu from funext fun w ↦ hpu trivial, Lu, Luu]
  have hpvu : EqOn (partialV (partialU L)) Luv univ := fun z _ ↦ by
    simp [partialV_def, show partialU L = Lu from funext fun w ↦ hpu trivial, Lu, Luv]
  have hpvv : EqOn (partialV (partialV L)) Lvv univ := fun z _ ↦ by
    rw [partialV_def, show (fun v ↦ partialV L (z.1, z.2.1, v)) = fun v ↦ 2 * v from
      funext fun v ↦ hpv trivial]
    exact (((hasDerivAt_id z.2.2).const_mul 2).congr_deriv (by simp [Lvv])).deriv
  have h2nd := (hL_cd.hasSecondPartialDerivsUVOn isOpen_univ).congr isOpen_univ
    hpu hpv hpuu hpvu hpvv
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := contDiffOn_id
  have hh : ContDiffOn ℝ 1 h (Icc 0 1) := contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hu' : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) x = 1 := fun x hx ↦
    derivWithin_Icc_of_hasDerivAt zero_lt_one hx (hasDerivAt_id x)
  have hfv : firstVariation Lu Lv u h 0 1 = 0 := by
    rw [firstVariation_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
        (⟪Lu (x, u x, derivWithin u (Icc 0 1) x), h x⟫_ℝ +
          ⟪Lv (x, u x, derivWithin u (Icc 0 1) x), derivWithin h (Icc 0 1) x⟫_ℝ)) =
        ∫ x in (0 : ℝ)..1, (2 - 4 * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        simp only [Lu, Lv, h, hu' x hx, derivWithin_Icc_bump hx, Real.inner_apply]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ 2 * x - 2 * x ^ 2) (f' := fun x : ℝ ↦ 2 - 4 * x) (fun x _ ↦
        (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv
          (by simp; ring))
      ((continuous_const.fun_sub (continuous_const.fun_mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  have hsv : secondVariation Luu Luv Lvv u h 0 1 = 2 / 3 := by
    rw [secondVariation_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
        (Luu (x, u x, derivWithin u (Icc 0 1) x) * (h x) ^ 2 +
          2 * Luv (x, u x, derivWithin u (Icc 0 1) x) * (h x * derivWithin h (Icc 0 1) x) +
          Lvv (x, u x, derivWithin u (Icc 0 1) x) * (derivWithin h (Icc 0 1) x) ^ 2)) =
        ∫ x in (0 : ℝ)..1, (2 - 8 * x + 8 * x ^ 2) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        simp only [Luu, Luv, Lvv, h, derivWithin_Icc_bump hx]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ 2 * x - 4 * x ^ 2 + (8 / 3 : ℝ) * x ^ 3)
      (f' := fun x : ℝ ↦ 2 - 8 * x + 8 * x ^ 2) (fun x _ ↦
        ((((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 4)).add
          ((hasDerivAt_pow 3 x).const_mul (8 / 3 : ℝ))).congr_deriv (by simp; ring))
      (((continuous_const.fun_sub (continuous_const.fun_mul continuous_id)).fun_add
        (continuous_const.fun_mul (continuous_id.pow 2))).intervalIntegrable _ _)]
    norm_num
  exact ⟨h2nd, hfv, hsv, eventually_intervalAction_lt_of_secondVariation_pos zero_lt_one
    isOpen_univ h2nd hu hh (fun _ _ ↦ trivial) hfv (by linarith)⟩

/-- **Third-variation saddle / sharpness witness (`L(x, u, v) = v^3`).** -/
theorem saddle_cubic_witness :
    let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 3
    let u : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x)
    firstVariation (partialU L) (partialV L) u h 0 1 = 0 ∧
      secondVariation (partialU (partialU L)) (partialV (partialU L)) (partialV (partialV L))
        u h 0 1 = 0 ∧
      iteratedDeriv 3 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) 0 1) 0 =
        -12 / 35 ∧
      (¬ IsLocalMin (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) 0 1) 0 ∧
        ¬ IsLocalMax (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) 0 1) 0) := by
  intro L u h
  have hL : ContDiffOn ℝ 3 L univ := (contDiff_snd.snd.pow 3).contDiffOn
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := contDiffOn_const
  have hh : ContDiffOn ℝ 1 h (Icc 0 1) :=
    (contDiffOn_id.pow 2).mul (contDiffOn_const.sub contDiffOn_id)
  have hu' : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) x = 0 := fun x hx ↦
    derivWithin_Icc_of_hasDerivAt zero_lt_one hx (hasDerivAt_const x 0)
  have hh' : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) x = 2 * x - 3 * x ^ 2 := fun x hx ↦
    derivWithin_Icc_of_hasDerivAt zero_lt_one hx
      (((hasDerivAt_pow 2 x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
        (by simp; ring))
  have hpU : ∀ z : ℝ × ℝ × ℝ, partialU L z = 0 := fun z ↦ by simp [partialU_def, L]
  have hpV : ∀ z : ℝ × ℝ × ℝ, partialV L z = 3 * z.2.2 ^ 2 := fun z ↦ by
    rw [partialV_def]; exact ((hasDerivAt_pow 3 z.2.2).congr_deriv (by simp)).deriv
  have hpUU : ∀ z : ℝ × ℝ × ℝ, partialU (partialU L) z = 0 := fun z ↦ by
    rw [partialU_def]; simp [hpU]
  have hpVU : ∀ z : ℝ × ℝ × ℝ, partialV (partialU L) z = 0 := fun z ↦ by
    rw [partialV_def]; simp [hpU]
  have hpVV : ∀ z : ℝ × ℝ × ℝ, partialV (partialV L) z = 6 * z.2.2 := fun z ↦ by
    rw [partialV_def, show (fun v ↦ partialV L (z.1, z.2.1, v)) = fun v ↦ 3 * v ^ 2 from
      funext fun v ↦ hpV _]
    exact (((hasDerivAt_pow 2 z.2.2).const_mul 3).congr_deriv (by simp; ring)).deriv
  have hfv : firstVariation (partialU L) (partialV L) u h 0 1 = 0 := by
    rw [firstVariation_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
        (⟪partialU L (x, u x, derivWithin u (Icc 0 1) x), h x⟫_ℝ +
          ⟪partialV L (x, u x, derivWithin u (Icc 0 1) x), derivWithin h (Icc 0 1) x⟫_ℝ)) =
        ∫ x in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        simp [hpU, hpV, hu' x hx]
    rw [hcongr, intervalIntegral.integral_zero]
  have hsv : secondVariation (partialU (partialU L)) (partialV (partialU L))
      (partialV (partialV L)) u h 0 1 = 0 := by
    rw [secondVariation_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
        (partialU (partialU L) (x, u x, derivWithin u (Icc 0 1) x) * (h x) ^ 2 +
          2 * partialV (partialU L) (x, u x, derivWithin u (Icc 0 1) x) *
            (h x * derivWithin h (Icc 0 1) x) +
          partialV (partialV L) (x, u x, derivWithin u (Icc 0 1) x) *
            (derivWithin h (Icc 0 1) x) ^ 2)) =
        ∫ x in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        simp [hpUU, hpVU, hpVV, hu' x hx]
    rw [hcongr, intervalIntegral.integral_zero]
  obtain ⟨_, h3⟩ := iteratedDeriv_three_intervalAction_on zero_lt_one isOpen_univ hL hu hh
    (fun _ _ ↦ trivial)
  have h3_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDeriv 3 (fun ε : ℝ ↦ L (x, u x + ε * h x,
        derivWithin u (Icc 0 1) x + ε * derivWithin h (Icc 0 1) x)) 0 =
        6 * (2 * x - 3 * x ^ 2) ^ 3 := fun x hx ↦ by
    rw [show (fun ε : ℝ ↦ L (x, u x + ε * h x,
        derivWithin u (Icc 0 1) x + ε * derivWithin h (Icc 0 1) x)) =
      fun ε : ℝ ↦ (2 * x - 3 * x ^ 2) ^ 3 * ε ^ 3 from funext fun ε ↦ by
        simp only [L, hu' x hx, hh' x hx, zero_add]; ring, iteratedDeriv_const_mul_field]
    have h1 : deriv (fun ε : ℝ ↦ ε ^ 3) = fun ε : ℝ ↦ 3 * ε ^ 2 := funext fun ε ↦ by
      simp
    have h2 : deriv (fun ε : ℝ ↦ 3 * ε ^ 2) = fun ε : ℝ ↦ 6 * ε := funext fun ε ↦
      (((hasDerivAt_pow 2 ε).const_mul 3).congr_deriv (by simp; ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
    have hd : deriv (fun ε : ℝ ↦ 6 * ε) 0 = 6 := by
      simp
    rw [hd]; ring
  have h3_val : ∫ x in (0 : ℝ)..1, iteratedDeriv 3
      (fun ε : ℝ ↦ L (x, u x + ε * h x,
        derivWithin u (Icc 0 1) x + ε * derivWithin h (Icc 0 1) x)) 0 = -12 / 35 := by
    have hcongr : (∫ x in (0 : ℝ)..1, iteratedDeriv 3
        (fun ε : ℝ ↦ L (x, u x + ε * h x,
          derivWithin u (Icc 0 1) x + ε * derivWithin h (Icc 0 1) x)) 0) =
        ∫ x in (0 : ℝ)..1, (48 * x ^ 3 - 216 * x ^ 4 + 324 * x ^ 5 - 162 * x ^ 6) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [h3_pt x hx]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ 12 * x ^ 4 - (216 / 5 : ℝ) * x ^ 5 + 54 * x ^ 6 - (162 / 7 : ℝ) * x ^ 7)
      (f' := fun x : ℝ ↦ 48 * x ^ 3 - 216 * x ^ 4 + 324 * x ^ 5 - 162 * x ^ 6)
      (fun x _ ↦ (((((hasDerivAt_pow 4 x).const_mul 12).sub
        ((hasDerivAt_pow 5 x).const_mul (216 / 5 : ℝ))).add
        ((hasDerivAt_pow 6 x).const_mul 54)).sub
        ((hasDerivAt_pow 7 x).const_mul (162 / 7 : ℝ))).congr_deriv (by simp; ring))
      (((((continuous_const.fun_mul (continuous_id.pow 3)).fun_sub
        (continuous_const.fun_mul (continuous_id.pow 4))).fun_add
        (continuous_const.fun_mul (continuous_id.pow 5))).fun_sub
        (continuous_const.fun_mul (continuous_id.pow 6))).intervalIntegrable _ _)]
    norm_num
  exact ⟨hfv, hsv, h3.trans h3_val, not_isLocalExtr_intervalAction_of_thirdVariation_ne_zero
    zero_lt_one isOpen_univ hL hu hh (fun _ _ ↦ trivial) hfv hsv (by rw [h3_val]; norm_num)⟩

/-- **Open-domain witness (`L(x, u, v) = v^2 / u` on `{z | 0 < z.2.1}` along `u(x) = 1 + x`).** -/
theorem open_domain_reciprocal_quadratic_witness :
    IsOpen {z : ℝ × ℝ × ℝ | 0 < z.2.1} ∧
      HasPartialDerivsOn (fun z ↦ z.2.2 ^ 2 / z.2.1) (fun _ ↦ 0)
        (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1) {z | 0 < z.2.1} ∧
      HasSecondPartialDerivsUVOn (fun z ↦ z.2.2 ^ 2 / z.2.1)
        (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1)
        (fun z ↦ 2 * z.2.2 ^ 2 / z.2.1 ^ 3) (fun z ↦ -(2 * z.2.2) / z.2.1 ^ 2)
        (fun z ↦ 2 / z.2.1) {z | 0 < z.2.1} ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x, 1 + x, derivWithin (fun t : ℝ ↦ 1 + t) (Icc 0 1) x) ∈
        {z : ℝ × ℝ × ℝ | 0 < z.2.1}) ∧
      HasDerivAt (fun ε : ℝ ↦ intervalAction (fun z ↦ z.2.2 ^ 2 / z.2.1)
        (fun x ↦ (1 + x) + ε * (x * (1 - x))) 0 1)
        (firstVariation (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1)
          (fun x ↦ 1 + x) (fun x ↦ x * (1 - x)) 0 1) 0 ∧
      iteratedDeriv 2 (fun ε : ℝ ↦ intervalAction (fun z ↦ z.2.2 ^ 2 / z.2.1)
        (fun x ↦ (1 + x) + ε * (x * (1 - x))) 0 1) 0 =
        secondVariation (fun z ↦ 2 * z.2.2 ^ 2 / z.2.1 ^ 3)
          (fun z ↦ -(2 * z.2.2) / z.2.1 ^ 2) (fun z ↦ 2 / z.2.1)
          (fun x ↦ 1 + x) (fun x ↦ x * (1 - x)) 0 1 ∧
      firstVariation (fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2) (fun z ↦ 2 * z.2.2 / z.2.1)
        (fun x ↦ 1 + x) (fun x ↦ x * (1 - x)) 0 1 ≠ 0 := by
  let U : Set (ℝ × ℝ × ℝ) := {z | 0 < z.2.1}
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2 / z.2.1
  let Lu : ℝ × ℝ × ℝ → ℝ := fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2
  let Lv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2 / z.2.1
  let u : ℝ → ℝ := fun x ↦ 1 + x
  let h : ℝ → ℝ := fun x ↦ x * (1 - x)
  obtain ⟨hU, hL_full, h2nd⟩ := open_domain_reciprocal_quadratic_partials
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := contDiffOn_const.add contDiffOn_id
  have hh : ContDiffOn ℝ 1 h (Icc 0 1) := contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hjet : ∀ x ∈ Icc (0 : ℝ) 1, (x, u x, derivWithin u (Icc 0 1) x) ∈ U := fun x hx ↦ by
    change 0 < 1 + x; linarith [hx.1]
  have hu' : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) x = 1 := fun x hx ↦
    derivWithin_Icc_of_hasDerivAt zero_lt_one hx (by simpa using (hasDerivAt_id x).const_add 1)
  have hfv_ne : firstVariation Lu Lv u h 0 1 ≠ 0 := by
    rw [firstVariation_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
        (⟪Lu (x, u x, derivWithin u (Icc 0 1) x), h x⟫_ℝ +
          ⟪Lv (x, u x, derivWithin u (Icc 0 1) x), derivWithin h (Icc 0 1) x⟫_ℝ)) =
        ∫ x in (0 : ℝ)..1, (x * (1 - x) / (1 + x) ^ 2 +
          ((-2 / (1 + x) ^ 2) * (x * (1 - x)) + (2 / (1 + x)) * (1 - 2 * x))) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        simp only [Lu, Lv, u, h, hu' x hx, derivWithin_Icc_bump hx, Real.inner_apply]
        field_simp [hpos.ne']; ring
    have hcont_pos : ContinuousOn (fun x : ℝ ↦ x * (1 - x) / (1 + x) ^ 2) (Icc 0 1) :=
      (continuousOn_id.fun_mul (continuousOn_const.fun_sub continuousOn_id)).div
        ((continuousOn_const.fun_add continuousOn_id).pow 2)
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
    have hcont_bd : ContinuousOn (fun x : ℝ ↦
        (-2 / (1 + x) ^ 2) * (x * (1 - x)) + (2 / (1 + x)) * (1 - 2 * x)) (Icc 0 1) :=
      ((continuousOn_const.div ((continuousOn_const.fun_add continuousOn_id).pow 2)
        fun x hx ↦ pow_ne_zero 2 (by dsimp; linarith [hx.1])).fun_mul
        (continuousOn_id.fun_mul (continuousOn_const.fun_sub continuousOn_id))).fun_add
        ((continuousOn_const.div (continuousOn_const.fun_add continuousOn_id)
          fun x hx ↦ by dsimp; linarith [hx.1]).fun_mul
          (continuousOn_const.fun_sub (continuousOn_const.fun_mul continuousOn_id)))
    have hint1 := hcont_pos.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hint2 := hcont_bd.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hbd_zero : ∫ x in (0 : ℝ)..1,
        ((-2 / (1 + x) ^ 2) * (x * (1 - x)) + (2 / (1 + x)) * (1 - 2 * x)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun x : ℝ ↦ (2 / (1 + x)) * (x * (1 - x)))
        (f' := fun x : ℝ ↦ (-2 / (1 + x) ^ 2) * (x * (1 - x)) + (2 / (1 + x)) * (1 - 2 * x))
        (fun x hx ↦ by
          have hx' : x ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx
          have hpos : 0 < 1 + x := by linarith [hx'.1]
          exact (HasDerivAt.fun_div (hasDerivAt_const x (2 : ℝ)) ((hasDerivAt_id x).const_add 1)
            hpos.ne' |>.congr_deriv (by simp)).mul
            (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
              (by simp; ring))) hint2]
      norm_num
    have hpos_int : 0 < ∫ x in (0 : ℝ)..1, x * (1 - x) / (1 + x) ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one hcont_pos
        (fun x hx ↦ div_nonneg (mul_nonneg hx.1.le (sub_nonneg.2 hx.2)) (sq_nonneg _))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, hbd_zero, add_zero]
    exact hpos_int.ne'
  have h2nd_uv := h2nd
  rw [hasSecondPartialDerivsUVOn_def] at h2nd_uv
  exact ⟨hU, hL_full, h2nd, hjet, hasDerivAt_intervalAction_on zero_lt_one hU h2nd_uv.1 hu hh hjet,
    iteratedDeriv_two_intervalAction_on zero_lt_one hU h2nd hu hh hjet, hfv_ne⟩

/-- **Open-domain Beltrami extremal witness (`L(x, u, v) = v^2 / u` along `w(x) = (1 + x)^2`).** -/
theorem open_domain_beltrami_extremal_witness :
    (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ 2 * derivWithin (fun t : ℝ ↦ (1 + t) ^ 2) (Icc 0 1) s /
        (1 + s) ^ 2)
        (-(derivWithin (fun t : ℝ ↦ (1 + t) ^ 2) (Icc 0 1) x ^ 2) / ((1 + x) ^ 2) ^ 2)
        (Icc 0 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun t : ℝ ↦ (1 + t) ^ 2) (Icc 0 1) x *
          (2 * derivWithin (fun t : ℝ ↦ (1 + t) ^ 2) (Icc 0 1) x / (1 + x) ^ 2) -
          derivWithin (fun t : ℝ ↦ (1 + t) ^ 2) (Icc 0 1) x ^ 2 / (1 + x) ^ 2 = 4) ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        intervalAction (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / z.2.1) (fun x ↦ (1 + x) ^ 2) 0 1 <
          intervalAction (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / z.2.1)
            (fun x ↦ (1 + x) ^ 2 + ε * (x * (1 - x))) 0 1 := by
  let U : Set (ℝ × ℝ × ℝ) := {z | 0 < z.2.1}
  let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2 ^ 2 / z.2.1
  let Lu : ℝ × ℝ × ℝ → ℝ := fun z ↦ -(z.2.2 ^ 2) / z.2.1 ^ 2
  let Lv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2 / z.2.1
  let Luu : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.2.2 ^ 2 / z.2.1 ^ 3
  let Luv : ℝ × ℝ × ℝ → ℝ := fun z ↦ -(2 * z.2.2) / z.2.1 ^ 2
  let Lvv : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 / z.2.1
  let w : ℝ → ℝ := fun x ↦ (1 + x) ^ 2
  let h : ℝ → ℝ := fun x ↦ x * (1 - x)
  obtain ⟨hU, hL_full, h2nd⟩ := open_domain_reciprocal_quadratic_partials
  have hw : ContDiffOn ℝ 2 w (Icc 0 1) := (contDiffOn_const.add contDiffOn_id).pow 2
  have hh : ContDiffOn ℝ 1 h (Icc 0 1) := contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hjet : ∀ x ∈ Icc (0 : ℝ) 1, (x, w x, derivWithin w (Icc 0 1) x) ∈ U := fun x hx ↦ by
    change 0 < (1 + x) ^ 2; exact sq_pos_of_pos (by linarith [hx.1])
  have hw' : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin w (Icc 0 1) x = 2 * (1 + x) := fun x hx ↦
    derivWithin_Icc_of_hasDerivAt zero_lt_one hx
      ((((hasDerivAt_id x).const_add 1).pow 2).congr_deriv (by simp))
  have hEL : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Lv (s, w s, derivWithin w (Icc 0 1) s))
        (Lu (x, w x, derivWithin w (Icc 0 1) x)) (Icc 0 1) x := fun x hx ↦ by
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have hEqOn : EqOn (fun s ↦ Lv (s, w s, derivWithin w (Icc 0 1) s))
        (fun s ↦ 4 / (1 + s)) (Icc 0 1) := fun s hs ↦ by
      have hspos : 0 < 1 + s := by linarith [hs.1]
      simp only [Lv, w, hw' s hs]; field_simp [hspos.ne']; ring
    have hd : HasDerivWithinAt (fun s ↦ 4 / (1 + s)) (-4 / (1 + x) ^ 2) (Icc 0 1) x :=
      (HasDerivAt.fun_div (hasDerivAt_const x (4 : ℝ)) ((hasDerivAt_id x).const_add 1)
        hpos.ne' |>.congr_deriv (by field_simp [hpos.ne']; simp; ring)).hasDerivWithinAt
    have hLu_eq : Lu (x, w x, derivWithin w (Icc 0 1) x) = -4 / (1 + x) ^ 2 := by
      simp only [Lu, w, hw' x hx]; field_simp [hpos.ne']; ring
    rw [hLu_eq]; exact hd.congr (fun s hs ↦ hEqOn hs) (hEqOn hx)
  have hbelt := beltrami_const_of_x_indep zero_lt_one hL_full hw hjet (fun _ _ ↦ rfl) hEL
  have hbelt_val : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin w (Icc 0 1) x * Lv (x, w x, derivWithin w (Icc 0 1) x) -
        L (x, w x, derivWithin w (Icc 0 1) x) = 4 := fun x hx ↦ by
    rw [hbelt x hx]; simp only [w, hw' 0 (left_mem_Icc.2 zero_le_one)]; norm_num
  have hL_uv := hL_full.hasPartialDerivsUVOn
  rw [hasPartialDerivsUVOn_def] at hL_uv
  have hfv : firstVariation Lu Lv w h 0 1 = 0 :=
    (eulerLagrange_iff_firstVariation_eq_zero_on zero_lt_one hL_uv.2.1 hL_uv.2.2.1
      (hw.of_le one_le_two) hjet).2 hEL h hh (by simp [h]) (by simp [h])
  have hsv_pos : 0 < secondVariation Luu Luv Lvv w h 0 1 := by
    rw [secondVariation_def]
    have hsq_form : ∀ x ∈ Icc (0 : ℝ) 1,
        Luu (x, w x, derivWithin w (Icc 0 1) x) * (h x) ^ 2 +
          2 * Luv (x, w x, derivWithin w (Icc 0 1) x) * (h x * derivWithin h (Icc 0 1) x) +
          Lvv (x, w x, derivWithin w (Icc 0 1) x) * (derivWithin h (Icc 0 1) x) ^ 2 =
          2 / (1 + x) ^ 4 * ((1 + x) * (1 - 2 * x) - 2 * (x * (1 - x))) ^ 2 := fun x hx ↦ by
      have hpos : 0 < 1 + x := by linarith [hx.1]
      simp only [Luu, Luv, Lvv, w, h, hw' x hx, derivWithin_Icc_bump hx]
      field_simp [hpos.ne']; ring
    have hcongr : (∫ x in (0 : ℝ)..1,
        (Luu (x, w x, derivWithin w (Icc 0 1) x) * (h x) ^ 2 +
          2 * Luv (x, w x, derivWithin w (Icc 0 1) x) * (h x * derivWithin h (Icc 0 1) x) +
          Lvv (x, w x, derivWithin w (Icc 0 1) x) * (derivWithin h (Icc 0 1) x) ^ 2)) =
        ∫ x in (0 : ℝ)..1,
          2 / (1 + x) ^ 4 * ((1 + x) * (1 - 2 * x) - 2 * (x * (1 - x))) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        exact hsq_form x hx
    have hcont : ContinuousOn
        (fun x : ℝ ↦ 2 / (1 + x) ^ 4 * ((1 + x) * (1 - 2 * x) - 2 * (x * (1 - x))) ^ 2)
        (Icc 0 1) :=
      (continuousOn_const.div ((continuousOn_const.fun_add continuousOn_id).pow 4)
        fun x hx ↦ pow_ne_zero 4 (by dsimp; linarith [hx.1])).fun_mul
        ((((continuousOn_const.fun_add continuousOn_id).fun_mul (continuousOn_const.fun_sub
          (continuousOn_const.fun_mul continuousOn_id))).fun_sub (continuousOn_const.fun_mul
          (continuousOn_id.fun_mul (continuousOn_const.fun_sub continuousOn_id)))).pow 2)
    rw [hcongr]
    refine intervalIntegral.integral_pos zero_lt_one hcont (fun x _ ↦ by positivity)
      ⟨0, left_mem_Icc.2 zero_le_one, by norm_num⟩
  exact ⟨hEL, hbelt_val, eventually_intervalAction_lt_of_secondVariation_pos zero_lt_one hU h2nd
    (hw.of_le one_le_two) hh hjet hfv hsv_pos⟩

end Witnesses

end VariationalCalculus
