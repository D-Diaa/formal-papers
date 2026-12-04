/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Alberti's Lusin Property for Gradients

This file formalizes Alberti's Lusin theorem for gradients (Alberti 1991, Theorem 1), showing that
for every open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` of finite Lebesgue measure, every measurable
vector field `T : Ω → ℝⁿ`, and `ε > 0`, there exists a compactly supported `C¹` function
`φ` on `Ω` and a compact set `K ⊆ Ω` with `volume (Ω \ K) < ENNReal.ofReal ε` such that
`fderiv ℝ φ x v = ⟪T x, v⟫_ℝ` (equivalently `gradient φ x = T x`) for all `x ∈ K`.

## Main declarations

* `MeasureTheory.exists_periodic_sawtooth_antiderivative`: constructs a smooth `1`-periodic
  antiderivative `S : ℝ → ℝ` whose derivative equals `1` outside `[0, η) + ℤ` and gives an
  explicit measure bound on the exceptional stripes under affine rescalings.
* `MeasureTheory.alberti_lusin_gradient`: **Alberti's theorem** (scalar `gradient` and `fderiv`
  form) for an `AEStronglyMeasurable` vector field on an open set `Ω` of finite measure.
* `MeasureTheory.alberti_lusin_fderiv` and `MeasureTheory.alberti_lusin_matrix`: vector- and
  matrix-valued corollaries producing a `C¹` compactly supported map `Φ` on `Ω` whose Fréchet
  derivative agrees with a prescribed measurable field of linear maps or matrices off a set of
  arbitrarily small measure.
* `MeasureTheory.exists_bounded_measurable_not_everywhere_gradient` and
  `MeasureTheory.alberti_lusin_nontrivial_witness`: explicit discontinuous bounded vector field
  showing `K ≠ Ω` in general, together with a nontrivial positive witness.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Set Filter Topology
open scoped ContDiff NNReal ENNReal InnerProductSpace Gradient

namespace MeasureTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: One-Dimensional Periodic Sawtooth Antiderivative -/

/-- A smooth `1`-periodic function `S : ℝ → ℝ` with uniform bounds on `S` and `S'` whose
derivative equals `1` when `Int.fract t ≥ η`, together with an explicit Lebesgue measure bound
on the exceptional set along any nondegenerate affine map `t ↦ α * t + c`. -/
theorem exists_periodic_sawtooth_antiderivative {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ (S : ℝ → ℝ) (M : ℝ),
      ContDiff ℝ ∞ S ∧ 1 ≤ M ∧ (∀ t, |S t| ≤ M) ∧ (∀ t, |deriv S t| ≤ M) ∧
        (∀ t, η ≤ Int.fract t → deriv S t = 1) ∧
        ∀ {a b : ℝ}, a ≤ b → ∀ {α c : ℝ}, α ≠ 0 →
          volume {t ∈ Icc a b | deriv S (α * t + c) ≠ 1} ≤
            ENNReal.ofReal ((b - a) * η + 2 * η / |α|) := by
  let b : ContDiffBump (η / 2) := ⟨η / 8, η / 4, by positivity, by linarith⟩
  have hb_supp : Function.support b = Ioo (η / 4) (3 * η / 4) := by
    rw [b.support_eq, Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hb_int_pos : 0 < ∫ t in (0 : ℝ)..1, b t := by
    have hcont : ContinuousOn b (Icc 0 1) :=
      (b.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn
    refine intervalIntegral.integral_pos zero_lt_one hcont
      (fun t _ ↦ b.nonneg) ⟨η / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact zero_lt_one
  set I_b : ℝ := ∫ t in (0 : ℝ)..1, b t
  let b_per : ℝ → ℝ := fun t ↦ b (Int.fract t)
  have hb_per_contDiff : ContDiff ℝ ∞ b_per := by
    refine contDiff_iff_contDiffAt.2 fun t₀ ↦ ?_
    by_cases hfrac : Int.fract t₀ = 0
    · obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 hfrac
      have h0 : b_per =ᶠ[𝓝 t₀] 0 := by
        have hopen : IsOpen (Ioo (t₀ - 1 / 4) (t₀ + η / 4)) := isOpen_Ioo
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith, by linarith⟩)
          fun t ht ↦ ?_
        simp only [b_per, Pi.zero_apply]
        refine Function.notMem_support.1 fun hmem ↦ ?_
        rw [hb_supp, mem_Ioo] at hmem
        rw [← hk] at ht
        rcases le_or_gt (k : ℝ) t with hle | hlt
        · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨hle, by linarith [ht.2]⟩
          have hf : Int.fract t = t - k := by rw [Int.fract, hfl]
          linarith [hmem.1, ht.2]
        · have hfl : ⌊t⌋ = k - 1 :=
            Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
          have hf : Int.fract t = t - ((k : ℝ) - 1) := by
            rw [Int.fract, hfl, Int.cast_sub, Int.cast_one]
          linarith [hmem.2, ht.1]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · have hlt : (⌊t₀⌋ : ℝ) < t₀ := by
        have hge : (⌊t₀⌋ : ℝ) ≤ t₀ := Int.floor_le t₀
        rcases hge.eq_or_lt with h | h
        · exfalso
          exact hfrac (sub_eq_zero.2 h.symm)
        · exact h
      have hgt : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
      have hloc : b_per =ᶠ[𝓝 t₀] fun t ↦ b (t - ⌊t₀⌋) := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hlt, hgt⟩) fun t ht ↦ ?_
        have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
        simp only [b_per]
        rw [Int.fract, hfl]
      exact ((b.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hloc
  let h : ℝ → ℝ := fun t ↦ 1 - I_b⁻¹ * b_per t
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const.sub (contDiff_const.mul hb_per_contDiff)
  have hh_per : Periodic h 1 := fun t ↦ by simp [h, b_per, Int.fract_add_one]
  have hh_int : ∫ t in (0 : ℝ)..1, h t = 0 := by
    have hb_eq : ∫ t in (0 : ℝ)..1, b_per t = I_b := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne (volume : Measure ℝ) (1 : ℝ)] with t ht1 hmem
      rw [uIoc_of_le zero_le_one] at hmem
      have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.2
        ⟨by simpa using hmem.1.le, lt_of_le_of_ne (by simpa using hmem.2) (by simpa using ht1)⟩
      simp only [b_per]
      rw [Int.fract, hfl, Int.cast_zero, sub_zero]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t ↦ I_b⁻¹ * b_per t) volume 0 1 :=
      ((hb_per_contDiff.continuous).const_mul _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hb_eq, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hb_int_pos.ne', sub_self]
  let S : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h s
  have hS_deriv : ∀ t, HasDerivAt S (h t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cd.continuous.intervalIntegrable 0 t)
      (hh_cd.continuous.stronglyMeasurableAtFilter _ _) hh_cd.continuous.continuousAt
  have hS_deriv_eq : deriv S = h := funext fun t ↦ (hS_deriv t).deriv
  have hS_cd : ContDiff ℝ ∞ S :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hS_deriv t).differentiableAt, by rwa [hS_deriv_eq]⟩
  have hS_per : Periodic S 1 := fun t ↦ by
    have hsub : S (t + 1) - S t = ∫ s in t..(t + 1), h s :=
      intervalIntegral.integral_interval_sub_left (hh_cd.continuous.intervalIntegrable 0 (t + 1))
        (hh_cd.continuous.intervalIntegrable 0 t)
    rw [hh_per.intervalIntegral_add_eq t 0, zero_add, hh_int] at hsub
    exact sub_eq_zero.1 hsub
  let M : ℝ := 1 + I_b⁻¹
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (inv_nonneg.2 hb_int_pos.le)
  have hh_bound : ∀ t, |h t| ≤ M := fun t ↦ by
    have hb0 : 0 ≤ b_per t := b.nonneg
    have hb1 : b_per t ≤ 1 := b.le_one
    have hinv : 0 ≤ I_b⁻¹ := inv_nonneg.2 hb_int_pos.le
    rw [abs_le]
    constructor <;> nlinarith
  have hfrac_one : ∀ t, η ≤ Int.fract t → deriv S t = 1 := by
    intro t ht
    rw [hS_deriv_eq]
    have hnot : Int.fract t ∉ Function.support b := by
      rw [hb_supp, mem_Ioo, not_and_or]
      right
      linarith
    simp [h, b_per, Function.notMem_support.1 hnot]
  refine ⟨S, M, hS_cd, hM1, fun t ↦ ?_, fun t ↦ by rw [hS_deriv_eq]; exact hh_bound t,
    hfrac_one, fun {a b'} hab {α c} hα ↦ ?_⟩
  · have hper_eq : S t = S (Int.fract t) := by
      have hz := (hS_per.zsmul ⌊t⌋) (Int.fract t)
      rw [zsmul_eq_mul, mul_one, Int.fract_add_floor] at hz
      exact hz
    rw [hper_eq]
    have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hfr1 : Int.fract t < 1 := Int.fract_lt_one t
    calc |S (Int.fract t)|
        = ‖∫ s in (0 : ℝ)..(Int.fract t), h s‖ := by simp [S, Real.norm_eq_abs]
      _ ≤ M * |Int.fract t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
            simpa [Real.norm_eq_abs] using hh_bound s
      _ = M * Int.fract t := by rw [sub_zero, abs_of_nonneg hfr0]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hfr1.le (zero_le_one.trans hM1)
      _ = M := mul_one M
  · let lo : ℝ := min (α * a + c) (α * b' + c)
    let hi : ℝ := max (α * a + c) (α * b' + c)
    have hlo_hi : lo ≤ hi := min_le_max
    have hdiff : hi - lo = |α| * (b' - a) := by
      rcases le_total 0 α with hα0 | hα0
      · rw [abs_of_nonneg hα0]
        simp only [lo, hi, min_eq_left (by nlinarith : α * a + c ≤ α * b' + c),
          max_eq_right (by nlinarith : α * a + c ≤ α * b' + c)]
        ring
      · rw [abs_of_nonpos hα0]
        simp only [lo, hi, min_eq_right (by nlinarith : α * b' + c ≤ α * a + c),
          max_eq_left (by nlinarith : α * b' + c ≤ α * a + c)]
        ring
    let K : Finset ℤ := Finset.Icc ⌊lo⌋ ⌊hi⌋
    let U : Set ℝ := ⋃ k ∈ K, Ico (k : ℝ) (k + η)
    have hsub : {t ∈ Icc a b' | deriv S (α * t + c) ≠ 1} ⊆
        (fun t ↦ α * t + c) ⁻¹' U := by
      intro t ht
      have hmem : α * t + c ∈ Icc lo hi := by
        rcases le_total 0 α with hα0 | hα0
        · exact ⟨min_le_of_left_le (by nlinarith [ht.1.1]),
            le_max_of_le_right (by nlinarith [ht.1.2])⟩
        · exact ⟨min_le_of_right_le (by nlinarith [ht.1.2]),
            le_max_of_le_left (by nlinarith [ht.1.1])⟩
      have hlt : Int.fract (α * t + c) < η := by
        by_contra hge
        exact ht.2 (hfrac_one (α * t + c) (not_lt.1 hge))
      refine mem_preimage.2 (mem_iUnion₂.2 ⟨⌊α * t + c⌋, Finset.mem_Icc.2
        ⟨Int.floor_mono hmem.1, Int.floor_mono hmem.2⟩, ?_⟩)
      refine ⟨Int.floor_le _, ?_⟩
      linarith [Int.fract_add_floor (α * t + c)]
    have hpre : volume ((fun t ↦ α * t + c) ⁻¹' U) = ENNReal.ofReal |α|⁻¹ * volume U := by
      have hcomp : (fun t ↦ α * t + c) ⁻¹' U =
          (fun t ↦ α * t) ⁻¹' ((fun y ↦ y + c) ⁻¹' U) := rfl
      rw [hcomp, Real.volume_preimage_mul_left hα, measure_preimage_add_right, abs_inv]
    have hU : volume U ≤ ENNReal.ofReal ((hi - lo + 2) * η) := by
      have hcard : (K.card : ℝ) ≤ hi - lo + 2 := by
        rw [Int.card_Icc]
        have hfl_le : (⌊hi⌋ : ℝ) ≤ hi := Int.floor_le hi
        have hlt_fl : lo - 1 < ⌊lo⌋ := by linarith [Int.lt_floor_add_one lo]
        have hsub_nn : 0 ≤ ⌊hi⌋ + 1 - ⌊lo⌋ := by
          have := Int.floor_mono hlo_hi
          omega
        rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hsub_nn]
        push_cast
        linarith
      calc volume U
          ≤ ∑ k ∈ K, volume (Ico (k : ℝ) ((k : ℝ) + η)) := measure_biUnion_finset_le K _
        _ = ∑ _k ∈ K, ENNReal.ofReal η := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.volume_Ico, add_sub_cancel_left]
        _ = (K.card : ℝ≥0∞) * ENNReal.ofReal η := by simp
        _ = ENNReal.ofReal (K.card : ℝ) * ENNReal.ofReal η := by simp
        _ = ENNReal.ofReal ((K.card : ℝ) * η) := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
        _ ≤ ENNReal.ofReal ((hi - lo + 2) * η) := ENNReal.ofReal_le_ofReal (by gcongr)
    calc volume {t ∈ Icc a b' | deriv S (α * t + c) ≠ 1}
        ≤ volume ((fun t ↦ α * t + c) ⁻¹' U) := measure_mono hsub
      _ = ENNReal.ofReal |α|⁻¹ * volume U := hpre
      _ ≤ ENNReal.ofReal |α|⁻¹ * ENNReal.ofReal ((hi - lo + 2) * η) := by gcongr
      _ = ENNReal.ofReal (|α|⁻¹ * ((hi - lo + 2) * η)) :=
          (ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))).symm
      _ = ENNReal.ofReal ((b' - a) * η + 2 * η / |α|) := by
          rw [hdiff]
          congr 1
          have hαpos : |α| ≠ 0 := abs_ne_zero.2 hα
          field_simp

/-! ### Section 2: Box Stripe Measure Bound, Cube Covering, and Iterative Step -/

/-- Coordinate box in `Euc d` associated with coordinate bounds `a, b`. -/
private def coordBox {d : ℕ} (a b : Fin d → ℝ) : Set (Euc d) :=
  {x | ∀ i, x i ∈ Icc (a i) (b i)}

private lemma coordBox_eq_image {d : ℕ} (a b : Fin d → ℝ) :
    coordBox a b = WithLp.toLp 2 '' (univ.pi fun i ↦ Icc (a i) (b i)) := by
  ext x
  simp only [coordBox, mem_ofPred_eq, mem_image, mem_univ_pi]
  exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ by rw [← hyx]; exact hy i⟩

private lemma isCompact_coordBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (coordBox a b) := by
  rw [coordBox_eq_image]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous

private lemma measurableSet_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (coordBox a b) :=
  (isCompact_coordBox a b).measurableSet

private lemma volume_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (coordBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_coordBox a b).nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' coordBox a b = univ.pi fun i ↦ Icc (a i) (b i) := by
    ext x; simp only [coordBox, mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Icc]
  rw [hpre, volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc

private def openCoordBox {d : ℕ} (a b : Fin d → ℝ) : Set (Euc d) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}

private lemma isOpen_openCoordBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openCoordBox a b) := by
  have heq : openCoordBox a b =
      ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Ioo (a i) (b i) := by
    ext x; simp [openCoordBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Along a nonzero direction `v`, the set in a coordinate box `B` where `S' (N ⟪v, x⟫) ≠ 1`
has measure at most `2 η * volume B` for sufficiently large `N`. -/
private theorem volume_box_stripe_le {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hab : ∀ i, a i ≤ b i)
    {v : Euc (m + 1)} {j : Fin (m + 1)} (hvj : v j ≠ 0)
    {S : ℝ → ℝ} (hS_cont : Continuous (deriv S)) {η N : ℝ} (hη0 : 0 < η) (hN : 0 < N)
    (hS : ∀ {a₀ b₀ : ℝ}, a₀ ≤ b₀ → ∀ {α c : ℝ}, α ≠ 0 →
      volume {t ∈ Icc a₀ b₀ | deriv S (α * t + c) ≠ 1} ≤
        ENNReal.ofReal ((b₀ - a₀) * η + 2 * η / |α|))
    (hN_large : 2 / (N * |v j|) ≤ b j - a j) :
    volume {x ∈ coordBox a b | deriv S (N * ⟪v, x⟫_ℝ) ≠ 1} ≤
      ENNReal.ofReal (2 * η) * volume (coordBox a b) := by
  let E_set : Set (Euc (m + 1)) := {x ∈ coordBox a b | deriv S (N * ⟪v, x⟫_ℝ) ≠ 1}
  have hE_meas : MeasurableSet E_set := by
    have hcont : Continuous fun x : Euc (m + 1) ↦ deriv S (N * ⟪v, x⟫_ℝ) :=
      hS_cont.comp (continuous_const.mul (continuous_const.inner continuous_id))
    exact (measurableSet_coordBox a b).inter (hcont.measurable (measurableSet_singleton 1).compl)
  let e : (ℝ × (Fin m → ℝ)) → Euc (m + 1) :=
    fun p ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) j p.1 p.2)
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm
  rw [← he.measure_preimage hE_meas.nullMeasurableSet]
  let P : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' E_set
  have hP_meas : MeasurableSet P := hE_meas.preimage he.measurable
  have hP_eq : P = {p : ℝ × (Fin m → ℝ) |
      p.1 ∈ Icc (a j) (b j) ∧
      (∀ k : Fin m, p.2 k ∈ Icc (a (j.succAbove k)) (b (j.succAbove k))) ∧
      deriv S ((N * v j) * p.1 + N * ∑ k : Fin m, v (j.succAbove k) * p.2 k) ≠ 1} := by
    ext ⟨t, y⟩
    simp only [P, E_set, coordBox, mem_preimage, mem_ofPred_eq, e]
    have hinner : ⟪v, WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) j t y)⟫_ℝ =
        v j * t + ∑ k : Fin m, v (j.succAbove k) * y k := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [mul_comm t (v j)]
      exact congrArg (v j * t + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    have hbox : (∀ i : Fin (m + 1), WithLp.toLp 2
          (Fin.insertNth (α := fun _ ↦ ℝ) j t y) i ∈ Icc (a i) (b i)) ↔
        t ∈ Icc (a j) (b j) ∧
          ∀ k : Fin m, y k ∈ Icc (a (j.succAbove k)) (b (j.succAbove k)) := by
      simp [j.forall_iff_succAbove]
    rw [hbox, hinner, show N * (v j * t + ∑ k : Fin m, v (j.succAbove k) * y k) =
      N * v j * t + N * ∑ k : Fin m, v (j.succAbove k) * y k by ring, and_assoc]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hP_meas]
  let Y : Set (Fin m → ℝ) := univ.pi fun k ↦ Icc (a (j.succAbove k)) (b (j.succAbove k))
  have hY_meas : MeasurableSet Y := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hle_ind : ∀ y : Fin m → ℝ, volume ((fun t ↦ (t, y)) ⁻¹' P) ≤
      Y.indicator (fun _ ↦ ENNReal.ofReal (2 * η * (b j - a j))) y := by
    intro y
    by_cases hy : y ∈ Y
    · rw [indicator_of_mem hy]
      have hslice : (fun t ↦ (t, y)) ⁻¹' P = {t ∈ Icc (a j) (b j) |
          deriv S ((N * v j) * t + N * ∑ k : Fin m, v (j.succAbove k) * y k) ≠ 1} := by
        ext t
        have hy' : ∀ k : Fin m, y k ∈ Icc (a (j.succAbove k)) (b (j.succAbove k)) :=
          fun k ↦ hy k (mem_univ k)
        simp only [hP_eq, mem_preimage, mem_ofPred_eq]
        exact ⟨fun ⟨ht, _, hd⟩ ↦ ⟨ht, hd⟩, fun ⟨ht, hd⟩ ↦ ⟨ht, hy', hd⟩⟩
      rw [hslice]
      refine (hS (hab j) (mul_ne_zero hN.ne' hvj)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_mul, abs_of_pos hN]
      have h2 : 2 * η / (N * |v j|) ≤ (b j - a j) * η := by
        rw [div_eq_mul_inv, mul_assoc, mul_comm η, ← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hN_large hη0.le
      linarith
    · rw [indicator_of_notMem hy]
      have hempty : (fun t ↦ (t, y)) ⁻¹' P = ∅ := by
        ext t
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro ht; rw [hP_eq] at ht; exact hy fun k _ ↦ ht.2.1 k
      simp [hempty]
  calc ∫⁻ y, volume ((fun t ↦ (t, y)) ⁻¹' P)
      ≤ ∫⁻ y, Y.indicator (fun _ ↦ ENNReal.ofReal (2 * η * (b j - a j))) y :=
        lintegral_mono hle_ind
    _ = ENNReal.ofReal (2 * η * (b j - a j)) * volume Y := by
        rw [lintegral_indicator hY_meas, setLIntegral_const, mul_comm]
    _ = (ENNReal.ofReal (2 * η) * ENNReal.ofReal (b j - a j)) *
          ∏ k : Fin m, ENNReal.ofReal (b (j.succAbove k) - a (j.succAbove k)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [Y]; rw [volume_pi, Measure.pi_pi]
        exact Finset.prod_congr rfl fun k _ ↦ Real.volume_Icc
    _ = ENNReal.ofReal (2 * η) * volume (coordBox a b) := by
        rw [mul_assoc, volume_coordBox a b,
          Fin.prod_univ_succAbove (fun i ↦ ENNReal.ofReal (b i - a i)) j]

/-- Covering a compact set `G` inside an open set `U` by finitely many pairwise disjoint closed
coordinate boxes of small diameter, losing less than `δ` in measure after shrinking each box. -/
private theorem exists_disjoint_cubes_cover {m : ℕ}
    {G U : Set (Euc (m + 1))} (hG : IsCompact G) (hU : IsOpen U) (hGU : G ⊆ U)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    ∃ (M : Finset (Fin (m + 1) → ℤ))
      (a b a' b' : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℝ)
      (c : (Fin (m + 1) → ℤ) → Euc (m + 1)),
      (∀ p ∈ M, ∀ i, a p i < a' p i ∧ a' p i < b' p i ∧ b' p i < b p i) ∧
      (∀ p ∈ M, coordBox (a p) (b p) ⊆ U) ∧
      (∀ p ∈ M, c p ∈ coordBox (a p) (b p)) ∧
      (∀ p ∈ M, ∀ x ∈ coordBox (a p) (b p), dist x (c p) < r₀) ∧
      (M : Set (Fin (m + 1) → ℤ)).PairwiseDisjoint (fun p ↦ coordBox (a p) (b p)) ∧
      volume (G \ ⋃ p ∈ M, coordBox (a' p) (b' p)) < ENNReal.ofReal δ := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · refine ⟨∅, 0, 0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp,
      by simpa using ENNReal.ofReal_pos.2 hδ⟩
  obtain ⟨ρ₀, hρ₀, hthick⟩ := hG.exists_cthickening_subset_open hU hGU
  let dimSqrt : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hdimSqrt : 0 < dimSqrt := Real.sqrt_pos.2 (by positivity)
  have htend : Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k * dimSqrt) atBot (𝓝 0) := by
    have h2 : Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
    simpa using h2.mul_const dimSqrt
  obtain ⟨k, hk₀⟩ := eventually_atBot.1
    ((tendsto_order.1 htend).2 (min ρ₀ r₀) (lt_min hρ₀ hr₀))
  have hk : (2 : ℝ) ^ k * dimSqrt < min ρ₀ r₀ := hk₀ k le_rfl
  let s : ℝ := (2 : ℝ) ^ k
  have hs_pos : 0 < s := zpow_pos two_pos k
  have hs_lt_rho : s * dimSqrt < ρ₀ := hk.trans_le (min_le_left _ _)
  have hs_lt_r0 : s * dimSqrt < r₀ := hk.trans_le (min_le_right _ _)
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)
  let G₀ : Set (Fin (m + 1) → ℝ) := WithLp.toLp 2 ⁻¹' G
  have hG₀_cpt : IsCompact G₀ := eL.symm.toHomeomorph.isCompact_preimage.2 hG
  obtain ⟨R₀, hR₀⟩ := hG₀_cpt.isBounded.subset_closedBall 0
  let B_int : ℤ := ⌈R₀ / s⌉ + 1
  let M : Finset (Fin (m + 1) → ℤ) :=
    (Fintype.piFinset fun _ ↦ Finset.Icc (-B_int) B_int).filter fun p ↦
      (TauCeti.dyadicCube k p ∩ G₀).Nonempty
  have hG₀_sub : G₀ ⊆ ⋃ p ∈ M, TauCeti.dyadicCube k p := by
    intro x hx
    refine mem_iUnion₂.2 ⟨TauCeti.dyadicIndex k x, Finset.mem_filter.2 ⟨?_, ?_⟩,
      TauCeti.mem_dyadicCube_dyadicIndex k x⟩
    · rw [Fintype.mem_piFinset]
      intro i
      have hxi : |x i| ≤ R₀ := by
        have hball := hR₀ hx
        rw [mem_closedBall_zero_iff] at hball
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hball
      have hR₀_nn : 0 ≤ R₀ := (abs_nonneg _).trans hxi
      have hdiv_le : x i / s ≤ (B_int : ℝ) := by
        have h1 := div_le_div_of_nonneg_right (le_of_abs_le hxi) hs_pos.le
        have h2 := Int.le_ceil (R₀ / s)
        push_cast [B_int]; linarith
      have hdiv_ge : -(B_int : ℝ) ≤ x i / s := by
        have h1 := div_le_div_of_nonneg_right (neg_le_of_abs_le hxi) hs_pos.le
        have h2 := Int.le_ceil (R₀ / s)
        rw [neg_div] at h1
        push_cast [B_int]; linarith
      rw [Finset.mem_Icc, TauCeti.dyadicIndex_apply]
      refine ⟨Int.le_floor.2 (by simpa [s] using hdiv_ge), ?_⟩
      calc ⌊x i / s⌋ ≤ ⌊(B_int : ℝ)⌋ := Int.floor_mono hdiv_le
        _ = B_int := Int.floor_intCast _
    · exact ⟨x, TauCeti.mem_dyadicCube_dyadicIndex k x, hx⟩
  let f_err : ℝ → ℝ := fun t ↦ (M.card : ℝ) * s ^ (m + 1) * (1 - (1 - 4 * t) ^ (m + 1))
  have hf_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f_err t < δ :=
    ((by fun_prop : Continuous f_err).continuousAt.tendsto.eventually
      (gt_mem_nhds (by simpa [f_err] using hδ)))
  obtain ⟨r_θ, hr_θ, hr_ball⟩ := Metric.eventually_nhds_iff.1 hf_ev
  let θ : ℝ := min (1 / 16) (r_θ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hr_θ)
  have hθ_lt : θ < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_err : f_err θ < δ := hr_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_θ))
  let a : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℝ := fun p i ↦ (p i : ℝ) * s + θ * s
  let b : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℝ :=
    fun p i ↦ ((p i : ℝ) + 1) * s - θ * s
  let a' : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℝ := fun p i ↦ (p i : ℝ) * s + 2 * θ * s
  let b' : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℝ :=
    fun p i ↦ ((p i : ℝ) + 1) * s - 2 * θ * s
  let c : (Fin (m + 1) → ℤ) → Euc (m + 1) :=
    fun p ↦ WithLp.toLp 2 (fun i ↦ ((p i : ℝ) + 2⁻¹) * s)
  have hbox_sub_dyadic : ∀ p, coordBox (a p) (b p) ⊆
      WithLp.toLp 2 '' TauCeti.dyadicCube k p := by
    intro p x hx
    refine ⟨x.ofLp, ?_, rfl⟩
    rw [TauCeti.dyadicCube_eq_pi]
    intro i _
    exact ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩
  have hdist_dyadic : ∀ (p : Fin (m + 1) → ℤ) (x y : Fin (m + 1) → ℝ),
      x ∈ TauCeti.dyadicCube k p → y ∈ TauCeti.dyadicCube k p →
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ s * dimSqrt := by
    intro p x y hx hy
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin (m + 1), ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) i‖ ^ 2 ≤
        (m + 1 : ℕ) * s ^ 2 := by
      have hterm : ∀ i : Fin (m + 1),
          ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) i‖ ^ 2 ≤ s ^ 2 := by
        intro i
        rw [TauCeti.dyadicCube_eq_pi] at hx hy
        have habs : |x i - y i| ≤ s :=
          abs_le.2 ⟨by linarith [(hx i (mem_univ i)).1, (hy i (mem_univ i)).2],
            by linarith [(hx i (mem_univ i)).2, (hy i (mem_univ i)).1]⟩
        simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)
    calc Real.sqrt (∑ i : Fin (m + 1), ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) i‖ ^ 2)
        ≤ Real.sqrt ((m + 1 : ℕ) * s ^ 2) := Real.sqrt_le_sqrt hsum
      _ = s * dimSqrt := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs_pos.le, mul_comm]
  refine ⟨M, a, b, a', b', c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ i; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro p hp x hx
    obtain ⟨x₀, hx₀_dy, hx₀_G⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨x', hx'_dy, rfl⟩ := hbox_sub_dyadic p hx
    have hdist : dist (WithLp.toLp 2 x') (WithLp.toLp 2 x₀) < ρ₀ :=
      (hdist_dyadic p x' x₀ hx'_dy hx₀_dy).trans_lt hs_lt_rho
    exact hthick (mem_cthickening_of_dist_le _ _ ρ₀ G (by simpa [G₀] using hx₀_G) hdist.le)
  · intro p _ i; simp only [c, a, b, mem_Icc]; constructor <;> nlinarith
  · intro p _ x hx
    obtain ⟨x', hx'_dy, rfl⟩ := hbox_sub_dyadic p hx
    exact (hdist_dyadic p x' _ hx'_dy (TauCeti.centre_mem_dyadicCube k p)).trans_lt hs_lt_r0
  · intro p _ q _ hpq
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxp hxq
    obtain ⟨x₁, hx₁, h1⟩ := hbox_sub_dyadic p hxp
    obtain ⟨x₂, hx₂, h2⟩ := hbox_sub_dyadic q hxq
    have hx₁₂ : x₁ = x₂ := by simpa using congrArg WithLp.ofLp (h1.trans h2.symm)
    subst hx₁₂
    exact Set.disjoint_left.1 (TauCeti.disjoint_dyadicCube.2 hpq) hx₁ hx₂
  · rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
      ((hG.measurableSet.diff (Finset.measurableSet_biUnion M fun p _ ↦
        measurableSet_coordBox (a' p) (b' p))).nullMeasurableSet)]
    have hpre_sub : WithLp.toLp 2 ⁻¹' (G \ ⋃ p ∈ M, coordBox (a' p) (b' p)) ⊆
        ⋃ p ∈ M, (TauCeti.dyadicCube k p \ (univ.pi fun i ↦ Icc (a' p i) (b' p i))) := by
      intro x ⟨hxG, hxnot⟩
      obtain ⟨p, hpM, hxp⟩ := mem_iUnion₂.1 (hG₀_sub (by simpa [G₀] using hxG))
      exact mem_iUnion₂.2 ⟨p, hpM, hxp, fun hxin ↦
        hxnot (mem_iUnion₂.2 ⟨p, hpM, fun i ↦ hxin i (mem_univ i)⟩)⟩
    have hvol_diff : ∀ p,
        volume (TauCeti.dyadicCube k p \ (univ.pi fun i ↦ Icc (a' p i) (b' p i))) =
          ENNReal.ofReal (s ^ (m + 1) * (1 - (1 - 4 * θ) ^ (m + 1))) := by
      intro p
      have hsub_pi : (univ.pi fun i ↦ Icc (a' p i) (b' p i)) ⊆ TauCeti.dyadicCube k p := by
        intro x hx; rw [TauCeti.dyadicCube_eq_pi]
        intro i _
        exact ⟨by nlinarith [(hx i (mem_univ i)).1], by nlinarith [(hx i (mem_univ i)).2]⟩
      have hvol_pi : volume (univ.pi fun i ↦ Icc (a' p i) (b' p i)) =
          ENNReal.ofReal (((1 - 4 * θ) * s) ^ (m + 1)) := by
        rw [volume_pi, Measure.pi_pi]
        have hprod : ∏ i : Fin (m + 1), volume (Icc (a' p i) (b' p i)) =
            ∏ _i : Fin (m + 1), ENNReal.ofReal ((1 - 4 * θ) * s) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Real.volume_Icc]; congr 1; simp only [a', b']; ring
        rw [hprod, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by nlinarith)]
      rw [measure_sdiff hsub_pi
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
        (by rw [hvol_pi]; exact ENNReal.ofReal_ne_top), TauCeti.volume_dyadicCube,
        Fintype.card_fin, hvol_pi,
        ← ENNReal.ofReal_sub _ (pow_nonneg (mul_nonneg (by linarith) hs_pos.le) _)]
      congr 1; dsimp [s]; rw [mul_pow]; ring
    calc volume (WithLp.toLp 2 ⁻¹' (G \ ⋃ p ∈ M, coordBox (a' p) (b' p)))
        ≤ volume (⋃ p ∈ M,
            (TauCeti.dyadicCube k p \ (univ.pi fun i ↦ Icc (a' p i) (b' p i)))) :=
          measure_mono hpre_sub
      _ ≤ ∑ p ∈ M,
            volume (TauCeti.dyadicCube k p \ (univ.pi fun i ↦ Icc (a' p i) (b' p i))) :=
          measure_biUnion_finset_le M _
      _ = ENNReal.ofReal (f_err θ) := by
          simp_rw [hvol_diff, Finset.sum_const, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [f_err]; ring
      _ < ENNReal.ofReal δ := ENNReal.ofReal_lt_ofReal_iff hδ |>.2 hθ_err

/-- Single iterative correction step for Alberti's theorem: given compact `G ⊆ U` in an open
set `U` of finite measure, continuous `R` bounded by `α` on `U`, and periodic sawtooth `S` with
bound `M`, produces smooth compactly supported `ψ` with `tsupport ψ ⊆ U` and compact `G' ⊆ G`
such that `‖R - ∇ ψ‖ < β` on `G'`, `|ψ| ≤ κ`, `‖∇ ψ‖ ≤ M * α + β / 2`, and
`volume (G \ G')` is controlled by `δ` and `η * volume U`. -/
private theorem exists_alberti_step {m : ℕ}
    {G U : Set (Euc (m + 1))} (hG : IsCompact G) (hU : IsOpen U) (hGU : G ⊆ U)
    (hU_vol : volume U < ⊤) {R : Euc (m + 1) → Euc (m + 1)}
    (hR_cont : Continuous R) {α : ℝ} (hα : 0 < α) (hR_bd : ∀ x ∈ U, ‖R x‖ ≤ α)
    {S : ℝ → ℝ} {M η : ℝ} (hS_cd : ContDiff ℝ ∞ S) (hM1 : 1 ≤ M)
    (hS_bd : ∀ t, |S t| ≤ M) (hS'_bd : ∀ t, |deriv S t| ≤ M) (hη0 : 0 < η)
    (hS_stripe : ∀ {a₀ b₀ : ℝ}, a₀ ≤ b₀ → ∀ {α₀ c₀ : ℝ}, α₀ ≠ 0 →
      volume {t ∈ Icc a₀ b₀ | deriv S (α₀ * t + c₀) ≠ 1} ≤
        ENNReal.ofReal ((b₀ - a₀) * η + 2 * η / |α₀|))
    {β δ κ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (ψ : Euc (m + 1) → ℝ) (G' : Set (Euc (m + 1))),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
        IsCompact G' ∧ G' ⊆ G ∧
        (∀ x, |ψ x| ≤ κ) ∧ (∀ x, ‖gradient ψ x‖ ≤ M * α + β / 2) ∧
        (∀ x ∈ G', ‖R x - gradient ψ x‖ < β) ∧
        volume (G \ G') < ENNReal.ofReal δ + ENNReal.ofReal (2 * η) * volume U := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | _hG_ne
  · refine ⟨0, ∅, contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero],
      isCompact_empty, Subset.rfl, fun _ ↦ by simpa using hκ.le,
      fun _ ↦ by
        simp only [gradient, fderiv_zero, Pi.zero_apply, map_zero, norm_zero]
        positivity, by simp, ?_⟩
    simp only [sdiff_empty, measure_empty]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) le_self_add
  obtain ⟨ρ₀, hρ₀, hthick⟩ := hG.exists_cthickening_subset_open hU hGU
  let U₀ : Set (Euc (m + 1)) := thickening ρ₀ G
  let L : Set (Euc (m + 1)) := cthickening ρ₀ G
  have hU₀L : U₀ ⊆ L := thickening_subset_cthickening ρ₀ G
  have hL_cpt : IsCompact L :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hG.isBounded.cthickening
  have hR_uc : UniformContinuousOn R L :=
    hL_cpt.uniformContinuousOn_of_continuous hR_cont.continuousOn
  obtain ⟨r₀, hr₀, hr₀_uc⟩ :=
    Metric.uniformContinuousOn_iff.1 hR_uc (β / 2) (half_pos hβ)
  obtain ⟨K_idx, a, b, a', b', c, hbox_ord, hbox_U₀, hc_mem, hbox_rad, hbox_disj, hcov_vol⟩ :=
    exists_disjoint_cubes_cover hG isOpen_thickening (self_subset_thickening hρ₀ G) hr₀ hδ
  have hbox_U : ∀ p ∈ K_idx, coordBox (a p) (b p) ⊆ U := fun p hp ↦
    (hbox_U₀ p hp).trans (hU₀L.trans hthick)
  have hc_L : ∀ p ∈ K_idx, c p ∈ L := fun p hp ↦ hU₀L (hbox_U₀ p hp (hc_mem p hp))
  have hcut : ∀ p : Fin (m + 1) → ℤ, ∃ (χ : Euc (m + 1) → ℝ) (D : ℝ),
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      (p ∈ K_idx → coordBox (a' p) (b' p) ⊆ interior (χ ⁻¹' {1})) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ openCoordBox (a p) (b p) ∧
      0 ≤ D ∧ ∀ x, ‖gradient χ x‖ ≤ D := by
    intro p
    by_cases hp : p ∈ K_idx
    · have hsub : coordBox (a' p) (b' p) ⊆ openCoordBox (a p) (b p) := fun x hx i ↦
        ⟨(hbox_ord p hp i).1.trans_le (hx i).1, (hx i).2.trans_lt (hbox_ord p hp i).2.2⟩
      obtain ⟨χ, D, hχ_cd, hχ_rg, hχ_int, hχ_cpt, hχ_ts, hD0, _, hD_grad⟩ :=
        (isCompact_coordBox (a' p) (b' p)).exists_contDiff_cutoff_with_bounds
          (isOpen_openCoordBox (a p) (b p)) hsub
      exact ⟨χ, D, hχ_cd, hχ_rg, fun _ ↦ hχ_int, hχ_cpt, hχ_ts, hD0, hD_grad⟩
    · refine ⟨0, 0, contDiff_const, ?_, fun h ↦ absurd h hp, HasCompactSupport.zero,
        by simp [tsupport_zero], le_rfl,
        fun _ ↦ by
          simp only [gradient, fderiv_zero, Pi.zero_apply, map_zero, norm_zero, le_rfl]⟩
      rintro y ⟨_, rfl⟩; exact ⟨le_rfl, zero_le_one⟩
  choose χ D hχ_cd hχ_rg hχ_int hχ_cpt hχ_ts hD0 hD_grad using hcut
  let v : (Fin (m + 1) → ℤ) → Euc (m + 1) := fun p ↦ R (c p)
  have hj_ex : ∀ p, v p ≠ 0 → ∃ j : Fin (m + 1), v p j ≠ 0 := fun p hv ↦ by
    by_contra hnot; push Not at hnot; exact hv (PiLp.ext hnot)
  let j_dir : (Fin (m + 1) → ℤ) → Fin (m + 1) := fun p ↦
    if hv : v p = 0 then 0 else Classical.choose (hj_ex p hv)
  have hvj_ne : ∀ p, v p ≠ 0 → v p (j_dir p) ≠ 0 := fun p hv ↦ by
    simp only [j_dir, dite_eq_right hv]; exact Classical.choose_spec (hj_ex p hv)
  let D_sum : ℝ := ∑ p ∈ K_idx, D p
  have hD_sum0 : 0 ≤ D_sum := Finset.sum_nonneg fun p _ ↦ hD0 p
  let N_box : ℝ := ∑ p ∈ K_idx,
    if hv : v p = 0 then 0 else 2 / ((b p (j_dir p) - a p (j_dir p)) * |v p (j_dir p)|)
  let N : ℝ := max 1 (max (M / κ) (max (2 * M * D_sum / β) N_box))
  have hN_pos : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hN_kappa : M / N ≤ κ := by
    have hMκ : M / κ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hN_pos]; rw [div_le_iff₀ hκ] at hMκ; linarith
  have hN_D : ∀ p ∈ K_idx, (M / N) * D p ≤ β / 2 := fun p hp ↦ by
    have hDp : D p ≤ D_sum := Finset.single_le_sum (fun q _ ↦ hD0 q) hp
    have h1 : 2 * M * D_sum ≤ N * β := (div_le_iff₀ hβ).1
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    calc (M / N) * D p ≤ (M * D_sum) / N := by rw [div_mul_eq_mul_div]; gcongr
      _ ≤ β / 2 := by rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
  have hN_box : ∀ p ∈ K_idx, v p ≠ 0 →
      2 / (N * |v p (j_dir p)|) ≤ b p (j_dir p) - a p (j_dir p) := fun p hp hv ↦ by
    have hj_ord := hbox_ord p hp (j_dir p)
    have hba : 0 < b p (j_dir p) - a p (j_dir p) := by linarith [hj_ord.1, hj_ord.2.1, hj_ord.2.2]
    have hvj : 0 < |v p (j_dir p)| := abs_pos.2 (hvj_ne p hv)
    have hterm : 2 / ((b p (j_dir p) - a p (j_dir p)) * |v p (j_dir p)|) ≤ N_box := by
      have hnonneg : ∀ q ∈ K_idx, 0 ≤ if hvq : v q = 0 then (0 : ℝ) else
          2 / ((b q (j_dir q) - a q (j_dir q)) * |v q (j_dir q)|) := fun q hq ↦ by
        split_ifs with hvq
        · exact le_rfl
        · have hq_ord := hbox_ord q hq (j_dir q)
          exact div_nonneg zero_le_two
            (mul_nonneg (by linarith [hq_ord.1, hq_ord.2.1, hq_ord.2.2]) (abs_nonneg _))
      simpa only [dite_eq_right hv] using Finset.single_le_sum hnonneg hp
    have hleN : 2 / ((b p (j_dir p) - a p (j_dir p)) * |v p (j_dir p)|) ≤ N :=
      hterm.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ (mul_pos hba hvj)] at hleN
    rw [div_le_iff₀ (mul_pos hN_pos hvj)]; nlinarith
  let g : (Fin (m + 1) → ℤ) → Euc (m + 1) → ℝ := fun p x ↦
    if v p = 0 then 0 else χ p x * (S (N * ⟪v p, x⟫_ℝ) / N)
  let ψ : Euc (m + 1) → ℝ := fun x ↦ ∑ p ∈ K_idx, g p x
  have hg_cd : ∀ p, ContDiff ℝ ∞ (g p) := fun p ↦ by
    by_cases hv : v p = 0
    · rw [show g p = fun _ ↦ 0 from funext fun x ↦ ite_eq_left hv]; exact contDiff_const
    · rw [show g p = fun x ↦ χ p x * (S (N * ⟪v p, x⟫_ℝ) / N)
          from funext fun x ↦ ite_eq_right hv]
      have hinner : ContDiff ℝ ∞ (fun x : Euc (m + 1) ↦ N * ⟪v p, x⟫_ℝ) :=
        contDiff_const.mul ((InnerProductSpace.toDual ℝ _ (v p)).contDiff)
      exact (hχ_cd p).mul ((hS_cd.comp hinner).div_const N)
  have hg_supp_χ : ∀ p, Function.support (g p) ⊆ Function.support (χ p) := fun p x hx ↦ by
    by_contra hnot
    exact hx (by by_cases hv : v p = 0 <;> simp [g, hv, Function.notMem_support.1 hnot])
  have hg_ts : ∀ p ∈ K_idx, tsupport (g p) ⊆ openCoordBox (a p) (b p) := fun p _ ↦
    (closure_mono (hg_supp_χ p)).trans (hχ_ts p)
  have hψ_cd : ContDiff ℝ ∞ ψ := ContDiff.sum fun p _ ↦ hg_cd p
  have hψ_supp_sub : Function.support ψ ⊆ ⋃ p ∈ K_idx, tsupport (g p) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (Finset.sum_eq_zero fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (mem_iUnion₂.2 ⟨p, hp, h⟩))
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (K_idx.isCompact_biUnion fun p _ ↦ hχ_cpt p)
      fun x hx ↦ let ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hψ_supp_sub hx)
        mem_iUnion₂.2 ⟨p, hp, closure_mono (hg_supp_χ p) hxp⟩
  have hψ_ts : tsupport ψ ⊆ U := by
    refine (closure_minimal hψ_supp_sub
      (isClosed_biUnion_finset fun p _ ↦ isClosed_tsupport (g p))).trans ?_
    exact iUnion₂_subset fun p hp ↦ (hg_ts p hp).trans
      ((show openCoordBox (a p) (b p) ⊆ coordBox (a p) (b p) from fun x hx i ↦
        ⟨(hx i).1.le, (hx i).2.le⟩).trans (hbox_U p hp))
  have hψ_loc : ∀ p ∈ K_idx, ∀ x ∈ openCoordBox (a p) (b p), ψ =ᶠ[𝓝 x] g p :=
    fun p hp x hx ↦ by
      filter_upwards [(isOpen_openCoordBox (a p) (b p)).mem_nhds hx] with y hy
      refine Finset.sum_eq_single p (fun q hq hqp ↦ ?_) (fun hnp ↦ absurd hp hnp)
      by_contra hne
      have hy_q : y ∈ coordBox (a q) (b q) := fun i ↦
        ⟨((hg_ts q hq (subset_tsupport (g q) hne)) i).1.le,
          ((hg_ts q hq (subset_tsupport (g q) hne)) i).2.le⟩
      exact Set.disjoint_left.1 (hbox_disj hp hq hqp.symm)
        (fun i ↦ ⟨(hy i).1.le, (hy i).2.le⟩) hy_q
  have hψ_abs : ∀ x, |ψ x| ≤ κ := fun x ↦ by
    by_cases hex : ∃ p ∈ K_idx, x ∈ openCoordBox (a p) (b p)
    · obtain ⟨p, hp, hxp⟩ := hex
      rw [(hψ_loc p hp x hxp).eq_of_nhds]
      by_cases hv : v p = 0
      · simp [g, hv, hκ.le]
      · rw [show g p x = χ p x * (S (N * ⟪v p, x⟫_ℝ) / N) from ite_eq_right hv]
        have hχx := hχ_rg p (mem_range_self x)
        calc |χ p x * (S (N * ⟪v p, x⟫_ℝ) / N)|
            = |χ p x| * (|S (N * ⟪v p, x⟫_ℝ)| / |N|) := by rw [abs_mul, abs_div]
          _ ≤ 1 * (M / N) := by
              rw [abs_of_nonneg hχx.1, abs_of_pos hN_pos]
              gcongr
              · exact hχx.2
              · exact hS_bd _
          _ ≤ κ := by rw [one_mul]; exact hN_kappa
    · have hx0 : ψ x = 0 := Finset.sum_eq_zero fun p hp ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hex ⟨p, hp, hg_ts p hp hmem⟩
      rw [hx0, abs_zero]; exact hκ.le
  have hg_grad : ∀ p (hv : v p ≠ 0) x,
      gradient (g p) x = χ p x • (deriv S (N * ⟪v p, x⟫_ℝ) • v p) +
        (S (N * ⟪v p, x⟫_ℝ) / N) • gradient (χ p) x := fun p hv x ↦ by
    have hL : HasFDerivAt (fun y : Euc (m + 1) ↦ N * ⟪v p, y⟫_ℝ)
        (N • InnerProductSpace.toDual ℝ _ (v p)) x := by
      simpa only [InnerProductSpace.toDual_apply_apply] using
        (InnerProductSpace.toDual ℝ _ (v p)).hasFDerivAt.const_mul N
    have hS_at : HasFDerivAt (fun y ↦ S (N * ⟪v p, y⟫_ℝ) / N)
        (InnerProductSpace.toDual ℝ _ (deriv S (N * ⟪v p, x⟫_ℝ) • v p)) x := by
      have hcomp :=
        (hS_cd.differentiable (by simp) (N * ⟪v p, x⟫_ℝ)).hasDerivAt.comp_hasFDerivAt x hL
      have hdiv' : HasFDerivAt (fun y ↦ S (N * ⟪v p, y⟫_ℝ) / N)
          (N⁻¹ • (deriv S (N * ⟪v p, x⟫_ℝ) •
            (N • InnerProductSpace.toDual ℝ _ (v p)))) x := by
        simpa only [div_eq_inv_mul, Function.comp_def] using hcomp.const_mul N⁻¹
      convert hdiv' using 1
      ext w
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      field_simp
    have hχ_at : HasFDerivAt (χ p) (InnerProductSpace.toDual ℝ _ (gradient (χ p) x)) x :=
      ((hχ_cd p).differentiable (by simp) x).hasGradientAt.hasFDerivAt
    have hmul0 : HasFDerivAt (fun y ↦ χ p y * (S (N * ⟪v p, y⟫_ℝ) / N))
        (InnerProductSpace.toDual ℝ _ (χ p x • (deriv S (N * ⟪v p, x⟫_ℝ) • v p) +
          (S (N * ⟪v p, x⟫_ℝ) / N) • gradient (χ p) x)) x := by
      convert hχ_at.mul hS_at using 1
      ext w
      simp only [map_add, map_smul, add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [show g p = fun y ↦ χ p y * (S (N * ⟪v p, y⟫_ℝ) / N)
      from funext fun y ↦ ite_eq_right hv]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hmul0.hasGradientAt.gradient
  have hψ_grad_bd : ∀ x, ‖gradient ψ x‖ ≤ M * α + β / 2 := fun x ↦ by
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    by_cases hex : ∃ p ∈ K_idx, x ∈ openCoordBox (a p) (b p)
    · obtain ⟨p, hp, hxp⟩ := hex
      rw [show gradient ψ x = gradient (g p) x from by
        rw [gradient, gradient, (hψ_loc p hp x hxp).fderiv_eq]]
      by_cases hv : v p = 0
      · rw [show g p = 0 from by ext y; simp [g, hv]]
        simp only [gradient, fderiv_zero, Pi.zero_apply, map_zero, norm_zero]
        positivity
      · rw [hg_grad p hv x]
        have hχx := hχ_rg p (mem_range_self x)
        have hvp : ‖v p‖ ≤ α := hR_bd (c p) (hbox_U p hp (hc_mem p hp))
        have h1 : ‖χ p x • (deriv S (N * ⟪v p, x⟫_ℝ) • v p)‖ ≤ M * α := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |χ p x| * (|deriv S (N * ⟪v p, x⟫_ℝ)| * ‖v p‖)
              ≤ 1 * (M * α) := by
                rw [abs_of_nonneg hχx.1]
                gcongr
                · exact hχx.2
                · exact hS'_bd _
            _ = M * α := one_mul _
        have h2 : ‖(S (N * ⟪v p, x⟫_ℝ) / N) • gradient (χ p) x‖ ≤ β / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
          calc (|S (N * ⟪v p, x⟫_ℝ)| / N) * ‖gradient (χ p) x‖
              ≤ (M / N) * D p := by
                gcongr
                · exact hS_bd _
                · exact hD_grad p x
            _ ≤ β / 2 := hN_D p hp
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · have h0 : ψ =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen (⋃ p ∈ K_idx, tsupport (g p))ᶜ :=
          (isClosed_biUnion_finset fun p _ ↦ isClosed_tsupport (g p)).isOpen_compl
        have hx_not : x ∈ (⋃ p ∈ K_idx, tsupport (g p))ᶜ := fun hmem ↦
          let ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hmem; hex ⟨p, hp, hg_ts p hp hxp⟩
        filter_upwards [hopen.mem_nhds hx_not] with y hy
        exact Finset.sum_eq_zero fun p hp ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (mem_iUnion₂.2 ⟨p, hp, hmem⟩)
      rw [show gradient ψ x = 0 from by rw [gradient, h0.fderiv_eq]; simp, norm_zero]
      positivity
  let good : (Fin (m + 1) → ℤ) → Set (Euc (m + 1)) := fun p ↦
    if v p = 0 then coordBox (a' p) (b' p)
    else coordBox (a' p) (b' p) ∩ {x | deriv S (N * ⟪v p, x⟫_ℝ) = 1}
  let G' : Set (Euc (m + 1)) := G ∩ ⋃ p ∈ K_idx, good p
  have hgood_cpt : ∀ p, IsCompact (good p) := fun p ↦ by
    by_cases hv : v p = 0
    · simpa [good, hv] using isCompact_coordBox (a' p) (b' p)
    · rw [show good p = coordBox (a' p) (b' p) ∩ {x | deriv S (N * ⟪v p, x⟫_ℝ) = 1} from
        ite_eq_right hv]
      have hcont : Continuous fun x : Euc (m + 1) ↦ deriv S (N * ⟪v p, x⟫_ℝ) :=
        (hS_cd.continuous_deriv (by simp)).comp
          (continuous_const.mul (continuous_const.inner continuous_id))
      exact (isCompact_coordBox (a' p) (b' p)).inter_right (isClosed_singleton.preimage hcont)
  refine ⟨ψ, G', hψ_cd, hψ_cpt, hψ_ts,
    hG.inter_right (K_idx.isCompact_biUnion fun p _ ↦ hgood_cpt p).isClosed,
    inter_subset_left, hψ_abs, hψ_grad_bd, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hx_good⟩ := mem_iUnion₂.1 hx.2
    have hx_box' : x ∈ coordBox (a' p) (b' p) := by
      by_cases hv : v p = 0
      · simpa [good, hv] using hx_good
      · dsimp [good] at hx_good; rw [ite_eq_right hv] at hx_good; exact hx_good.1
    have hx_open : x ∈ openCoordBox (a p) (b p) := fun i ↦
      ⟨(hbox_ord p hp i).1.trans_le (hx_box' i).1,
        (hx_box' i).2.trans_lt (hbox_ord p hp i).2.2⟩
    have hx_box : x ∈ coordBox (a p) (b p) := fun i ↦ ⟨(hx_open i).1.le, (hx_open i).2.le⟩
    have hgrad_eq : gradient ψ x = v p := by
      rw [gradient, (hψ_loc p hp x hx_open).fderiv_eq]
      by_cases hv : v p = 0
      · rw [show g p = 0 from by ext y; simp [g, hv], hv]; simp
      · change gradient (g p) x = v p
        rw [hg_grad p hv x]
        have hχ1 : χ p =ᶠ[𝓝 x] 1 := by
          filter_upwards [isOpen_interior.mem_nhds (hχ_int p hp hx_box')] with y hy
          exact interior_subset hy
        have hgradχ : gradient (χ p) x = 0 := by rw [gradient, hχ1.fderiv_eq]; simp
        have hd1 : deriv S (N * ⟪v p, x⟫_ℝ) = 1 := by
          dsimp [good] at hx_good; rw [ite_eq_right hv] at hx_good; exact hx_good.2
        rw [hχ1.eq_of_nhds, Pi.one_apply, hd1, hgradχ, smul_zero, add_zero, one_smul, one_smul]
    rw [hgrad_eq, ← dist_eq_norm]
    exact (hr₀_uc x (hU₀L (hbox_U₀ p hp hx_box)) (c p) (hc_L p hp)
      (hbox_rad p hp x hx_box)).trans (half_lt_self hβ)
  · have hsub : G \ G' ⊆
        (G \ ⋃ p ∈ K_idx, coordBox (a' p) (b' p)) ∪
          ⋃ p ∈ K_idx, (coordBox (a' p) (b' p) \ good p) := by
      intro x ⟨hxG, hxnot⟩
      by_cases hxU : x ∈ ⋃ p ∈ K_idx, coordBox (a' p) (b' p)
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
        exact Or.inr (mem_iUnion₂.2 ⟨p, hp, hxp,
          fun hgd ↦ hxnot ⟨hxG, mem_iUnion₂.2 ⟨p, hp, hgd⟩⟩⟩)
      · exact Or.inl ⟨hxG, hxU⟩
    have hstripe : ∀ p ∈ K_idx, volume (coordBox (a' p) (b' p) \ good p) ≤
        ENNReal.ofReal (2 * η) * volume (coordBox (a p) (b p)) := fun p hp ↦ by
      by_cases hv : v p = 0
      · simp [good, hv]
      · have hsub_p : coordBox (a' p) (b' p) \ good p ⊆
            {x ∈ coordBox (a p) (b p) | deriv S (N * ⟪v p, x⟫_ℝ) ≠ 1} := by
          intro x ⟨hx1, hx2⟩
          dsimp [good] at hx2; rw [ite_eq_right hv] at hx2
          refine ⟨fun i ↦ ⟨(hbox_ord p hp i).1.le.trans (hx1 i).1,
            (hx1 i).2.trans (hbox_ord p hp i).2.2.le⟩, fun h ↦ hx2 ⟨hx1, h⟩⟩
        exact (measure_mono hsub_p).trans (volume_box_stripe_le
          (fun i ↦ (hbox_ord p hp i).1.le.trans ((hbox_ord p hp i).2.1.le.trans
            (hbox_ord p hp i).2.2.le))
          (hvj_ne p hv) (hS_cd.continuous_deriv (by simp)) hη0 hN_pos hS_stripe (hN_box p hp hv))
    have hsum_vol : ∑ p ∈ K_idx, volume (coordBox (a p) (b p)) ≤ volume U := by
      rw [← measure_biUnion_finset hbox_disj fun p _ ↦ measurableSet_coordBox (a p) (b p)]
      exact measure_mono (iUnion₂_subset hbox_U)
    have htail_le : ∑ p ∈ K_idx, volume (coordBox (a' p) (b' p) \ good p) ≤
        ENNReal.ofReal (2 * η) * volume U := by
      calc ∑ p ∈ K_idx, volume (coordBox (a' p) (b' p) \ good p)
          ≤ ∑ p ∈ K_idx, ENNReal.ofReal (2 * η) * volume (coordBox (a p) (b p)) :=
            Finset.sum_le_sum hstripe
        _ = ENNReal.ofReal (2 * η) * ∑ p ∈ K_idx, volume (coordBox (a p) (b p)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (2 * η) * volume U := by gcongr
    have htail_ne : ∑ p ∈ K_idx, volume (coordBox (a' p) (b' p) \ good p) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU_vol.ne) htail_le
    calc volume (G \ G')
        ≤ volume ((G \ ⋃ p ∈ K_idx, coordBox (a' p) (b' p)) ∪
            ⋃ p ∈ K_idx, (coordBox (a' p) (b' p) \ good p)) := measure_mono hsub
      _ ≤ volume (G \ ⋃ p ∈ K_idx, coordBox (a' p) (b' p)) +
            volume (⋃ p ∈ K_idx, (coordBox (a' p) (b' p) \ good p)) := measure_union_le _ _
      _ ≤ volume (G \ ⋃ p ∈ K_idx, coordBox (a' p) (b' p)) +
            ∑ p ∈ K_idx, volume (coordBox (a' p) (b' p) \ good p) :=
          add_le_add_right (measure_biUnion_finset_le K_idx _) _
      _ < ENNReal.ofReal δ + ENNReal.ofReal (2 * η) * volume U :=
          ENNReal.add_lt_add_of_lt_of_le htail_ne hcov_vol htail_le

/-! ### Section 3: Main Scalar Alberti Theorem -/

private structure AlbertiIterate (m : ℕ) where
  G : Set (Euc (m + 1))
  U : Set (Euc (m + 1))
  R : Euc (m + 1) → Euc (m + 1)
  hG_cpt : IsCompact G
  hU_open : IsOpen U
  hGU : G ⊆ U
  hR_cont : Continuous R

/-- **Alberti's Lusin theorem for gradients**: given an open set `Ω` of finite Lebesgue measure in
`EuclideanSpace ℝ (Fin n)`, an `AEStronglyMeasurable` vector field `T`, and `ε > 0`, there exist
a compactly supported `C¹` function `φ : EuclideanSpace ℝ (Fin n) → ℝ` with
`tsupport φ ⊆ Ω` and a compact subset `K ⊆ Ω` with `volume (Ω \ K) < ENNReal.ofReal ε`
such that `gradient φ x = T x` and `fderiv ℝ φ x v = ⟪T x, v⟫_ℝ` for all `x ∈ K`. -/
theorem alberti_lusin_gradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_vol : volume Ω < ⊤)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : AEStronglyMeasurable T (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
        IsCompact K ∧ K ⊆ Ω ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
        (∀ x ∈ K, gradient φ x = T x) ∧
        (∀ x ∈ K, ∀ v, fderiv ℝ φ x v = ⟪T x, v⟫_ℝ) := by
  classical
  cases n with
  | zero =>
    refine ⟨0, Ω, contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero],
      Set.Subsingleton.isCompact (Set.subsingleton_of_subsingleton), Subset.rfl,
      by simpa using ENNReal.ofReal_pos.2 hε, fun _ _ ↦ Subsingleton.elim _ _,
      fun x _ v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  | succ m =>
    have : (volume.restrict Ω).WeaklyRegular := WeaklyRegular.restrict_of_measure_ne_top hΩ_vol.ne
    have hΩ_ne : (volume.restrict Ω) Ω ≠ ⊤ := by
      simpa [Measure.restrict_apply_univ] using hΩ_vol.ne
    obtain ⟨F, hFΩ, hF_closed, hF_vol, hTF⟩ :=
      hT.exists_isClosed_measure_sdiff_lt_continuousOn hΩ_open.measurableSet.nullMeasurableSet
        hΩ_ne (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 4)).ne'
    have hF_vol' : volume (Ω \ F) < ENNReal.ofReal (ε / 4) := by
      rwa [Measure.restrict_apply' hΩ_open.measurableSet, inter_eq_left.2 sdiff_subset] at hF_vol
    have htend : Tendsto (fun R : ℕ ↦ volume (F \ closedBall 0 (R : ℝ))) atTop (𝓝 0) := by
      have h_inter : (⋂ R : ℕ, F \ closedBall (0 : Euc (m + 1)) (R : ℝ)) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false,
          not_forall, not_and, not_not]
        obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
        exact ⟨R, fun _ ↦ mem_closedBall_zero_iff.2 hR⟩
      have hfin : volume (F \ closedBall (0 : Euc (m + 1)) (0 : ℕ)) ≠ ⊤ :=
        ne_top_of_le_ne_top hΩ_vol.ne (measure_mono (sdiff_subset.trans hFΩ))
      have htend_aux := tendsto_measure_iInter_atTop
        (fun R ↦ (hF_closed.measurableSet.diff measurableSet_closedBall).nullMeasurableSet)
        (fun a b hab _ hx ↦ ⟨hx.1, fun hb ↦
          hx.2 (closedBall_subset_closedBall (Nat.cast_le.2 hab) hb)⟩) ⟨0, hfin⟩
      simpa only [Function.comp_def, h_inter, measure_empty] using htend_aux
    obtain ⟨R_rad, hR_rad⟩ := eventually_atTop.1
      ((tendsto_order.1 htend).2 (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.2 (by positivity)))
    have hR_vol := hR_rad R_rad le_rfl
    let K₀ : Set (Euc (m + 1)) := F ∩ closedBall 0 (R_rad : ℝ)
    have hK₀_cpt : IsCompact K₀ :=
      Metric.isCompact_of_isClosed_isBounded (hF_closed.inter isClosed_closedBall)
        (isBounded_closedBall.subset inter_subset_right)
    have hK₀Ω : K₀ ⊆ Ω := inter_subset_left.trans hFΩ
    have hK₀_vol : volume (Ω \ K₀) < ENNReal.ofReal (ε / 2) := by
      have hsub : Ω \ K₀ ⊆ (Ω \ F) ∪ (F \ closedBall 0 (R_rad : ℝ)) :=
        fun x ⟨hxΩ, hxnot⟩ ↦ by
          by_cases hxF : x ∈ F
          · exact Or.inr ⟨hxF, fun hball ↦ hxnot ⟨hxF, hball⟩⟩
          · exact Or.inl ⟨hxΩ, hxF⟩
      calc volume (Ω \ K₀)
          ≤ volume ((Ω \ F) ∪ (F \ closedBall 0 (R_rad : ℝ))) := measure_mono hsub
        _ ≤ volume (Ω \ F) + volume (F \ closedBall 0 (R_rad : ℝ)) := measure_union_le _ _
        _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := ENNReal.add_lt_add hF_vol' hR_vol
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hK₀_space : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀_cpt
    have hT_ext : ∀ i : Fin (m + 1), ∃ g : BoundedContinuousFunction (Euc (m + 1)) ℝ,
        ∀ x ∈ K₀, g x = T x i := fun i ↦ by
      let fi : C(K₀, ℝ) :=
        ⟨_, ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp_continuousOn
          (hTF.mono inter_subset_left)).domRestrict⟩
      obtain ⟨gi, _, hgi⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
        (BoundedContinuousFunction.mkOfCompact fi) hK₀_cpt.isClosed
      refine ⟨gi, fun x hx ↦ ?_⟩
      simpa [fi, BoundedContinuousFunction.mkOfCompact] using
        congrFun (congrArg DFunLike.coe hgi) ⟨x, hx⟩
    choose g_ext hg_ext using hT_ext
    let R₀ : Euc (m + 1) → Euc (m + 1) := fun x ↦ WithLp.toLp 2 (fun i ↦ g_ext i x)
    have hR₀_cont : Continuous R₀ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ (g_ext i).continuous)
    have hR₀_eq : ∀ x ∈ K₀, R₀ x = T x := fun x hx ↦ PiLp.ext fun i ↦ hg_ext i x hx
    obtain ⟨ρ₀, hρ₀, hL₀Ω⟩ := hK₀_cpt.exists_cthickening_subset_open hΩ_open hK₀Ω
    let U₀ : Set (Euc (m + 1)) := thickening ρ₀ K₀
    let L₀ : Set (Euc (m + 1)) := cthickening ρ₀ K₀
    have hU₀L₀ : U₀ ⊆ L₀ := thickening_subset_cthickening ρ₀ K₀
    have hL₀_cpt : IsCompact L₀ :=
      Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK₀_cpt.isBounded.cthickening
    have hR₀_bd_ex : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ x ∈ L₀, ‖R₀ x‖ ≤ B₀ := by
      rcases L₀.eq_empty_or_nonempty with hL_empty | hL_ne
      · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hL_empty] at hx⟩
      · obtain ⟨x_max, -, hx_max⟩ :=
          hL₀_cpt.exists_isMaxOn hL_ne hR₀_cont.norm.continuousOn
        exact ⟨‖R₀ x_max‖ + 1, by positivity,
          fun x hx ↦ (hx_max hx).trans (by linarith)⟩
    obtain ⟨B₀, hB₀, hR₀_bd⟩ := hR₀_bd_ex
    let δ : ℕ → ℝ := fun k ↦ ε / (2 : ℝ) ^ (k + 3)
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
    let η : ℕ → ℝ := fun k ↦ min (1 / 8) (δ k / (8 * (volume.real Ω + 1)))
    have hη_pos : ∀ k, 0 < η k := fun k ↦
      lt_min (by norm_num) (div_pos (hδ_pos k) (by positivity))
    have hS_ex : ∀ k : ℕ, ∃ (S : ℝ → ℝ) (M : ℝ),
        ContDiff ℝ ∞ S ∧ 1 ≤ M ∧ (∀ t, |S t| ≤ M) ∧ (∀ t, |deriv S t| ≤ M) ∧
          (∀ t, η k ≤ Int.fract t → deriv S t = 1) ∧
          ∀ {a b : ℝ}, a ≤ b → ∀ {α c : ℝ}, α ≠ 0 →
            volume {t ∈ Icc a b | deriv S (α * t + c) ≠ 1} ≤
              ENNReal.ofReal ((b - a) * η k + 2 * η k / |α|) :=
      fun k ↦ exists_periodic_sawtooth_antiderivative (hη_pos k)
        ((min_le_left _ _).trans_lt (by norm_num))
    choose S M hS_cd hM1 hS_bd hS'_bd _ hS_stripe using hS_ex
    let α : ℕ → ℝ := fun k ↦ match k with
      | 0 => B₀ + 1
      | k + 1 => (1 / 2 : ℝ) ^ (k + 1) / (M (k + 1) + 1)
    have hα_pos : ∀ k, 0 < α k := fun k ↦ match k with
      | 0 => by positivity
      | k + 1 => div_pos (by positivity) (by linarith [hM1 (k + 1)])
    have hstep_ex : ∀ (k : ℕ) (st : AlbertiIterate m),
        (∀ x ∈ st.U, ‖st.R x‖ ≤ α k) → st.U ⊆ U₀ →
        ∃ (st' : AlbertiIterate m) (ψ : Euc (m + 1) → ℝ),
          ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ st.U ∧
          st'.G ⊆ st.G ∧ st'.U ⊆ st.U ∧
          st'.R = (fun x ↦ st.R x - gradient ψ x) ∧
          (∀ x, |ψ x| ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
          (∀ x, ‖gradient ψ x‖ ≤ M k * α k + α (k + 1) / 2) ∧
          (∀ x ∈ st'.U, ‖st'.R x‖ ≤ α (k + 1)) ∧
          volume (st.G \ st'.G) < ENNReal.ofReal (δ k) := by
      intro k st hbd hsubU₀
      have hU_vol : volume st.U < ⊤ :=
        lt_of_le_of_lt (measure_mono (hsubU₀.trans (hU₀L₀.trans hL₀Ω))) hΩ_vol
      obtain ⟨ψ, G', hψ_cd, hψ_cpt, hψ_ts, hG'_cpt, hG'G, hψ_abs, hψ_grad_bd,
        hG'_err, hvol_diff⟩ :=
        exists_alberti_step st.hG_cpt st.hU_open st.hGU hU_vol st.hR_cont (hα_pos k) hbd
          (hS_cd k) (hM1 k) (hS_bd k) (hS'_bd k) (hη_pos k) (hS_stripe k)
          (hα_pos (k + 1)) (half_pos (hδ_pos k))
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
      let R' : Euc (m + 1) → Euc (m + 1) := fun x ↦ st.R x - gradient ψ x
      have hgrad_cont : Continuous (gradient ψ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
      have hR'_cont : Continuous R' := st.hR_cont.sub hgrad_cont
      let U' : Set (Euc (m + 1)) := {x ∈ st.U | ‖R' x‖ < α (k + 1)}
      have hvol_lt : volume (st.G \ G') < ENNReal.ofReal (δ k) := by
        have hvol_sub : volume st.U ≤ ENNReal.ofReal (volume.real Ω) := by
          rw [measureReal_def, ENNReal.ofReal_toReal hΩ_vol.ne]
          exact measure_mono (hsubU₀.trans (hU₀L₀.trans hL₀Ω))
        have h2 : ENNReal.ofReal (2 * η k) * volume st.U ≤ ENNReal.ofReal (δ k / 4) := by
          calc ENNReal.ofReal (2 * η k) * volume st.U
              ≤ ENNReal.ofReal (2 * η k) * ENNReal.ofReal (volume.real Ω) :=
                mul_le_mul_of_nonneg_left hvol_sub (by positivity)
            _ = ENNReal.ofReal (2 * η k * volume.real Ω) :=
                (ENNReal.ofReal_mul (by linarith [hη_pos k])).symm
            _ ≤ ENNReal.ofReal (δ k / 4) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hη_le : η k ≤ δ k / (8 * (volume.real Ω + 1)) := min_le_right _ _
                have hvr : 0 ≤ volume.real Ω := measureReal_nonneg
                calc 2 * η k * volume.real Ω
                    ≤ 2 * (δ k / (8 * (volume.real Ω + 1))) * volume.real Ω :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hη_le two_pos.le) hvr
                  _ = (δ k / 4) * (volume.real Ω / (volume.real Ω + 1)) := by
                      field_simp; ring
                  _ ≤ δ k / 4 :=
                      mul_le_of_le_one_right (div_nonneg (hδ_pos k).le (by norm_num))
                        (div_le_one_of_le₀ (by linarith) (by positivity))
        refine hvol_diff.trans_le ?_
        calc ENNReal.ofReal (δ k / 2) + ENNReal.ofReal (2 * η k) * volume st.U
            ≤ ENNReal.ofReal (δ k / 2) + ENNReal.ofReal (δ k / 4) := add_le_add le_rfl h2
          _ = ENNReal.ofReal (3 * δ k / 4) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal (δ k) := ENNReal.ofReal_le_ofReal (by linarith [hδ_pos k])
      exact ⟨⟨G', U', R', hG'_cpt, st.hU_open.inter (isOpen_lt hR'_cont.norm continuous_const),
        fun x hx ↦ ⟨st.hGU (hG'G hx), hG'_err x hx⟩, hR'_cont⟩, ψ, hψ_cd, hψ_cpt, hψ_ts,
        hG'G, fun _ hx ↦ hx.1, rfl, hψ_abs, hψ_grad_bd, fun x hx ↦ hx.2.le, hvol_lt⟩
    let SeqTy : ℕ → Type := fun k ↦
      { p : AlbertiIterate m × (Euc (m + 1) → ℝ) //
        (∀ x ∈ p.1.U, ‖p.1.R x‖ ≤ α k) ∧ p.1.U ⊆ U₀ }
    let seq : (k : ℕ) → SeqTy k := Nat.rec
      ⟨(⟨K₀, U₀, R₀, hK₀_cpt, isOpen_thickening,
          self_subset_thickening hρ₀ K₀, hR₀_cont⟩, 0),
        fun x hx ↦ (hR₀_bd x (hU₀L₀ hx)).trans (by dsimp [α]; linarith), Subset.rfl⟩
      fun k prev ↦
        let res := hstep_ex k prev.1.1 prev.2.1 prev.2.2
        ⟨(Classical.choose res, Classical.choose (Classical.choose_spec res)),
          (Classical.choose_spec (Classical.choose_spec res)).2.2.2.2.2.2.2.2.1,
          (Classical.choose_spec (Classical.choose_spec res)).2.2.2.2.1.trans prev.2.2⟩
    let st : ℕ → AlbertiIterate m := fun k ↦ (seq k).1.1
    let ψ : ℕ → Euc (m + 1) → ℝ := fun k ↦ (seq (k + 1)).1.2
    have hstep_prop : ∀ k : ℕ,
        ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ tsupport (ψ k) ⊆ (st k).U ∧
        (st (k + 1)).G ⊆ (st k).G ∧ (st (k + 1)).U ⊆ (st k).U ∧
        (st (k + 1)).R = (fun x ↦ (st k).R x - gradient (ψ k) x) ∧
        (∀ x, |ψ k x| ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
        (∀ x, ‖gradient (ψ k) x‖ ≤ M k * α k + α (k + 1) / 2) ∧
        (∀ x ∈ (st (k + 1)).U, ‖(st (k + 1)).R x‖ ≤ α (k + 1)) ∧
        volume ((st k).G \ (st (k + 1)).G) < ENNReal.ofReal (δ k) := fun k ↦
      Classical.choose_spec (Classical.choose_spec
        (hstep_ex k (seq k).1.1 (seq k).2.1 (seq k).2.2))
    let u0 : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let u1 : ℕ → ℝ := fun k ↦ match k with
      | 0 => M 0 * α 0 + α 1 / 2
      | j + 1 => (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (j + 3)
    have hu0_sum : Summable u0 := by
      simpa only [u0, pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
    have hu1_sum : Summable u1 := by
      rw [← summable_nat_add_iff 1]
      have h2 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 3)) := by
        simpa only [pow_add] using summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 3)
      simpa only [u0, u1] using hu0_sum.add h2
    have hψ_bound0 : ∀ k x, ‖iteratedFDeriv ℝ 0 (ψ k) x‖ ≤ u0 k := fun k x ↦ by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hstep_prop k).2.2.2.2.2.2.1 x
    have hψ_bound1 : ∀ k x, ‖iteratedFDeriv ℝ 1 (ψ k) x‖ ≤ u1 k := fun k x ↦ by
      rw [norm_iteratedFDeriv_one, ← toDual_gradient, LinearIsometryEquiv.norm_map]
      have hbd := (hstep_prop k).2.2.2.2.2.2.2.1 x
      cases k with
      | zero => exact hbd
      | succ j =>
        refine hbd.trans ?_
        have hM_le : M (j + 1) * α (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
          dsimp [α]
          rw [mul_div_assoc', div_le_iff₀ (by linarith [hM1 (j + 1)])]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
          nlinarith
        have hα_le : α (j + 2) / 2 ≤ (1 / 2 : ℝ) ^ (j + 3) := by
          dsimp [α]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 2) := by positivity
          have hM_ge : 1 ≤ M (j + 2) + 1 := by linarith [hM1 (j + 2)]
          calc (1 / 2 : ℝ) ^ (j + 2) / (M (j + 2) + 1) / 2
              ≤ (1 / 2 : ℝ) ^ (j + 2) / 1 / 2 := by gcongr
            _ = (1 / 2 : ℝ) ^ (j + 3) := by ring
        exact add_le_add hM_le hα_le
    let φ : Euc (m + 1) → ℝ := fun x ↦ ∑' k, ψ k x
    have hφ_cd : ContDiff ℝ 1 φ := by
      refine contDiff_tsum (v := fun j k ↦ if j = 0 then u0 k else u1 k)
        (fun k ↦ (hstep_prop k).1.of_le (by simp))
        (fun j hj ↦ ?_) (fun j k x hj ↦ ?_)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (WithTop.coe_le_coe.1 hj) with rfl | rfl
        · simp only [↓reduceIte]; exact hu0_sum
        · simp only [one_ne_zero, ↓reduceIte]; exact hu1_sum
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (WithTop.coe_le_coe.1 hj) with rfl | rfl
        · simp only [↓reduceIte]; exact hψ_bound0 k x
        · simp only [one_ne_zero, ↓reduceIte]; exact hψ_bound1 k x
    have hφ_supp : Function.support φ ⊆ L₀ := fun x hx ↦ by
      by_contra hxnot
      apply hx
      simp only [φ]
      have h0 : ∀ k, ψ k x = 0 := fun k ↦ image_eq_zero_of_notMem_tsupport
        fun h ↦ hxnot ((hstep_prop k).2.2.1.trans ((seq k).2.2.trans hU₀L₀) h)
      simp [h0]
    have hφ_cpt : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hL₀_cpt hφ_supp
    have hφ_ts : tsupport φ ⊆ Ω :=
      (closure_minimal hφ_supp hL₀_cpt.isClosed).trans hL₀Ω
    let K : Set (Euc (m + 1)) := ⋂ k : ℕ, (st k).G
    have hK_cpt : IsCompact K :=
      (st 0).hG_cpt.of_isClosed_subset (isClosed_iInter fun k ↦ (st k).hG_cpt.isClosed)
        (iInter_subset (fun k ↦ (st k).G) 0)
    have hK_K₀ : K ⊆ K₀ := iInter_subset (fun k ↦ (st k).G) 0
    have hK_Ω : K ⊆ Ω := hK_K₀.trans hK₀Ω
    have hK_vol : volume (Ω \ K) < ENNReal.ofReal ε := by
      have hsub : Ω \ K ⊆ (Ω \ K₀) ∪ ⋃ k : ℕ, ((st k).G \ (st (k + 1)).G) := by
        intro x ⟨hxΩ, hxnot⟩
        by_cases hxK₀ : x ∈ K₀
        · right
          have hx_not_all : ∃ k : ℕ, x ∉ (st k).G := by
            by_contra hall; push Not at hall; exact hxnot (mem_iInter.2 hall)
          let k₀ := Nat.find hx_not_all
          have hk₀_spec : x ∉ (st k₀).G := Nat.find_spec hx_not_all
          have hk₀_pos : 0 < k₀ := by
            by_contra hk0
            rw [Nat.eq_zero_of_not_pos hk0] at hk₀_spec
            exact hk₀_spec hxK₀
          obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
          rw [hk_eq] at hk₀_spec
          exact mem_iUnion.2 ⟨k, not_not.1 (Nat.find_min hx_not_all (by omega)), hk₀_spec⟩
        · exact Or.inl ⟨hxΩ, hxK₀⟩
      have hδ_eq : δ = fun k : ℕ ↦ (ε / 8) * (1 / 2 : ℝ) ^ k := by
        ext k; simp [δ, pow_add]; ring
      have hsum_r : Summable δ := by rw [hδ_eq]; exact summable_geometric_two.mul_left _
      have hsum_δ : ∑' k : ℕ, ENNReal.ofReal (δ k) ≤ ENNReal.ofReal (ε / 4) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hδ_pos k).le) hsum_r]
        refine ENNReal.ofReal_le_ofReal ?_
        have htsum : ∑' k : ℕ, δ k = ε / 4 := by
          rw [hδ_eq, tsum_mul_left, tsum_geometric_two]; ring
        linarith
      have hsum_diff : (∑' k : ℕ, volume ((st k).G \ (st (k + 1)).G)) <
          ENNReal.ofReal (ε / 2) := by
        have hle_sum : (∑' k : ℕ, volume ((st k).G \ (st (k + 1)).G)) ≤
            ∑' k : ℕ, ENNReal.ofReal (δ k) :=
          tsum_le_tsum fun k ↦ (hstep_prop k).2.2.2.2.2.2.2.2.2.le
        exact lt_of_le_of_lt (hle_sum.trans hsum_δ)
          (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
      calc volume (Ω \ K)
          ≤ volume ((Ω \ K₀) ∪ ⋃ k : ℕ, ((st k).G \ (st (k + 1)).G)) := measure_mono hsub
        _ ≤ volume (Ω \ K₀) + volume (⋃ k : ℕ, ((st k).G \ (st (k + 1)).G)) :=
            measure_union_le _ _
        _ ≤ volume (Ω \ K₀) + ∑' k : ℕ, volume ((st k).G \ (st (k + 1)).G) := by
            gcongr; exact measure_iUnion_le _
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add hK₀_vol hsum_diff
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hfderiv_tsum : ∀ x, HasFDerivAt φ (∑' k : ℕ, fderiv ℝ (ψ k) x) x := fun x ↦
      hasFDerivAt_tsum hu1_sum
        (fun k y ↦ ((hstep_prop k).1.differentiable (by simp) y).hasFDerivAt)
        (fun k y ↦ by simpa only [← norm_iteratedFDeriv_one] using hψ_bound1 k y)
        (Summable.of_norm_bounded hu0_sum fun k ↦ by
          rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hψ_bound0 k 0) x
    have hgrad_eq : ∀ x ∈ K, gradient φ x = T x := by
      intro x hx
      have hsum_fderiv : Summable (fun k : ℕ ↦ fderiv ℝ (ψ k) x) :=
        Summable.of_norm_bounded hu1_sum fun k ↦ by
          simpa only [← norm_iteratedFDeriv_one] using hψ_bound1 k x
      have hφ_grad : gradient φ x = ∑' k : ℕ, gradient (ψ k) x := by
        rw [gradient, (hfderiv_tsum x).fderiv]
        have hs := hsum_fderiv.hasSum.map
          (InnerProductSpace.toDual ℝ (Euc (m + 1))).symm.toLinearMap
          (InnerProductSpace.toDual ℝ (Euc (m + 1))).symm.continuous
        exact hs.tsum_eq.symm
      rw [hφ_grad]
      have hsum_grad : Summable (fun k : ℕ ↦ gradient (ψ k) x) :=
        Summable.of_norm_bounded hu1_sum fun k ↦ by
          rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _), toDual_gradient,
            ← norm_iteratedFDeriv_one]
          exact hψ_bound1 k x
      have htele : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, gradient (ψ k) x) atTop
          (𝓝 (R₀ x)) := by
        have hpart : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, gradient (ψ k) x = R₀ x - (st N).R x := by
          intro N; induction N with
          | zero => simp [st, seq]
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hR_eq := congrFun (hstep_prop N).2.2.2.2.2.1 x
            rw [hR_eq]; abel
        simp_rw [hpart]
        have hR_tend : Tendsto (fun N : ℕ ↦ (st N).R x) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun N ↦ (seq N).2.1 x ((st N).hGU (mem_iInter.1 hx N))) ?_
          rw [← tendsto_add_atTop_iff_nat 1]
          refine squeeze_zero (fun k ↦ (hα_pos (k + 1)).le) (fun k ↦ ?_)
            hu0_sum.tendsto_atTop_zero
          dsimp [α, u0]
          exact div_le_self (by positivity) (by linarith [hM1 (k + 1)])
        simpa only [sub_zero] using tendsto_const_nhds.sub hR_tend
      rw [tendsto_nhds_unique hsum_grad.hasSum.tendsto_sum_nat htele, hR₀_eq x (hK_K₀ hx)]
    refine ⟨φ, K, hφ_cd, hφ_cpt, hφ_ts, hK_cpt, hK_Ω, hK_vol, hgrad_eq, fun x hx v ↦ ?_⟩
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, hgrad_eq x hx]

/-! ### Section 4: Vector/Matrix Corollaries and Obstruction Witness -/

/-- **Vector-valued Alberti theorem**: for an `AEStronglyMeasurable` field of continuous linear
maps `T : E → (E →L[ℝ] E)` on an open set `Ω` of finite measure and `ε > 0`, there exist a
compactly supported `C¹` map `Φ : E → E` with `tsupport Φ ⊆ Ω` and a compact `K ⊆ Ω` with
`volume (Ω \ K) < ENNReal.ofReal ε` such that `fderiv ℝ Φ x = T x` on `K`. -/
theorem alberti_lusin_fderiv {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_vol : volume Ω < ⊤)
    {T : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hT : AEStronglyMeasurable T (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (K : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ 1 Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Ω ∧
        IsCompact K ∧ K ⊆ Ω ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
        ∀ x ∈ K, fderiv ℝ Φ x = T x := by
  cases n with
  | zero =>
    refine ⟨0, Ω, contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero],
      Set.Subsingleton.isCompact (Set.subsingleton_of_subsingleton), Subset.rfl,
      by simpa using ENNReal.ofReal_pos.2 hε, fun x _ ↦ ?_⟩
    ext v; have hv : v = 0 := Subsingleton.elim v 0; simp [hv]
  | succ m =>
    let T_row : Fin (m + 1) → Euc (m + 1) → Euc (m + 1) := fun i x ↦
      (InnerProductSpace.toDual ℝ _).symm ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp (T x))
    have hT_row : ∀ i, AEStronglyMeasurable (T_row i) (volume.restrict Ω) := fun i ↦ by
      let L : (Euc (m + 1) →L[ℝ] Euc (m + 1)) →L[ℝ] Euc (m + 1) :=
        ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.compL ℝ _ _ _ (PiLp.proj 2 (fun _ ↦ ℝ) i))
      exact L.continuous.comp_aestronglyMeasurable hT
    have hrow : ∀ i : Fin (m + 1), ∃ (φ : Euc (m + 1) → ℝ) (K : Set (Euc (m + 1))),
        ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          IsCompact K ∧ K ⊆ Ω ∧ volume (Ω \ K) < ENNReal.ofReal (ε / (2 * (m + 1))) ∧
          (∀ x ∈ K, ∀ v, fderiv ℝ φ x v = ⟪T_row i x, v⟫_ℝ) := fun i ↦ by
      obtain ⟨φ, K, h1, h2, h3, h4, h5, h6, _, h8⟩ :=
        alberti_lusin_gradient hΩ_open hΩ_vol (hT_row i)
          (by positivity : 0 < ε / (2 * (m + 1)))
      exact ⟨φ, K, h1, h2, h3, h4, h5, h6, h8⟩
    choose φ K_row hφ_cd hφ_cpt hφ_ts hK_cpt hK_Ω hK_vol hφ_fd using hrow
    let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)
    let Φ : Euc (m + 1) → Euc (m + 1) := fun x ↦ eL.symm (fun i ↦ φ i x)
    let K : Set (Euc (m + 1)) := ⋂ i : Fin (m + 1), K_row i
    have hΦ_supp : Function.support Φ ⊆ ⋃ i : Fin (m + 1), tsupport (φ i) := fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by ext i; simp [Φ, eL,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (mem_iUnion.2 ⟨i, h⟩)])
    have hK_vol' : volume (Ω \ K) < ENNReal.ofReal ε := by
      have hsub : Ω \ K ⊆ ⋃ i : Fin (m + 1), (Ω \ K_row i) := fun x ⟨hxΩ, hxnot⟩ ↦ by
        by_contra hnot
        exact hxnot (mem_iInter.2 fun i ↦ by
          by_contra hni; exact hnot (mem_iUnion.2 ⟨i, hxΩ, hni⟩))
      calc volume (Ω \ K)
          ≤ volume (⋃ i : Fin (m + 1), (Ω \ K_row i)) := measure_mono hsub
        _ ≤ ∑ i : Fin (m + 1), volume (Ω \ K_row i) := by
            simpa only [tsum_fintype] using measure_iUnion_le (fun i ↦ Ω \ K_row i)
        _ ≤ ∑ _i : Fin (m + 1), ENNReal.ofReal (ε / (2 * (m + 1))) :=
            Finset.sum_le_sum fun i _ ↦ (hK_vol i).le
        _ = ENNReal.ofReal (ε / 2) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; field_simp
        _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)
    refine ⟨Φ, K, eL.symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 hφ_cd),
      HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion hφ_cpt) hΦ_supp,
      (closure_minimal hΦ_supp (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _)).trans
        (iUnion_subset hφ_ts),
      (hK_cpt 0).of_isClosed_subset (isClosed_iInter fun i ↦ (hK_cpt i).isClosed)
        (iInter_subset K_row 0),
      (iInter_subset K_row 0).trans (hK_Ω 0), hK_vol', fun x hx ↦ ?_⟩
    have hfd_coord : ∀ i, HasFDerivAt (fun y ↦ φ i y)
        (InnerProductSpace.toDual ℝ _ (T_row i x)) x := fun i ↦ by
      convert ((hφ_cd i).differentiable one_ne_zero x).hasFDerivAt using 1
      ext v; exact (hφ_fd i x (mem_iInter.1 hx i) v).symm
    have hfd_Φ : HasFDerivAt Φ
        (eL.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦ InnerProductSpace.toDual ℝ _ (T_row i x))) x :=
      eL.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.2 hfd_coord)
    rw [hfd_Φ.fderiv]; ext v i; simp [T_row, eL]

/-- **Matrix-valued Alberti theorem**: for an `AEStronglyMeasurable` matrix field
`A : E → Matrix (Fin n) (Fin n) ℝ` on an open set `Ω` of finite measure and `ε > 0`, there
exist a compactly supported `C¹` map `Φ : E → E` with `tsupport Φ ⊆ Ω` and a compact
`K ⊆ Ω` with `volume (Ω \ K) < ENNReal.ofReal ε` such that
`(fderiv ℝ Φ x (PiLp.single 2 j 1)) i = A x i j` for all `x ∈ K` and `i, j : Fin n`. -/
theorem alberti_lusin_matrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_vol : volume Ω < ⊤)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (K : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ 1 Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Ω ∧
        IsCompact K ∧ K ⊆ Ω ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
        ∀ x ∈ K, ∀ i j, fderiv ℝ Φ x (PiLp.single 2 j 1) i = A x i j := by
  let L_mat : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Euc n →L[ℝ] Euc n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by ext v i; simp [Matrix.toEuclideanLin]
        map_smul' := fun c M ↦ by ext v i; simp [Matrix.toEuclideanLin] }
  let T : Euc n → (Euc n →L[ℝ] Euc n) := fun x ↦ L_mat (A x)
  obtain ⟨Φ, K, h1, h2, h3, h4, h5, h6, hfd⟩ := alberti_lusin_fderiv hΩ_open hΩ_vol
    (L_mat.continuous.comp_aestronglyMeasurable hA) hε
  refine ⟨Φ, K, h1, h2, h3, h4, h5, h6, fun x hx i j ↦ ?_⟩
  rw [hfd x hx]
  simp [L_mat, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- **Obstruction / sharpness witness**: there exists an open ball `Ω` of finite measure and a
bounded measurable vector field `T` on `ℝ¹` for which no `C¹` function `φ` satisfies
`gradient φ x = T x` everywhere on `Ω`, showing `K ≠ Ω` in general. -/
theorem exists_bounded_measurable_not_everywhere_gradient :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsOpen Ω ∧ volume Ω < ⊤ ∧ AEStronglyMeasurable T (volume.restrict Ω) ∧
        (∀ x, ‖T x‖ ≤ 1) ∧
        ¬ ∃ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
          ContDiff ℝ 1 φ ∧ ∀ x ∈ Ω, gradient φ x = T x := by
  let Ω : Set (Euc 1) := Metric.ball 0 2
  let T : Euc 1 → Euc 1 := fun x ↦ if 0 < x 0 then PiLp.single 2 (0 : Fin 1) (1 : ℝ) else 0
  have hT_meas : Measurable T :=
    Measurable.ite (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
      measurable_const measurable_const
  refine ⟨Ω, T, isOpen_ball, measure_ball_lt_top,
    hT_meas.stronglyMeasurable.aestronglyMeasurable, fun x ↦ ?_,
    fun ⟨φ, hφ_cd, hφ_eq⟩ ↦ ?_⟩
  · by_cases hx : 0 < x 0
    · simp [T, hx, PiLp.norm_single]
    · simp [T, hx]
  · have hcont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
    let x_seq : ℕ → Euc 1 := fun k ↦ WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 1)⁻¹)
    have hx_mem : ∀ k : ℕ, x_seq k ∈ Ω := fun k ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖x_seq k‖ = ((k : ℝ) + 1)⁻¹ := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
          sq_abs, Finset.sum_singleton, x_seq]
        rw [Real.sqrt_sq (by positivity)]
      rw [hnorm]
      exact (inv_le_one_of_one_le₀
        (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)).trans_lt (by norm_num)
    have hx_tend : Tendsto x_seq atTop (𝓝 0) := by
      have hcoord : ∀ _ : Fin 1, Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        fun _ ↦
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [x_seq, Function.comp_def, PiLp.continuousLinearEquiv_symm_apply] using
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.tendsto 0).comp
          (tendsto_pi_nhds.2 hcoord)
    have hgrad_tend : Tendsto (fun k ↦ gradient φ (x_seq k)) atTop (𝓝 (gradient φ 0)) :=
      (hcont.tendsto 0).comp hx_tend
    have hgrad_const : ∀ k, gradient φ (x_seq k) = PiLp.single 2 (0 : Fin 1) (1 : ℝ) :=
      fun k ↦ by
        rw [hφ_eq (x_seq k) (hx_mem k)]
        simp [T, x_seq, (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
    have hgrad0 : gradient φ 0 = 0 := by rw [hφ_eq 0 (Metric.mem_ball_self two_pos)]; simp [T]
    simp_rw [hgrad_const, hgrad0] at hgrad_tend
    have h01 := congrArg (fun v : Euc 1 ↦ v 0)
      (tendsto_nhds_unique hgrad_tend tendsto_const_nhds)
    simp at h01

/-- Non-vacuity positive witness for `alberti_lusin_gradient`: on the unit ball in `ℝ¹` with a
constant unit vector field, the compact set `K` is nonempty and `gradient φ ≠ 0` on `K`. -/
theorem alberti_lusin_nontrivial_witness :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 1))),
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball 0 1 ∧
        IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧ K.Nonempty ∧
        ∀ x ∈ K, gradient φ x = PiLp.single 2 (0 : Fin 1) (1 : ℝ) := by
  let Ω : Set (Euc 1) := Metric.ball 0 1
  let T : Euc 1 → Euc 1 := fun _ ↦ PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  obtain ⟨φ, K, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    alberti_lusin_gradient isOpen_ball measure_ball_lt_top
      (stronglyMeasurable_const.aestronglyMeasurable :
        AEStronglyMeasurable T (volume.restrict Ω))
      (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨φ, K, h1, h2, h3, h4, h5, ?_, h7⟩
  by_contra hK_empty
  rw [Set.not_nonempty_iff_eq_empty] at hK_empty
  rw [hK_empty, sdiff_empty] at h6
  let box : Set (Euc 1) := coordBox (fun _ ↦ -(1 / 2)) (fun _ ↦ 1 / 2)
  have hbox_sub : box ⊆ Ω := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hx0 : |x 0| ≤ 1 / 2 := abs_le.2 ⟨(hx 0).1, (hx 0).2⟩
    have hsq : ‖x 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx0 2
    calc Real.sqrt (∑ i : Fin 1, ‖x i‖ ^ 2)
        = Real.sqrt (‖x 0‖ ^ 2) := by simp
      _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ < 1 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = volume box := by simp [box, volume_coordBox]; norm_num
      _ ≤ volume Ω := measure_mono hbox_sub
      _ < ENNReal.ofReal (1 / 2) := h6
  exact h1_lt.not_ge (by simp)

end MeasureTheory

