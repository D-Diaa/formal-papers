module

public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Orthonormal Airy Wave Packets and Spectral Lower Bound

Constructs for all sufficiently large `t` an orthonormal family of `m ≈ c₀ t^{3/2}` compactly
supported `C^2` functions on `(-t, ∞)` whose Airy transforms concentrate on `(0, ∞)` up to
`O(t^{-3/2})` error, yielding the product upper bound
`∏ i, (1 - ∫_{u > 0} (∫_ℝ Ai(u + y) f_i(y) dy)^2 du) ≤ exp(-c₀ t^{3/2} log t)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Piecewise `C^4` bump `bumpSin5` and cosine orthogonality on `[0, 1]` -/

private lemma hasDerivAt_piecewise_Icc {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hd0 : f' 0 = 0) (hd1 : f' 1 = 0) (x : ℝ) :
    HasDerivAt (fun u ↦ if u ∈ Icc (0 : ℝ) 1 then f u else 0)
      (if x ∈ Icc (0 : ℝ) 1 then f' x else 0) x := by
  let g : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then f u else 0
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hnx : x ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hx0
    simp only [hnx, ite_false]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with u (hu : u < 0)
    have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hu
    simp only [hnu, ite_false]
  · have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [hmem, ite_true, hd0]
    have hL : HasDerivWithinAt g 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr (fun u (hu : u ≤ 0) ↦ by
        rcases hu.eq_or_lt with rfl | hlt
        · simp only [g, hmem, ite_true, h0]
        · have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hlt
          simp only [g, hnu, ite_false])
        (by simp only [g, hmem, ite_true, h0])
    have hR : HasDerivWithinAt g 0 (Ici 0) 0 := by
      have h := (hf 0).hasDerivWithinAt (s := Ici 0)
      rw [hd0] at h
      refine h.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
      filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with u hu
      have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
      simp only [g, hmu, ite_true]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hmx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
      simp only [hmx, ite_true]
      refine (hf x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with u hu
      have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      simp only [hmu, ite_true]
    · have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      simp only [hmem, ite_true, hd1]
      have hL : HasDerivWithinAt g 0 (Iic 1) 1 := by
        have h := (hf 1).hasDerivWithinAt (s := Iic 1)
        rw [hd1] at h
        refine h.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
        filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with u hu
        have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        simp only [g, hmu, ite_true]
      have hR : HasDerivWithinAt g 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr (fun u (hu : 1 ≤ u) ↦ by
          rcases hu.eq_or_lt with rfl | hlt
          · simp only [g, hmem, ite_true, h1]
          · have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hlt
            simp only [g, hnu, ite_false])
          (by simp only [g, hmem, ite_true, h1])
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · have hnx : x ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hx1
      simp only [hnx, ite_false]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with u (hu : 1 < u)
      have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hu
      simp only [hnu, ite_false]

private lemma continuous_piecewise_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Continuous (fun u : ℝ ↦ if u ∈ Icc (0 : ℝ) 1 then f u else 0) := by
  let g : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then f u else 0
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with u (hu : u < 0)
    have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hu
    simp only [hnu, ite_false]
  · have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hL : ContinuousWithinAt g (Iic 0) 0 :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr (fun u (hu : u ≤ 0) ↦ by
        rcases hu.eq_or_lt with rfl | hlt
        · simp only [g, hmem, ite_true, h0]
        · have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hlt
          simp only [g, hnu, ite_false])
        (by simp only [g, hmem, ite_true, h0])
    have hR : ContinuousWithinAt g (Ici 0) 0 := by
      refine hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp only [g, hmem, ite_true])
      filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with u hu
      have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
      simp only [g, hmu, ite_true]
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · refine hf.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with u hu
      have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      simp only [hmu, ite_true]
    · have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hL : ContinuousWithinAt g (Iic 1) 1 := by
        refine hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
          (by simp only [g, hmem, ite_true])
        filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with u hu
        have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        simp only [g, hmu, ite_true]
      have hR : ContinuousWithinAt g (Ici 1) 1 :=
        (continuousWithinAt_const (b := (0 : ℝ))).congr (fun u (hu : 1 ≤ u) ↦ by
          rcases hu.eq_or_lt with rfl | hlt
          · simp only [g, hmem, ite_true, h1]
          · have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hlt
            simp only [g, hnu, ite_false])
          (by simp only [g, hmem, ite_true, h1])
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hx1] with u (hu : 1 < u)
      have hnu : u ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hu
      simp only [hnu, ite_false]

private noncomputable def sin5D0 (u : ℝ) : ℝ := Real.sin (Real.pi * u) ^ 5

private noncomputable def sin5D1 (u : ℝ) : ℝ :=
  5 * Real.pi * Real.sin (Real.pi * u) ^ 4 * Real.cos (Real.pi * u)

private noncomputable def sin5D2 (u : ℝ) : ℝ :=
  5 * Real.pi ^ 2 * (4 * Real.sin (Real.pi * u) ^ 3 * Real.cos (Real.pi * u) ^ 2 -
    Real.sin (Real.pi * u) ^ 5)

private noncomputable def sin5D3 (u : ℝ) : ℝ :=
  5 * Real.pi ^ 3 * (12 * Real.sin (Real.pi * u) ^ 2 * Real.cos (Real.pi * u) ^ 3 -
    13 * Real.sin (Real.pi * u) ^ 4 * Real.cos (Real.pi * u))

private noncomputable def sin5D4 (u : ℝ) : ℝ :=
  5 * Real.pi ^ 4 * (24 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u) ^ 4 -
    88 * Real.sin (Real.pi * u) ^ 3 * Real.cos (Real.pi * u) ^ 2 +
    13 * Real.sin (Real.pi * u) ^ 5)

private noncomputable def bumpSin5 (u : ℝ) : ℝ :=
  if u ∈ Icc (0 : ℝ) 1 then sin5D0 u else 0

private lemma hasDerivAt_sin5D0 (u : ℝ) : HasDerivAt sin5D0 (sin5D1 u) u := by
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * u)) u :=
    ((Real.hasDerivAt_sin (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  refine (hs.pow 5).congr_deriv ?_; dsimp only [sin5D1]; ring

private lemma hasDerivAt_sin5D1 (u : ℝ) : HasDerivAt sin5D1 (sin5D2 u) u := by
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * u)) u :=
    ((Real.hasDerivAt_sin (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  have hc : HasDerivAt (fun x ↦ Real.cos (Real.pi * x)) (-(Real.pi * Real.sin (Real.pi * u))) u :=
    ((Real.hasDerivAt_cos (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  refine (((hs.pow 4).const_mul (5 * Real.pi)).mul hc).congr_deriv ?_
  dsimp only [sin5D2]; simp only [Pi.pow_apply]; ring

private lemma hasDerivAt_sin5D2 (u : ℝ) : HasDerivAt sin5D2 (sin5D3 u) u := by
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * u)) u :=
    ((Real.hasDerivAt_sin (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  have hc : HasDerivAt (fun x ↦ Real.cos (Real.pi * x)) (-(Real.pi * Real.sin (Real.pi * u))) u :=
    ((Real.hasDerivAt_cos (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  refine (((((hs.pow 3).const_mul 4).mul (hc.pow 2)).sub (hs.pow 5)).const_mul
    (5 * Real.pi ^ 2)).congr_deriv ?_
  dsimp only [sin5D3]; simp only [Pi.pow_apply]; ring

private lemma hasDerivAt_sin5D3 (u : ℝ) : HasDerivAt sin5D3 (sin5D4 u) u := by
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * u)) u :=
    ((Real.hasDerivAt_sin (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  have hc : HasDerivAt (fun x ↦ Real.cos (Real.pi * x)) (-(Real.pi * Real.sin (Real.pi * u))) u :=
    ((Real.hasDerivAt_cos (Real.pi * u)).comp u ((hasDerivAt_id u).const_mul Real.pi)).congr_deriv
      (by ring)
  refine (((((hs.pow 2).const_mul 12).mul (hc.pow 3)).sub
    (((hs.pow 4).const_mul 13).mul hc)).const_mul (5 * Real.pi ^ 3)).congr_deriv ?_
  dsimp only [sin5D4]; simp only [Pi.pow_apply]; ring

private lemma bumpSin5_deriv_eq :
    deriv bumpSin5 = fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D1 u else 0 :=
  funext fun u ↦ (hasDerivAt_piecewise_Icc hasDerivAt_sin5D0
    (by simp [sin5D0]) (by simp [sin5D0]) (by simp [sin5D1]) (by simp [sin5D1]) u).deriv

private lemma bumpSin5_deriv2_eq :
    deriv (deriv bumpSin5) = fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D2 u else 0 := by
  rw [bumpSin5_deriv_eq]
  exact funext fun u ↦ (hasDerivAt_piecewise_Icc hasDerivAt_sin5D1
    (by simp [sin5D1]) (by simp [sin5D1]) (by simp [sin5D2]) (by simp [sin5D2]) u).deriv

private lemma contDiff_bumpSin5 : ContDiff ℝ 4 bumpSin5 := by
  let g1 : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D1 u else 0
  let g2 : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D2 u else 0
  let g3 : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D3 u else 0
  let g4 : ℝ → ℝ := fun u ↦ if u ∈ Icc (0 : ℝ) 1 then sin5D4 u else 0
  have hd0 : ∀ u, HasDerivAt bumpSin5 (g1 u) u := hasDerivAt_piecewise_Icc hasDerivAt_sin5D0
    (by simp [sin5D0]) (by simp [sin5D0]) (by simp [sin5D1]) (by simp [sin5D1])
  have hd1 : ∀ u, HasDerivAt g1 (g2 u) u := hasDerivAt_piecewise_Icc hasDerivAt_sin5D1
    (by simp [sin5D1]) (by simp [sin5D1]) (by simp [sin5D2]) (by simp [sin5D2])
  have hd2 : ∀ u, HasDerivAt g2 (g3 u) u := hasDerivAt_piecewise_Icc hasDerivAt_sin5D2
    (by simp [sin5D2]) (by simp [sin5D2]) (by simp [sin5D3]) (by simp [sin5D3])
  have hd3 : ∀ u, HasDerivAt g3 (g4 u) u := hasDerivAt_piecewise_Icc hasDerivAt_sin5D3
    (by simp [sin5D3]) (by simp [sin5D3]) (by simp [sin5D4]) (by simp [sin5D4])
  have hc4 : Continuous g4 := continuous_piecewise_Icc
    (by change Continuous fun u ↦ 5 * Real.pi ^ 4 *
          (24 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u) ^ 4 -
            88 * Real.sin (Real.pi * u) ^ 3 * Real.cos (Real.pi * u) ^ 2 +
            13 * Real.sin (Real.pi * u) ^ 5)
        fun_prop)
    (by simp [sin5D4]) (by simp [sin5D4])
  have h4 : ContDiff ℝ (0 : ℕ) g4 := contDiff_zero.mpr hc4
  have h3 : ContDiff ℝ (1 : ℕ) g3 := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun u ↦ (hd3 u).differentiableAt, by simp, by
      rw [show deriv g3 = g4 from funext fun u ↦ (hd3 u).deriv]; exact h4⟩
  have h2 : ContDiff ℝ (2 : ℕ) g2 := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun u ↦ (hd2 u).differentiableAt, by simp, by
      rw [show deriv g2 = g3 from funext fun u ↦ (hd2 u).deriv]; exact h3⟩
  have h1 : ContDiff ℝ (3 : ℕ) g1 := (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr
    ⟨fun u ↦ (hd1 u).differentiableAt, by simp, by
      rw [show deriv g1 = g2 from funext fun u ↦ (hd1 u).deriv]; exact h2⟩
  exact (contDiff_succ_iff_deriv (n := (3 : ℕ))).mpr ⟨fun u ↦ (hd0 u).differentiableAt, by simp, by
    rw [show deriv bumpSin5 = g1 from funext fun u ↦ (hd0 u).deriv]; exact h1⟩

private lemma support_bumpSin5_subset : Function.support bumpSin5 ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu; rw [Function.mem_support] at hu; dsimp only [bumpSin5] at hu
  split_ifs at hu with hmem
  · refine ⟨lt_of_le_of_ne hmem.1 fun h ↦ hu (by rw [← h]; simp [sin5D0]),
      lt_of_le_of_ne hmem.2 fun h ↦ hu (by rw [h]; simp [sin5D0])⟩
  · exact absurd rfl hu

private lemma abs_bumpSin5_le (u : ℝ) : |bumpSin5 u| ≤ 1 := by
  dsimp only [bumpSin5]; split_ifs
  · dsimp only [sin5D0]; rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 5).trans_eq (one_pow 5)
  · simp

private lemma abs_deriv_bumpSin5_le (u : ℝ) : |deriv bumpSin5 u| ≤ 20 := by
  rw [bumpSin5_deriv_eq]; dsimp only; split_ifs
  · dsimp only [sin5D1]
    have h1 : |Real.sin (Real.pi * u) ^ 4| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 4).trans_eq
        (one_pow 4)
    have h2 : |Real.cos (Real.pi * u)| ≤ 1 := Real.abs_cos_le_one _
    have hpi : 0 < Real.pi := Real.pi_pos; have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hprod : |Real.sin (Real.pi * u) ^ 4| * |Real.cos (Real.pi * u)| ≤ 1 :=
      (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hpi,
      mul_assoc (5 * Real.pi)]
    nlinarith [mul_nonneg (abs_nonneg (Real.sin (Real.pi * u) ^ 4))
      (abs_nonneg (Real.cos (Real.pi * u)))]
  · norm_num

private lemma abs_deriv2_bumpSin5_le (u : ℝ) : |deriv (deriv bumpSin5) u| ≤ 400 := by
  rw [bumpSin5_deriv2_eq]; dsimp only; split_ifs
  · dsimp only [sin5D2]
    have hs : |Real.sin (Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
    have hc : |Real.cos (Real.pi * u)| ≤ 1 := Real.abs_cos_le_one _
    have h3 : |Real.sin (Real.pi * u) ^ 3| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hs 3).trans_eq (one_pow 3)
    have h2 : |Real.cos (Real.pi * u) ^ 2| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans_eq (one_pow 2)
    have h5 : |Real.sin (Real.pi * u) ^ 5| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hs 5).trans_eq (one_pow 5)
    have hinner : |4 * Real.sin (Real.pi * u) ^ 3 * Real.cos (Real.pi * u) ^ 2 -
        Real.sin (Real.pi * u) ^ 5| ≤ 5 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [abs_nonneg (Real.sin (Real.pi * u) ^ 3), abs_nonneg (Real.cos (Real.pi * u) ^ 2)]
    have hpi : 0 < Real.pi := Real.pi_pos; have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [abs_mul, abs_of_pos (by positivity : 0 < 5 * Real.pi ^ 2)]
    nlinarith
  · norm_num

private lemma integral_cos_two_pi_mul_int {m : ℤ} (hm : m ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * u) = 0 := by
  set ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ Real.sin (ω * u) / ω) (f' := fun u : ℝ ↦ Real.cos (ω * u))
    (fun u _ ↦ (((Real.hasDerivAt_sin (ω * u)).comp u
      ((hasDerivAt_id u).const_mul ω)).div_const ω).congr_deriv (by field_simp [hω]))
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos (ω * u)).intervalIntegrable 0 1)
  have hsin1 : Real.sin (ω * 1) = 0 := by
    rw [mul_one, show ω = ((2 * m : ℤ) : ℝ) * Real.pi by dsimp only [ω]; push_cast; ring]
    exact Real.sin_int_mul_pi (2 * m)
  rw [hftc, hsin1, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma integral_cos_mul_cos_two_pi {m n : ℤ} (h1 : m + n ≠ 0) (h2 : m - n ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * u) *
      Real.cos (2 * Real.pi * (n : ℝ) * u) = 0 := by
  have heq : (fun u : ℝ ↦ Real.cos (2 * Real.pi * (m : ℝ) * u) *
      Real.cos (2 * Real.pi * (n : ℝ) * u)) =
      fun u ↦ (Real.cos (2 * Real.pi * ((m + n : ℤ) : ℝ) * u) +
        Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * u)) / 2 := by
    ext u
    have hadd := Real.cos_add (2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (n : ℝ) * u)
    have hsub := Real.cos_sub (2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (n : ℝ) * u)
    rw [show 2 * Real.pi * ((m + n : ℤ) : ℝ) * u =
        2 * Real.pi * (m : ℝ) * u + 2 * Real.pi * (n : ℝ) * u by push_cast; ring,
      show 2 * Real.pi * ((m - n : ℤ) : ℝ) * u =
        2 * Real.pi * (m : ℝ) * u - 2 * Real.pi * (n : ℝ) * u by push_cast; ring]
    linarith
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.cos (2 * Real.pi * ((m + n : ℤ) : ℝ) * u)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * u)).intervalIntegrable 0 1),
    integral_cos_two_pi_mul_int h1, integral_cos_two_pi_mul_int h2, add_zero, zero_div]

private lemma sin_pow_ten_eq (θ : ℝ) :
    Real.sin θ ^ 10 = (126 - 210 * Real.cos (2 * θ) + 120 * Real.cos (4 * θ) -
      45 * Real.cos (6 * θ) + 10 * Real.cos (8 * θ) - Real.cos (10 * θ)) / 512 := by
  have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have hc6 : Real.cos (6 * θ) = 2 * Real.cos (4 * θ) * Real.cos (2 * θ) - Real.cos (2 * θ) := by
    have h1 := Real.cos_add (4 * θ) (2 * θ); have h2 := Real.cos_sub (4 * θ) (2 * θ)
    rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
    rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2; linarith
  have hc8 : Real.cos (8 * θ) = 2 * Real.cos (4 * θ) ^ 2 - 1 := by
    rw [show (8 : ℝ) * θ = 2 * (4 * θ) by ring, Real.cos_two_mul]
  have hc10 : Real.cos (10 * θ) = 2 * Real.cos (8 * θ) * Real.cos (2 * θ) - Real.cos (6 * θ) := by
    have h1 := Real.cos_add (8 * θ) (2 * θ); have h2 := Real.cos_sub (8 * θ) (2 * θ)
    rw [show 8 * θ + 2 * θ = 10 * θ by ring] at h1
    rw [show 8 * θ - 2 * θ = 6 * θ by ring] at h2; linarith
  rw [hc10, hc8, hc6, hc4, hc2]; ring

private lemma integral_sin_pow_ten :
    ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ 10 = 63 / 256 := by
  have hfn : (fun u : ℝ ↦ Real.sin (Real.pi * u) ^ 10) = fun u ↦
      ((((((126 : ℝ) - 210 * Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) * u)) +
        120 * Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * u)) -
        45 * Real.cos (2 * Real.pi * ((3 : ℤ) : ℝ) * u)) +
        10 * Real.cos (2 * Real.pi * ((4 : ℤ) : ℝ) * u)) -
        Real.cos (2 * Real.pi * ((5 : ℤ) : ℝ) * u)) / 512 := by
    ext u; rw [sin_pow_ten_eq]; push_cast; ring_nf
  have hi (m : ℤ) : IntervalIntegrable (fun u : ℝ ↦ Real.cos (2 * Real.pi * (m : ℝ) * u))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hfn, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1) (hi 5),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((hi 4).const_mul _),
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((hi 3).const_mul _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((hi 2).const_mul _),
    intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) ((hi 1).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_mul_int (m := 1) (by omega),
    integral_cos_two_pi_mul_int (m := 2) (by omega),
    integral_cos_two_pi_mul_int (m := 3) (by omega),
    integral_cos_two_pi_mul_int (m := 4) (by omega),
    integral_cos_two_pi_mul_int (m := 5) (by omega)]
  norm_num

private lemma integral_sin_pow_ten_mul_cos {n : ℤ} (hn : 6 ≤ n) :
    ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ 10 * Real.cos (2 * Real.pi * (n : ℝ) * u) = 0 := by
  let c : ℤ → ℝ → ℝ := fun m u ↦ Real.cos (2 * Real.pi * (m : ℝ) * u)
  have hfn : (fun u : ℝ ↦ Real.sin (Real.pi * u) ^ 10 * c n u) = fun u ↦
      (((((126 * c n u - 210 * (c 1 u * c n u)) + 120 * (c 2 u * c n u)) -
        45 * (c 3 u * c n u)) + 10 * (c 4 u * c n u)) - (c 5 u * c n u)) / 512 := by
    ext u; dsimp only [c]; rw [sin_pow_ten_eq]; push_cast; ring_nf
  have hci (m : ℤ) : IntervalIntegrable (fun u : ℝ ↦ c m u * c n u) volume 0 1 :=
    (by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1
  have hcn : IntervalIntegrable (fun u : ℝ ↦ 126 * c n u) volume 0 1 :=
    (by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1
  change ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ 10 * c n u = 0
  rw [hfn, intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1) (hci 5),
    intervalIntegral.integral_add
      ((by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1) ((hci 4).const_mul _),
    intervalIntegral.integral_sub
      ((by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1) ((hci 3).const_mul _),
    intervalIntegral.integral_add
      ((by dsimp only [c]; fun_prop : Continuous _).intervalIntegrable 0 1) ((hci 2).const_mul _),
    intervalIntegral.integral_sub hcn ((hci 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_two_pi_mul_int (m := n) (by omega),
    integral_cos_mul_cos_two_pi (m := 1) (n := n) (by omega) (by omega),
    integral_cos_mul_cos_two_pi (m := 2) (n := n) (by omega) (by omega),
    integral_cos_mul_cos_two_pi (m := 3) (n := n) (by omega) (by omega),
    integral_cos_mul_cos_two_pi (m := 4) (n := n) (by omega) (by omega),
    integral_cos_mul_cos_two_pi (m := 5) (n := n) (by omega) (by omega)]
  norm_num

/-! ### 2. Unit and rescaled orthonormal wave packets -/

private noncomputable def unitPacket (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (512 / 63) * bumpSin5 u * Real.cos (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u)

private lemma contDiff_unitPacket (k : ℕ) : ContDiff ℝ 4 (unitPacket k) := by
  refine (contDiff_const.mul contDiff_bumpSin5).mul ?_
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma support_unitPacket_subset (k : ℕ) :
    Function.support (unitPacket k) ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
  support_bumpSin5_subset (by
    rw [Function.mem_support] at hu ⊢; intro h; apply hu; simp [unitPacket, h])

private lemma integral_unitPacket_mul (k k' : ℕ) :
    ∫ u : ℝ, unitPacket k u * unitPacket k' u = if k = k' then 1 else 0 := by
  have hsupp_zero : ∀ u ∉ Ioc (0 : ℝ) 1, unitPacket k u * unitPacket k' u = 0 := fun u hu ↦ by
    have h1 : u ∉ Function.support (unitPacket k) := fun h ↦ hu (Ioo_subset_Ioc_self
      (support_unitPacket_subset k h))
    rw [Function.notMem_support.mp h1, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcongr : EqOn (fun u ↦ unitPacket k u * unitPacket k' u)
      (fun u ↦ (512 / 63 : ℝ) * (Real.sin (Real.pi * u) ^ 10 *
        (Real.cos (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u) *
          Real.cos (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u)))) (Ioc 0 1) := fun u hu ↦ by
    dsimp only [unitPacket, bumpSin5, sin5D0]
    have hmu : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp only [hmu, ite_true]
    have hsq : Real.sqrt (512 / 63) * Real.sqrt (512 / 63) = 512 / 63 :=
      Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt (512 / 63) * Real.sin (Real.pi * u) ^ 5 *
            Real.cos (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u)) *
          (Real.sqrt (512 / 63) * Real.sin (Real.pi * u) ^ 5 *
            Real.cos (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u))
        = (Real.sqrt (512 / 63) * Real.sqrt (512 / 63)) * (Real.sin (Real.pi * u) ^ 10 *
            (Real.cos (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u) *
              Real.cos (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u))) := by ring
      _ = _ := by rw [hsq]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  set n₁ : ℤ := 6 * ((k : ℤ) - (k' : ℤ))
  set n₂ : ℤ := 6 * ((k : ℤ) + (k' : ℤ) + 2)
  have hprod : (fun u : ℝ ↦ Real.sin (Real.pi * u) ^ 10 *
      (Real.cos (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u) *
        Real.cos (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u))) =
      fun u ↦ (Real.sin (Real.pi * u) ^ 10 * Real.cos (2 * Real.pi * (n₁ : ℝ) * u) +
        Real.sin (Real.pi * u) ^ 10 * Real.cos (2 * Real.pi * (n₂ : ℝ) * u)) / 2 := by
    ext u
    have h1 := Real.cos_add (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u)
      (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u)
    have h2 := Real.cos_sub (12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u)
      (12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u)
    have ha1 : 2 * Real.pi * (n₁ : ℝ) * u =
        12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u - 12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u := by
      dsimp only [n₁]; push_cast; ring
    have ha2 : 2 * Real.pi * (n₂ : ℝ) * u =
        12 * Real.pi * ((k + 1 : ℕ) : ℝ) * u + 12 * Real.pi * ((k' + 1 : ℕ) : ℝ) * u := by
      dsimp only [n₂]; push_cast; ring
    rw [ha1, ha2, h1, h2]; ring
  have hsum_int : ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ 10 *
      Real.cos (2 * Real.pi * (n₂ : ℝ) * u) = 0 :=
    integral_sin_pow_ten_mul_cos (by dsimp only [n₂]; omega)
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1), hsum_int, add_zero]
  by_cases hkk : k = k'
  · subst hkk
    have hn1 : n₁ = 0 := by dsimp only [n₁]; omega
    simp only [hn1, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one,
      integral_sin_pow_ten, ite_true]
    norm_num
  · simp only [hkk, ite_false]
    have hdiff_int : ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ 10 *
        Real.cos (2 * Real.pi * (n₁ : ℝ) * u) = 0 := by
      rcases lt_or_gt_of_ne hkk with hlt | hgt
      · have heq : (fun u : ℝ ↦ Real.sin (Real.pi * u) ^ 10 *
            Real.cos (2 * Real.pi * (n₁ : ℝ) * u)) =
            fun u ↦ Real.sin (Real.pi * u) ^ 10 * Real.cos (2 * Real.pi * ((-n₁ : ℤ) : ℝ) * u) := by
          ext u; congr 1; rw [← Real.cos_neg]; congr 1; push_cast; ring
        rw [heq]; exact integral_sin_pow_ten_mul_cos (by dsimp only [n₁]; omega)
      · exact integral_sin_pow_ten_mul_cos (by dsimp only [n₁]; omega)
    rw [hdiff_int]; norm_num

private noncomputable def wavePacket (a L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  L ^ (-(1 : ℝ) / 2) * unitPacket k ((x - a) / L)

private lemma contDiff_wavePacket (a L : ℝ) (k : ℕ) : ContDiff ℝ 4 (wavePacket a L k) :=
  contDiff_const.mul ((contDiff_unitPacket k).comp ((contDiff_id.sub contDiff_const).div_const L))

private lemma support_wavePacket_subset {a L : ℝ} (hL : 0 < L) (k : ℕ) :
    Function.support (wavePacket a L k) ⊆ Ioo a (a + L) := by
  intro x hx; rw [Function.mem_support] at hx
  have hu : (x - a) / L ∈ Function.support (unitPacket k) := by
    rw [Function.mem_support]; intro h; apply hx; simp [wavePacket, h]
  have ⟨h1, h2⟩ := support_unitPacket_subset k hu
  rw [div_pos_iff_of_pos_right hL] at h1
  rw [div_lt_one hL] at h2
  exact ⟨by linarith, by linarith⟩

private lemma hasCompactSupport_wavePacket {a L : ℝ} (hL : 0 < L) (k : ℕ) :
    HasCompactSupport (wavePacket a L k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_wavePacket_subset hL k).trans Ioo_subset_Icc_self)

private lemma integral_wavePacket_same {a L : ℝ} (hL : 0 < L) (k k' : ℕ) :
    ∫ x : ℝ, wavePacket a L k x * wavePacket a L k' x = if k = k' then 1 else 0 := by
  have hfac : (fun x : ℝ ↦ wavePacket a L k x * wavePacket a L k' x) =
      fun x ↦ L⁻¹ * (unitPacket k ((x - a) / L) * unitPacket k' ((x - a) / L)) := by
    ext x; dsimp only [wavePacket]
    have hr : L ^ (-(1 : ℝ) / 2) * L ^ (-(1 : ℝ) / 2) = L⁻¹ := by
      rw [← Real.rpow_add hL, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    linear_combination (unitPacket k ((x - a) / L) * unitPacket k' ((x - a) / L)) * hr
  rw [hfac, integral_const_mul,
    integral_sub_right_eq_self (fun x ↦ unitPacket k (x / L) * unitPacket k' (x / L)) a,
    Measure.integral_comp_div (fun u ↦ unitPacket k u * unitPacket k' u) L,
    smul_eq_mul, abs_of_pos hL, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul,
    integral_unitPacket_mul]

private lemma integral_wavePacket_disjoint {a₁ a₂ L : ℝ} (hL : 0 < L)
    (hdisj : a₁ + L ≤ a₂ ∨ a₂ + L ≤ a₁) (k₁ k₂ : ℕ) :
    ∫ x : ℝ, wavePacket a₁ L k₁ x * wavePacket a₂ L k₂ x = 0 := by
  have hzero : ∀ x : ℝ, wavePacket a₁ L k₁ x * wavePacket a₂ L k₂ x = 0 := fun x ↦ by
    by_cases h1 : wavePacket a₁ L k₁ x = 0
    · simp [h1]
    · by_cases h2 : wavePacket a₂ L k₂ x = 0
      · simp [h2]
      · exfalso
        have hx1 := support_wavePacket_subset hL k₁ (Function.mem_support.mpr h1)
        have hx2 := support_wavePacket_subset hL k₂ (Function.mem_support.mpr h2)
        rcases hdisj with h | h <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
  simp [hzero]

private lemma integral_schrodinger_wavePacket_le {a L : ℝ} (hL1 : 1 ≤ L) (k : ℕ)
    (hξ_le : 12 * Real.pi * ((k + 1 : ℕ) : ℝ) / L ≤ L ^ 2) :
    let ξ : ℝ := 12 * Real.pi * ((k + 1 : ℕ) : ℝ) / L
    let lam : ℝ := -a - ξ ^ 2
    ∫ x : ℝ, (-(deriv (deriv (wavePacket a L k)) x) + (x + lam) * wavePacket a L k x) ^ 2 ≤
      1323 ^ 2 * L ^ 2 := by
  intro ξ lam
  have hL : 0 < L := zero_lt_one.trans_le hL1
  set c₀ : ℝ := L ^ (-(1 : ℝ) / 2) * Real.sqrt (512 / 63)
  let b : ℝ → ℝ := fun x ↦ bumpSin5 ((x - a) / L)
  let b' : ℝ → ℝ := fun x ↦ L⁻¹ * deriv bumpSin5 ((x - a) / L)
  let b'' : ℝ → ℝ := fun x ↦ L⁻¹ ^ 2 * deriv (deriv bumpSin5) ((x - a) / L)
  let cs : ℝ → ℝ := fun x ↦ Real.cos (ξ * (x - a))
  let sn : ℝ → ℝ := fun x ↦ Real.sin (ξ * (x - a))
  have haff (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y - a) / L) L⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const L
  have hb_d (x : ℝ) : HasDerivAt b (b' x) x := by
    have h1 := ((contDiff_bumpSin5.differentiable (by norm_num) ((x - a) / L)).hasDerivAt).comp x
      (haff x)
    exact h1.congr_deriv (by dsimp only [b']; ring)
  have hb'_d (x : ℝ) : HasDerivAt b' (b'' x) x := by
    have h1 := ((((contDiff_bumpSin5.deriv' (n := 3)).differentiable (by norm_num)
      ((x - a) / L)).hasDerivAt).comp x (haff x)).const_mul L⁻¹
    exact h1.congr_deriv (by dsimp only [b'']; ring)
  have hcs_d (x : ℝ) : HasDerivAt cs (-ξ * sn x) x := by
    have h := (Real.hasDerivAt_cos (ξ * (x - a))).comp x
      (((hasDerivAt_id x).sub_const a).const_mul ξ)
    exact h.congr_deriv (by dsimp only [sn]; ring)
  have hsn_d (x : ℝ) : HasDerivAt sn (ξ * cs x) x := by
    have h := (Real.hasDerivAt_sin (ξ * (x - a))).comp x
      (((hasDerivAt_id x).sub_const a).const_mul ξ)
    exact h.congr_deriv (by dsimp only [cs]; ring)
  have hwp_eq : wavePacket a L k = fun x ↦ c₀ * (b x * cs x) := by
    ext x; dsimp only [wavePacket, unitPacket, c₀, b, cs, ξ]
    have harg : 12 * Real.pi * ((k + 1 : ℕ) : ℝ) * ((x - a) / L) =
        12 * Real.pi * ((k + 1 : ℕ) : ℝ) / L * (x - a) := by ring
    rw [harg]; ring
  have hd1 (x : ℝ) : HasDerivAt (wavePacket a L k) (c₀ * (b' x * cs x - ξ * b x * sn x)) x := by
    rw [hwp_eq]
    exact (((hb_d x).mul (hcs_d x)).const_mul c₀).congr_deriv (by ring)
  have hd2 (x : ℝ) : HasDerivAt (deriv (wavePacket a L k))
      (c₀ * (b'' x * cs x - 2 * ξ * b' x * sn x - ξ ^ 2 * b x * cs x)) x := by
    rw [show deriv (wavePacket a L k) = fun y ↦ c₀ * (b' y * cs y - ξ * b y * sn y) from
      funext fun y ↦ (hd1 y).deriv]
    refine (((((hb'_d x).mul (hcs_d x)).sub ((((hb_d x).const_mul ξ).mul (hsn_d x)))).const_mul
      c₀)).congr_deriv ?_; ring
  let r : ℝ → ℝ := fun x ↦ -(deriv (deriv (wavePacket a L k)) x) + (x + lam) * wavePacket a L k x
  have hr_eq (x : ℝ) : r x = c₀ * (-b'' x * cs x + 2 * ξ * b' x * sn x + (x - a) * b x * cs x) := by
    dsimp only [r]; rw [(hd2 x).deriv, hwp_eq]; dsimp only [lam]; ring
  have hr_zero (x : ℝ) (hx : x ∉ Ioc a (a + L)) : r x = 0 := by
    have hnot : (x - a) / L ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨by
      have := (div_pos_iff_of_pos_right hL).mp h.1; linarith, by
      have := (div_lt_one hL).mp h.2; linarith⟩
    have hb0 : b x = 0 := Function.notMem_support.mp fun h ↦ hnot (support_bumpSin5_subset h)
    have hb'0 : b' x = 0 := by
      dsimp only [b']; rw [bumpSin5_deriv_eq]; dsimp only; split_ifs with hm
      · rcases hm.1.eq_or_lt with h0 | h0
        · rw [← h0]; simp [sin5D1]
        · rcases hm.2.eq_or_lt with h1 | h1
          · rw [h1]; simp [sin5D1]
          · exact absurd ⟨h0, h1⟩ hnot
      · simp
    have hb''0 : b'' x = 0 := by
      dsimp only [b'']; rw [bumpSin5_deriv2_eq]; dsimp only; split_ifs with hm
      · rcases hm.1.eq_or_lt with h0 | h0
        · rw [← h0]; simp [sin5D2]
        · rcases hm.2.eq_or_lt with h1 | h1
          · rw [h1]; simp [sin5D2]
          · exact absurd ⟨h0, h1⟩ hnot
      · simp
    rw [hr_eq x, hb0, hb'0, hb''0]; ring
  have hc₀_le : c₀ ≤ 3 * L ^ (-(1 : ℝ) / 2) := by
    have hsq : Real.sqrt (512 / 63) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hL.le _)).trans_eq (by ring)
  have hξ_pos : 0 ≤ ξ := by dsimp only [ξ]; positivity
  have hr_bd (x : ℝ) (hx : x ∈ Ioc a (a + L)) : r x ^ 2 ≤ 1323 ^ 2 * L := by
    have h1 : |b'' x| ≤ 400 / L ^ 2 := by
      dsimp only [b'']; rw [abs_mul, abs_pow, abs_inv, abs_of_pos hL, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (abs_deriv2_bumpSin5_le _) (sq_nonneg L)
    have h2 : |b' x| ≤ 20 / L := by
      dsimp only [b']; rw [abs_mul, abs_inv, abs_of_pos hL, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (abs_deriv_bumpSin5_le _) hL.le
    have h3 : |b x| ≤ 1 := abs_bumpSin5_le _
    have h4 : |x - a| ≤ L := by rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
    have hcs1 : |cs x| ≤ 1 := Real.abs_cos_le_one _; have hsn1 : |sn x| ≤ 1 := Real.abs_sin_le_one _
    have hL_inv2 : 400 / L ^ 2 ≤ 400 * L := by
      rw [div_le_iff₀ (sq_pos_of_pos hL)]; nlinarith [sq_nonneg L]
    have hξL : 40 * ξ / L ≤ 40 * L := by
      rw [div_le_iff₀ hL]; nlinarith
    have hmid : |-b'' x * cs x + 2 * ξ * b' x * sn x + (x - a) * b x * cs x| ≤ 441 * L := by
      have ht1 : |-b'' x * cs x| ≤ 400 / L ^ 2 := by
        rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (b'' x), abs_nonneg (cs x)]
      have ht2 : |2 * ξ * b' x * sn x| ≤ 40 * ξ / L := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hξ_pos]
        have hstep : 2 * ξ * |b' x| ≤ 2 * ξ * (20 / L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hstep2 : 2 * ξ * |b' x| * |sn x| ≤ 2 * ξ * |b' x| :=
          mul_le_of_le_one_right (by positivity) hsn1
        linarith [show 2 * ξ * (20 / L) = 40 * ξ / L by ring]
      have ht3 : |(x - a) * b x * cs x| ≤ L := by
        rw [abs_mul, abs_mul]
        have : |x - a| * |b x| ≤ L := by nlinarith [abs_nonneg (x - a), abs_nonneg (b x)]
        nlinarith [abs_nonneg (cs x), mul_nonneg (abs_nonneg (x - a)) (abs_nonneg (b x))]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
        ht3)).trans (by linarith)
    have hrx : |r x| ≤ 1323 * (L ^ (-(1 : ℝ) / 2) * L) := by
      rw [hr_eq x, abs_mul, abs_of_nonneg (by dsimp only [c₀]; positivity)]
      exact (mul_le_mul hc₀_le hmid (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (abs_nonneg (r x)) hrx 2
    rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le] at hsq
    have hpow : L ^ (-(1 : ℝ) / 2 * (2 : ℕ)) * L ^ 2 = L := by
      rw [show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; field_simp [hL.ne']
    rwa [hpow] at hsq
  have hr_cont : Continuous r := by
    have h1 := ((contDiff_wavePacket a L k).deriv' (n := 3)).deriv' (n := 2)
    have := h1.continuous; have := (contDiff_wavePacket a L k).continuous
    change Continuous fun x ↦ -(deriv (deriv (wavePacket a L k)) x) + (x + lam) * wavePacket a L k x
    fun_prop
  change ∫ x : ℝ, r x ^ 2 ≤ 1323 ^ 2 * L ^ 2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a (a + L))
    (fun x hx ↦ by rw [hr_zero x hx, zero_pow two_ne_zero]),
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + L)]
  have hm := intervalIntegral.integral_mono_on (by linarith : a ≤ a + L)
    ((hr_cont.pow 2).intervalIntegrable a (a + L))
    (intervalIntegrable_const (μ := volume) (c := 1323 ^ 2 * L))
    fun x hx ↦ by
      dsimp only [Pi.pow_apply]
      rcases hx.1.eq_or_lt with rfl | hlt
      · rw [hr_zero a (fun h ↦ lt_irrefl a h.1), zero_pow two_ne_zero]; positivity
      · exact hr_bd x ⟨hlt, hx.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
  dsimp only [Pi.pow_apply] at hm; linarith

/-! ### 3. Airy transform spectral positivity and Schrödinger energy upper bound -/

private lemma ofReal_integral {μ : Measure ℝ} (f : ℝ → ℝ) :
    ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) = ∫ x : ℝ, (f x : ℂ) ∂μ :=
  (integral_ofReal (𝕜 := ℂ)).symm

private lemma airyTransform_real_tail_pos_and_le {g : ℝ → ℝ} {t lam : ℝ}
    (hg : ContDiff ℝ 4 g) (hsupp : HasCompactSupport g)
    (hsupp_gt : Function.support g ⊆ Ioi (-t))
    (hnorm : ∫ x : ℝ, g x ^ 2 = 1) (hlam : 0 < lam) :
    0 < 1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * g y) ^ 2 ∧
      1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * g y) ^ 2 ≤
        lam⁻¹ ^ 2 * ∫ y : ℝ, (-(deriv (deriv g) y) + (y + lam) * g y) ^ 2 := by
  let Ag : ℝ → ℝ := fun u ↦ ∫ y : ℝ, Real.airyAi (u + y) * g y
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hAg_int : Integrable (fun u : ℝ ↦ Ag u ^ 2) := by
    let gc : ℝ → ℂ := fun x ↦ (g x : ℂ)
    have hgc : ContDiff ℝ 2 gc := Complex.ofRealCLM.contDiff.comp hg2
    have h1 := integrable_norm_sq_airyTransform hgc (hsupp.comp_left Complex.ofReal_zero)
    refine h1.congr (Eventually.of_forall fun u ↦ ?_)
    have heq : airyTransform gc u = ((Ag u : ℝ) : ℂ) := by
      dsimp only [Ag]; rw [airyTransform_def, ofReal_integral]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [gc])
    dsimp only; rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsplit : 1 - ∫ u in Ioi (0 : ℝ), Ag u ^ 2 = ∫ u in Iic (0 : ℝ), Ag u ^ 2 := by
    have hpl := integral_norm_sq_airyTransform_real hg2 hsupp
    have hadd := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hAg_int
    rw [compl_Iic] at hadd
    change ∫ u : ℝ, Ag u ^ 2 = ∫ x : ℝ, g x ^ 2 at hpl
    linarith
  rw [hsplit]
  constructor
  · have hg_memLp : MemLp g 2 (volume.restrict (Ioi (-t))) := by
      have hsq : Integrable (fun y : ℝ ↦ g y ^ 2) :=
        (hg.continuous.pow 2).integrable_of_hasCompactSupport
          (hsupp.comp_left (zero_pow two_ne_zero))
      exact ((memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mpr hsq).restrict
        (Ioi (-t))
    let F : ℂ → ℂ := fun z ↦ ∫ y in Ioi (-t), TauCeti.airyAi (z + (y : ℂ)) * (g y : ℂ)
    have hF_diff : Differentiable ℂ F := differentiable_airyTransform_Ioi hg_memLp
    have hF_real (u : ℝ) : F (u : ℂ) = ((Ag u : ℝ) : ℂ) := by
      have hAg_Ioi : Ag u = ∫ y in Ioi (-t), Real.airyAi (u + y) * g y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [Function.notMem_support.mp fun h ↦ hy (hsupp_gt h), mul_zero]).symm
      dsimp only [F]; rw [hAg_Ioi, ofReal_integral]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [Complex.ofReal_mul, ← TauCeti.airyAi_ofReal, Complex.ofReal_add]
    have hAg_cont : Continuous Ag := by
      have hre : Ag = fun u : ℝ ↦ (F (u : ℂ)).re := funext fun u ↦ by rw [hF_real u]; rfl
      rw [hre]; exact Complex.continuous_re.comp (hF_diff.continuous.comp Complex.continuous_ofReal)
    by_contra hle; push Not at hle
    have hzero_Iic : ∫ u in Iic (0 : ℝ), Ag u ^ 2 = 0 :=
      le_antisymm hle (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _)
    have hAg_neg : ∀ u < (0 : ℝ), Ag u = 0 := fun u hu ↦ by
      by_contra hne
      have hpos : 0 < Ag u ^ 2 := sq_pos_of_ne_zero hne
      obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp
        ((hAg_cont.pow 2).continuousAt.eventually (Ioi_mem_nhds hpos))
      set r : ℝ := min (δ / 2) (-u / 2)
      have hr : 0 < r := lt_min (half_pos hδ) (half_pos (neg_pos.mpr hu))
      have hint_pos : 0 < ∫ x in u..(u + r), Ag x ^ 2 :=
        intervalIntegral.integral_pos (by linarith) (hAg_cont.pow 2).continuousOn
          (fun _ _ ↦ sq_nonneg _) ⟨u, ⟨le_rfl, by linarith⟩, hpos⟩
      rw [intervalIntegral.integral_of_le (by linarith : u ≤ u + r)] at hint_pos
      have hmono : ∫ x in Ioc u (u + r), Ag x ^ 2 ≤ ∫ x in Iic (0 : ℝ), Ag x ^ 2 :=
        setIntegral_mono_set hAg_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun x (hx : x ∈ Ioc u (u + r)) ↦
            show x ≤ 0 by linarith [hx.2, min_le_right (δ / 2) (-u / 2)])
      linarith
    have hF_an : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff
    have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, F z = 0 := by
      rw [Filter.frequently_iff]; intro s hs
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
      refine ⟨((-(r / 2) : ℝ) : ℂ), hball ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; linarith
      · exact mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by linarith))
      · rw [hF_real, hAg_neg (-(r / 2)) (by linarith), Complex.ofReal_zero]
    have hF_zero := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ 0) hfreq
    have hAg_all : ∀ u : ℝ, Ag u = 0 := fun u ↦ by
      have h1 : ((Ag u : ℝ) : ℂ) = 0 := by rw [← hF_real u]; exact hF_zero (mem_univ _)
      exact Complex.ofReal_eq_zero.mp h1
    have hpl := integral_norm_sq_airyTransform_real hg2 hsupp
    change ∫ u : ℝ, Ag u ^ 2 = ∫ x : ℝ, g x ^ 2 at hpl
    simp only [hAg_all, zero_pow two_ne_zero, integral_zero] at hpl
    linarith
  · let h : ℝ → ℝ := fun y ↦ -(deriv (deriv g) y) + (y + lam) * g y
    have hh_cd : ContDiff ℝ 2 h :=
      (((hg.deriv' (n := 3)).deriv' (n := 2)).neg).add ((contDiff_id.add contDiff_const).mul hg2)
    have hh_supp : HasCompactSupport h := hsupp.deriv.deriv.neg.add hsupp.mul_left
    have hsch (u : ℝ) : ∫ y : ℝ, Real.airyAi (u + y) * h y = (-u + lam) * Ag u :=
      airyTransform_schrodinger_real hg2 hsupp lam u
    have hAh_int : Integrable (fun u : ℝ ↦ ((-u + lam) * Ag u) ^ 2) := by
      let hc : ℝ → ℂ := fun x ↦ (h x : ℂ)
      have hhc : ContDiff ℝ 2 hc := Complex.ofRealCLM.contDiff.comp hh_cd
      have h1 := integrable_norm_sq_airyTransform hhc (hh_supp.comp_left Complex.ofReal_zero)
      refine h1.congr (Eventually.of_forall fun u ↦ ?_)
      have heq : airyTransform hc u = (((-u + lam) * Ag u : ℝ) : ℂ) := by
        rw [airyTransform_def, ← hsch u, ofReal_integral]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [hc])
      dsimp only; rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpl_h : ∫ u : ℝ, ((-u + lam) * Ag u) ^ 2 = ∫ y : ℝ, h y ^ 2 := by
      simpa only [hsch] using integral_norm_sq_airyTransform_real hh_cd hh_supp
    calc ∫ u in Iic (0 : ℝ), Ag u ^ 2
        ≤ ∫ u in Iic (0 : ℝ), lam⁻¹ ^ 2 * ((-u + lam) * Ag u) ^ 2 :=
          setIntegral_mono_on hAg_int.integrableOn (hAh_int.const_mul _).integrableOn
            measurableSet_Iic fun u (hu : u ≤ 0) ↦ by
              have hsq : lam ^ 2 ≤ (-u + lam) ^ 2 := by nlinarith
              have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Ag u))
              have h1 := mul_le_mul_of_nonneg_left hm (sq_nonneg lam⁻¹)
              rw [mul_pow]
              have hcancel : lam⁻¹ ^ 2 * (lam ^ 2 * Ag u ^ 2) = Ag u ^ 2 := by
                field_simp [hlam.ne']
              linarith
      _ ≤ ∫ u : ℝ, lam⁻¹ ^ 2 * ((-u + lam) * Ag u) ^ 2 :=
          setIntegral_le_integral (hAh_int.const_mul _) (Eventually.of_forall fun u ↦ by positivity)
      _ = lam⁻¹ ^ 2 * ∫ y : ℝ, h y ^ 2 := by rw [integral_const_mul, hpl_h]

/-! ### 4. Main spectral wave-packet lower bound -/

/-- **Orthonormal Airy wave-packet spectral bound**: for all sufficiently large `t`, there exists
an orthonormal family of `m` compactly supported `C^2` functions on `(-t, ∞)` whose Airy
complementary spectral determinants multiply to at most `exp(-c₀ t^{3/2} log t)`. -/
theorem exists_orthonormal_airy_wave_packets :
    ∃ c₀ > 0, ∃ T₀ ≥ (2 : ℝ), ∀ t ≥ T₀,
      ∃ (m : ℕ) (f : Fin m → ℝ → ℝ),
        (∀ i, ContDiff ℝ 2 (f i) ∧ HasCompactSupport (f i) ∧
          Function.support (f i) ⊆ Set.Ioi (-t)) ∧
        (∀ i j, ∫ x : ℝ, f i x * f j x = if i = j then 1 else 0) ∧
        (∀ i, 0 < 1 - ∫ u in Set.Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2) ∧
        (∏ i : Fin m,
          (1 - ∫ u in Set.Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2)) ≤
          Real.exp (-(c₀ * t ^ ((3 : ℝ) / 2) * Real.log t)) := by
  refine ⟨(1 : ℝ) / 1000, by norm_num, (6000 : ℝ) ^ 4, by norm_num, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith [show (2 : ℝ) ≤ (6000 : ℝ) ^ 4 by norm_num]
  set L : ℝ := t ^ ((1 : ℝ) / 4)
  have hL_ge : (6000 : ℝ) ≤ L := by
    have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (6000 : ℝ) ^ 4) ht
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast (6000 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h1
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL2 : L ^ 2 = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 2, ← Real.rpow_mul ht_pos.le]
    congr 1; norm_num
  have hL4 : L ^ 4 = t := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hL3 : L ^ 3 = t ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast L 3, ← Real.rpow_mul ht_pos.le]
    congr 1; norm_num
  set K : ℕ := ⌊t / (2 * L)⌋₊
  set M : ℕ := ⌊L * Real.sqrt t / (24 * Real.pi)⌋₊
  let a : Fin K → ℝ := fun j ↦ -t + (j : ℝ) * L
  let f : Fin (K * M) → ℝ → ℝ := fun i ↦
    let p := finProdFinEquiv.symm i
    wavePacket (a p.1) L p.2
  have ha_sub (j : Fin K) : a j + L ≤ -t / 2 := by
    have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hK_le : (K : ℝ) ≤ t / (2 * L) := Nat.floor_le (by positivity)
    have hm := mul_le_mul_of_nonneg_right (hj1.trans hK_le) hL_pos.le
    rw [div_mul_eq_mul_div, show t * L / (2 * L) = t / 2 by field_simp [hL_pos.ne']] at hm
    dsimp only [a]; linarith
  have hξ_le (k : Fin M) : 12 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) / L ≤ Real.sqrt t / 2 := by
    have hk1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.isLt
    have hM_le : (M : ℝ) ≤ L * Real.sqrt t / (24 * Real.pi) := Nat.floor_le (by positivity)
    have h1 := hk1.trans hM_le
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 * Real.pi)
    have hd := div_le_div_of_nonneg_right hm hL_pos.le
    refine hd.trans_eq ?_
    field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
  have hitem (i : Fin (K * M)) :
      (ContDiff ℝ 2 (f i) ∧ HasCompactSupport (f i) ∧ Function.support (f i) ⊆ Ioi (-t)) ∧
      0 < 1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2 ∧
      1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2 ≤
        Real.exp (-Real.log t) := by
    set p := finProdFinEquiv.symm i
    have hcd4 : ContDiff ℝ 4 (f i) := contDiff_wavePacket (a p.1) L p.2
    have hsupp_i : HasCompactSupport (f i) := hasCompactSupport_wavePacket hL_pos p.2
    have hsupp_gt : Function.support (f i) ⊆ Ioi (-t) :=
      (support_wavePacket_subset hL_pos p.2).trans fun x hx ↦
        show -t < x by
          have : 0 ≤ ((p.1 : ℕ) : ℝ) * L := by positivity
          dsimp only [a] at hx; linarith [hx.1]
    have hnorm : ∫ x : ℝ, f i x ^ 2 = 1 := by
      simpa only [sq, ite_true] using integral_wavePacket_same (a := a p.1) hL_pos p.2 p.2
    set ξ : ℝ := 12 * Real.pi * (((p.2 : ℕ) + 1 : ℕ) : ℝ) / L
    set lam : ℝ := -a p.1 - ξ ^ 2
    have hξ_bd : ξ ≤ Real.sqrt t / 2 := hξ_le p.2
    have hξ_sq : ξ ^ 2 ≤ t / 4 := by
      calc ξ ^ 2 ≤ (Real.sqrt t / 2) ^ 2 :=
            pow_le_pow_left₀ (by dsimp only [ξ]; positivity) hξ_bd 2
        _ = t / 4 := by rw [div_pow, Real.sq_sqrt ht_pos.le]; ring
    have hlam_ge : t / 4 ≤ lam := by dsimp only [lam]; linarith [ha_sub p.1]
    have hlam_pos : 0 < lam := by linarith
    obtain ⟨hpos_i, hle_i⟩ := airyTransform_real_tail_pos_and_le hcd4 hsupp_i hsupp_gt hnorm
      hlam_pos
    have hξ_L2 : ξ ≤ L ^ 2 := by rw [hL2]; linarith [Real.sqrt_nonneg t]
    have hsch_bd := integral_schrodinger_wavePacket_le (a := a p.1) hL1 p.2 hξ_L2
    have hlam_inv : lam⁻¹ ^ 2 ≤ 16 / t ^ 2 := by
      rw [inv_pow, show (16 : ℝ) / t ^ 2 = ((t / 4) ^ 2)⁻¹ by field_simp [ht_pos.ne']; ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlam_ge 2)
    have htail_le : 1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2 ≤
        Real.exp (-Real.log t) := by
      rw [Real.exp_neg, Real.exp_log ht_pos]
      refine hle_i.trans ((mul_le_mul hlam_inv hsch_bd
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans ?_)
      rw [← hL4, show (16 / (L ^ 4) ^ 2) * (1323 ^ 2 * L ^ 2) = (16 * 1323 ^ 2 / L ^ 2) * (L ^ 4)⁻¹
        by field_simp [hL_pos.ne']]
      have hconst : 16 * 1323 ^ 2 / L ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hL_pos)]; nlinarith
      exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (one_mul _)
    exact ⟨⟨hcd4.of_le (by norm_num), hsupp_i, hsupp_gt⟩, hpos_i, htail_le⟩
  refine ⟨K * M, f, fun i ↦ (hitem i).1, fun i j ↦ ?_, fun i ↦ (hitem i).2.1, ?_⟩
  · set pi := finProdFinEquiv.symm i; set pj := finProdFinEquiv.symm j
    by_cases h1 : pi.1 = pj.1
    · have ha_eq : a pi.1 = a pj.1 := congrArg a h1
      have hres := integral_wavePacket_same (a := a pi.1) hL_pos pi.2 pj.2
      change ∫ x : ℝ, wavePacket (a pi.1) L pi.2 x * wavePacket (a pj.1) L pj.2 x = _
      rw [← ha_eq, hres]
      have hij : (i = j) ↔ (pi.2 = pj.2) := by
        constructor
        · intro h; subst h; rfl
        · intro h2; exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      by_cases h2 : pi.2 = pj.2
      · simp only [h2, hij.mpr h2, ite_true]
      · have hne_val : (pi.2 : ℕ) ≠ (pj.2 : ℕ) := Fin.val_ne_of_ne h2
        have hne_ij : i ≠ j := fun h ↦ h2 (hij.mp h)
        simp only [hne_val, hne_ij, ite_false]
    · have hne : i ≠ j := fun h ↦ h1 (by subst h; rfl)
      simp only [hne, ite_false]
      have hdisj : a pi.1 + L ≤ a pj.1 ∨ a pj.1 + L ≤ a pi.1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
        · left
          have hstep : ((pi.1 : ℕ) : ℝ) + 1 ≤ (pj.1 : ℕ) := by exact_mod_cast hlt
          dsimp only [a]; nlinarith
        · right
          have hstep : ((pj.1 : ℕ) : ℝ) + 1 ≤ (pi.1 : ℕ) := by exact_mod_cast hgt
          dsimp only [a]; nlinarith
      exact integral_wavePacket_disjoint hL_pos hdisj pi.2 pj.2
  · have hprod_le : (∏ i : Fin (K * M),
        (1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2)) ≤
        ∏ _i : Fin (K * M), Real.exp (-Real.log t) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hitem i).2.1.le) (fun i _ ↦ (hitem i).2.2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    have hK_lo : L ^ 3 / 4 ≤ (K : ℝ) := by
      have hdiv : t / (2 * L) = L ^ 3 / 2 := by rw [← hL4]; field_simp [hL_pos.ne']
      have hfl := Nat.sub_one_lt_floor (t / (2 * L))
      dsimp only [K]; nlinarith [sq_nonneg L]
    have hM_lo : L ^ 3 / 192 ≤ (M : ℝ) := by
      have hnum : L * Real.sqrt t = L ^ 3 := by rw [← hL2]; ring
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hge : L ^ 3 / 96 ≤ L * Real.sqrt t / (24 * Real.pi) := by
        rw [hnum]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hfl := Nat.sub_one_lt_floor (L * Real.sqrt t / (24 * Real.pi))
      dsimp only [M]; nlinarith [sq_nonneg L]
    have hL6 : L ^ 3 * L ^ 3 = t ^ ((3 : ℝ) / 2) := by
      rw [hL3, ← Real.rpow_add ht_pos]; congr 1; norm_num
    have hKM_ge : (1 : ℝ) / 1000 * t ^ ((3 : ℝ) / 2) ≤ ((K * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hK_lo hM_lo (by positivity) (by positivity)
      linarith [show (L ^ 3 / 4) * (L ^ 3 / 192) = t ^ ((3 : ℝ) / 2) / 768 by
        linear_combination hL6 / 768, Real.rpow_nonneg ht_pos.le ((3 : ℝ) / 2)]
    have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    nlinarith

end ProbabilityTheory
