/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.ConvolutionSpectral

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Unit-Interval Fourier Extinction and Equi-Positivity Criterion

This module establishes the unit-interval Fourier extinction theorem on `EuclideanSpace ℝ (Fin 1)`
(`MeasureTheory.eq_symTwoPoint_one_half_of_forall_fourierMeasure_int_eq_zero`), showing that any
Borel probability measure `ν` supported in `[0, 1]` whose Fourier transform vanishes on `x₀ + ℤ`
with `x₀ ∈ [0, 1]` must force `x₀ = 1 / 2` and `ν = 2⁻¹ • δ₀ + 2⁻¹ • δ₁`. As a consequence via
Prokhorov compactness, any family of Borel probability measures supported in `[0, 1]` whose weak
closure avoids `2⁻¹ • δ₀ + 2⁻¹ • δ₁` is an equi-positive family on `[0, 1]`
(`MeasureTheory.exists_equiPositive_Icc_of_separated_symTwoPoint`). All results are proved under
standard Lean axioms.

## Main results

* `MeasureTheory.eq_symTwoPoint_one_half_of_forall_fourierMeasure_int_eq_zero`: unit-interval
  Fourier extinction and symmetric two-point measure rigidity.
* `MeasureTheory.exists_equiPositive_Icc_of_separated_symTwoPoint`: uniform equi-positivity on
  `[0, 1]` (with shift `0` at `x = 0` and uniform radius `θ₀ > 0`) for any family of Borel
  probability measures supported in `[0, 1]` bounded away from `2⁻¹ • δ₀ + 2⁻¹ • δ₁` in weak
  topology.

## Tags

fourier transform, spectral measure, prokhorov compactness, equi-positive family
-/

public section

namespace MeasureTheory

open Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

section UnitIntervalExtinction

private lemma bump_continuous (a b : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ ↦ max (0 : ℝ) (1 - (n : ℝ) * (max 0 (a - t) + max 0 (t - b)))) := by
  fun_prop

private lemma bump_eq_zero_of_bound {a b c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : 1 / c ≤ (N : ℝ)) {t : ℝ} (ht : c ≤ max 0 (a - t) + max 0 (t - b)) :
    max (0 : ℝ) (1 - (N : ℝ) * (max 0 (a - t) + max 0 (t - b))) = 0 := by
  rw [max_eq_left_iff]
  have h1 : 1 ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp hN
  have h2 : (N : ℝ) * c ≤ (N : ℝ) * (max 0 (a - t) + max 0 (t - b)) :=
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  linarith

private lemma periodic_lift_unit_continuous {w : ℝ → ℂ} (hw_cont : Continuous w)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hw_left : ∀ t : ℝ, t < δ → w t = 0)
    (hw_right : ∀ t : ℝ, 1 - δ < t → w t = 0) :
    ∃ f : C(AddCircle (1 : ℝ), ℂ), ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t : AddCircle (1 : ℝ)) = w t := by
  let δ' : ℝ := min δ (1 / 4)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let W : ℝ → ℂ := fun t ↦ w (Int.fract t)
  have hper : Function.Periodic W 1 := fun t ↦ by simp [W, Int.fract_add_one]
  have hcontW : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hInt : ∃ k : ℤ, t = k
    · obtain ⟨k, rfl⟩ := hInt
      have hev : W =ᶠ[𝓝 (k : ℝ)] fun _ ↦ 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        refine ⟨Metric.ball (k : ℝ) δ', fun s hs ↦ ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hδ'0⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        dsimp only [W]
        rcases le_or_gt (k : ℝ) s with hle | hlt
        · have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hle, by linarith⟩
          rw [show Int.fract s = s - k by simp [Int.fract, hfl]]
          exact hw_left (s - k) (by linarith)
        · have hfl : ⌊s⌋ = k - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [show Int.fract s = s - (k - 1 : ℤ) by simp [Int.fract, hfl]]
          push_cast; exact hw_right (s - (k - 1)) (by linarith)
      exact continuousAt_const.congr hev.symm
    · push Not at hInt
      exact hw_cont.continuousAt.comp (continuousAt_fract (fun heq ↦ hInt ⌊t⌋ heq))
  refine ⟨{ toFun := hper.lift, continuous_toFun := hcontW.quotient_lift _ }, fun t ht ↦ ?_⟩
  change hper.lift (t : AddCircle (1 : ℝ)) = w t
  rw [Function.Periodic.lift_coe]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp only [W, Int.fract_one]
    exact (hw_left 0 hδ0).trans (hw_right 1 (by linarith [hδ0])).symm
  · dsimp only [W]; rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private lemma integrable_addCircle_mul_expChar {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure ν] (x₀ : ℝ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x) ν := by
  refine Integrable.mono' (integrable_const ‖f‖) ?_ (ae_of_all ν fun x ↦ ?_)
  · exact ((map_continuous f).comp
      ((AddCircle.continuous_mk' 1).comp (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable.mul
      (continuous_expChar _).aestronglyMeasurable
  · rw [norm_mul, norm_expChar, mul_one]; exact ContinuousMap.norm_coe_le_norm f _

private lemma forall_integral_addCircle_mul_expChar_eq_zero
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure ν] {x₀ : ℝ}
    (hzero : ∀ k : ℤ, fourierMeasure ν (eucl1 (x₀ + k)) = 0) :
    ∀ f : C(AddCircle (1 : ℝ), ℂ),
      ∫ x, f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x ∂ν = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Llin : C(AddCircle (1 : ℝ), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ x, f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x ∂ν
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (integrable_addCircle_mul_expChar x₀ f)
          (integrable_addCircle_mul_expChar x₀ g)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  let L : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ := Llin.mkContinuous 1 fun f ↦ by
    rw [one_mul]; dsimp only [Llin, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖∫ x, f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x ∂ν‖
        ≤ ∫ x, ‖f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖f‖ ∂ν := by
          refine integral_mono_ae (integrable_addCircle_mul_expChar x₀ f).norm (integrable_const _)
            (ae_of_all ν fun x ↦ ?_)
          dsimp only; rw [norm_mul, norm_expChar, mul_one]
          exact ContinuousMap.norm_coe_le_norm f _
      _ = ‖f‖ := by simp
  have hL_fourier : ∀ k : ℤ, L (fourier k) = 0 := fun k ↦ by
    change ∫ x, fourier k ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x ∂ν = 0
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        fourier k ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x) =
        fun x ↦ expChar (eucl1 (x₀ + (-k : ℤ))) x := by
      ext x
      rw [fourier_coe_apply, Complex.ofReal_one, div_one, expChar_def, expChar_def,
        ← Complex.exp_add]
      congr 1
      have hinn1 : ⟪eucl1 x₀, x⟫_ℝ = x₀ * x 0 := by
        simpa [eucl1_coord_zero] using inner_eucl1 x₀ (x 0)
      have hinn2 : ⟪eucl1 (x₀ + (-k : ℤ)), x⟫_ℝ = (x₀ + (-k : ℤ)) * x 0 := by
        simpa [eucl1_coord_zero] using inner_eucl1 (x₀ + (-k : ℤ)) (x 0)
      rw [hinn1, hinn2]; push_cast; ring
    rw [heq, ← fourierMeasure_def]; exact hzero (-k)
  let K : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) := LinearMap.ker L.toLinearMap
  have hK_closed : IsClosed (K : Set C(AddCircle (1 : ℝ), ℂ)) :=
    isClosed_eq L.continuous continuous_const
  have hspan_le : Submodule.span ℂ (Set.range (@fourier 1)) ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hL_fourier k
  have htop_le : (⊤ : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) ≤ K := by
    rw [← span_fourier_closure_eq_top (T := (1 : ℝ))]
    exact Submodule.topologicalClosure_minimal _ hspan_le hK_closed
  exact fun f ↦ htop_le (Submodule.mem_top (R := ℂ))

private lemma measure_image_icc_eq_zero_of_addCircle {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure ν] (hsupp : ν (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0) {x₀ : ℝ}
    (hL_all : ∀ f : C(AddCircle (1 : ℝ), ℂ),
      ∫ x, f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x ∂ν = 0)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ν (eucl1 '' Set.Icc a b) = 0 := by
  set δ : ℝ := min a (1 - b) / 2
  have hδ_pos_min : 0 < min a (1 - b) := lt_min ha (by linarith)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδa : δ < a := (half_lt_self hδ_pos_min).trans_le (min_le_left _ _)
  have hδb : b < 1 - δ := by
    have hle : δ < 1 - b := (half_lt_self hδ_pos_min).trans_le (min_le_right _ _)
    linarith
  let N₀ : ℕ := Nat.ceil (1 / (min (a - δ) ((1 - δ) - b))) + 1
  let bump : ℕ → ℝ → ℝ := fun n t ↦
    max 0 (1 - ((n + N₀ : ℕ) : ℝ) * (max 0 (a - t) + max 0 (t - b)))
  have hbump_range : ∀ n t, bump n t ∈ Set.Icc (0 : ℝ) 1 := fun n t ↦ ⟨le_max_left _ _,
    max_le (by norm_num) (by
      have hnn : 0 ≤ ((n + N₀ : ℕ) : ℝ) * (max 0 (a - t) + max 0 (t - b)) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_max_left _ _) (le_max_left _ _))
      linarith)⟩
  have hN₀_le : ∀ n : ℕ, 1 / min (a - δ) ((1 - δ) - b) ≤ ((n + N₀ : ℕ) : ℝ) := fun n ↦ by
    have hceil := Nat.le_ceil (1 / min (a - δ) ((1 - δ) - b))
    have : (Nat.ceil (1 / min (a - δ) ((1 - δ) - b)) : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.ceil (1 / min (a - δ) ((1 - δ) - b)) ≤ n + N₀ by omega)
    linarith
  have hpos_m : 0 < min (a - δ) ((1 - δ) - b) := lt_min (by linarith) (by linarith)
  have hbump_left : ∀ n t, t < δ → bump n t = 0 := fun n t ht ↦
    bump_eq_zero_of_bound hpos_m (hN₀_le n) (by
      have h1 : a - δ ≤ max 0 (a - t) := (by linarith : a - δ ≤ a - t).trans (le_max_right _ _)
      linarith [min_le_left (a - δ) ((1 - δ) - b), le_max_left (0 : ℝ) (t - b)])
  have hbump_right : ∀ n t, 1 - δ < t → bump n t = 0 := fun n t ht ↦
    bump_eq_zero_of_bound hpos_m (hN₀_le n) (by
      have h1 : (1 - δ) - b ≤ max 0 (t - b) :=
        (by linarith : (1 - δ) - b ≤ t - b).trans (le_max_right _ _)
      linarith [min_le_right (a - δ) ((1 - δ) - b), le_max_left (0 : ℝ) (a - t)])
  have hbump_int : ∀ n : ℕ, ∫ x, (bump n (x 0) : ℂ) ∂ν = 0 := fun n ↦ by
    let w : ℝ → ℂ := fun t ↦ (bump n t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x₀ * t))
    have hw_cont : Continuous w :=
      (Complex.continuous_ofReal.comp (bump_continuous a b (n + N₀))).mul (by fun_prop)
    obtain ⟨f, hf⟩ := periodic_lift_unit_continuous hw_cont hδ0
      (fun t ht ↦ by simp [w, hbump_left n t ht]) (fun t ht ↦ by simp [w, hbump_right n t ht])
    have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        f ((x 0 : ℝ) : AddCircle (1 : ℝ)) * expChar (eucl1 x₀) x) =ᵐ[ν]
        fun x ↦ (bump n (x 0) : ℂ) := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rcases hx with ⟨t, ht, rfl⟩
      rw [eucl1_apply, hf t ht]
      dsimp only [w]
      rw [mul_assoc, expChar_def, inner_eucl1, ← Complex.exp_add]
      have hexp0 : 2 * Real.pi * Complex.I * ((x₀ : ℂ) * t) +
          -(2 * Real.pi * Complex.I) * ((x₀ * t : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hexp0, Complex.exp_zero, mul_one]
    rw [← integral_congr_ae hae]
    exact hL_all f
  have htend_bump : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (bump n t : ℂ)) atTop
      (𝓝 (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) t)) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · have hconst : ∀ n : ℕ, (bump n t : ℂ) = 1 := fun n ↦ by
        dsimp only [bump]
        simp [max_eq_left (by linarith [ht.1] : a - t ≤ 0),
          max_eq_left (by linarith [ht.2] : t - b ≤ 0)]
      simp_rw [hconst, Set.indicator_of_mem ht]; exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem ht]
      have hpos : 0 < max 0 (a - t) + max 0 (t - b) := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · have hm : 0 < max 0 (a - t) := lt_max_iff.mpr (Or.inr (by linarith))
          linarith [le_max_left (0 : ℝ) (t - b)]
        · have hm : 0 < max 0 (t - b) := lt_max_iff.mpr (Or.inr (by linarith))
          linarith [le_max_left (0 : ℝ) (a - t)]
      have hev : ∀ᶠ n : ℕ in atTop, (bump n t : ℂ) = 0 := by
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / (max 0 (a - t) + max 0 (t - b)))
        rw [eventually_atTop]
        refine ⟨M, fun n hn ↦ ?_⟩
        have hle : (M : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n + N₀)
        dsimp only [bump]
        rw [bump_eq_zero_of_bound hpos (hM.le.trans hle) le_rfl, Complex.ofReal_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, (bump n (x 0) : ℂ) ∂ν) atTop
      (𝓝 (∫ x, Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) (x 0) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_ofReal.comp ((bump_continuous a b (n + N₀)).comp
        (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all ν fun x ↦ ?_)
      (ae_of_all ν fun x ↦ htend_bump (x 0))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbump_range n (x 0)).1]
    exact (hbump_range n (x 0)).2
  have hint_ind : ∫ x, Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) (x 0) ∂ν = 0 :=
    tendsto_nhds_unique hlim (by simp only [hbump_int]; exact tendsto_const_nhds)
  have hind_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) (x 0)) =
      (eucl1 '' Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    by_cases hx : x 0 ∈ Set.Icc a b
    · have hx' : x ∈ eucl1 '' Set.Icc a b := ⟨x 0, hx, eucl1_coord_zero x⟩; simp [hx, hx']
    · have hx' : x ∉ eucl1 '' Set.Icc a b := by rintro ⟨t, ht, rfl⟩; exact hx ht
      simp [hx, hx']
  have hm_icc : MeasurableSet (eucl1 '' Set.Icc a b) := by
    change MeasurableSet (eucl1Equiv '' Set.Icc a b)
    exact (isCompact_Icc.image eucl1Equiv.continuous).measurableSet
  rw [hind_eq, integral_indicator_const (1 : ℂ) hm_icc, Complex.real_smul, mul_one,
    Complex.ofReal_eq_zero] at hint_ind
  exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hint_ind

private lemma measure_image_ioo_eq_zero_of_icc_null {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (h_icc : ∀ {a b : ℝ}, 0 < a → b < 1 → ν (eucl1 '' Set.Icc a b) = 0) :
    ν (eucl1 '' Set.Ioo (0 : ℝ) 1) = 0 := by
  have hIoo_eq : Set.Ioo (0 : ℝ) 1 =
      ⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    ext t; simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨ht0, ht1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t) (1 / (1 - t)))
      refine ⟨n, ?_, ?_⟩
      · have hn1 : 1 / t < (n : ℝ) + 3 :=
          (le_max_left _ _).trans_lt (hn.trans (lt_add_of_pos_right _ (by norm_num)))
        exact (div_le_iff₀ (by positivity)).mpr
          (mul_comm ((n : ℝ) + 3) t ▸ ((div_lt_iff₀ ht0).mp hn1).le)
      · have hn2 : 1 / (1 - t) < (n : ℝ) + 3 :=
          (le_max_right _ _).trans_lt (hn.trans (lt_add_of_pos_right _ (by norm_num)))
        have h1 : 1 / ((n : ℝ) + 3) ≤ 1 - t := (div_le_iff₀ (by positivity)).mpr
          (mul_comm ((n : ℝ) + 3) (1 - t) ▸ ((div_lt_iff₀ (sub_pos.mpr ht1)).mp hn2).le)
        exact le_sub_comm.mp h1
    · rintro ⟨n, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      exact ⟨lt_of_lt_of_le hpos h1, lt_of_le_of_lt h2 (sub_lt_self 1 hpos)⟩
  rw [hIoo_eq, Set.image_iUnion, measure_iUnion_null_iff]
  intro n
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  exact h_icc ha (sub_lt_self 1 ha)

private lemma eq_dirac_zero_add_dirac_one_of_compl_null
    {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (htwo_compl : ν ({(0 : EuclideanSpace ℝ (Fin 1)), eucl1 1} : Set _)ᶜ = 0) :
    ν = ν {0} • Measure.dirac 0 + ν {eucl1 1} • Measure.dirac (eucl1 1) := by
  have hne01 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ eucl1 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at h0
  ext s hs
  have hs_eq : s = (s ∩ {0}) ∪ (s ∩ {eucl1 1}) ∪ (s ∩ ({0, eucl1 1}ᶜ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_insert_iff]
    tauto
  have hdisj1 : Disjoint (s ∩ {0}) (s ∩ {eucl1 1}) :=
    Set.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨_, h0⟩ _ h1; exact hne01 (h0.symm.trans h1))
  have hdisj2 : Disjoint ((s ∩ {0}) ∪ (s ∩ {eucl1 1})) (s ∩ ({0, eucl1 1}ᶜ)) :=
    Set.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx _ hnot
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hnot (Or.inl rfl)
      · exact hnot (Or.inr rfl))
  have hm_compl : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin 1)), eucl1 1} : Set _)ᶜ :=
    ((MeasurableSet.singleton (eucl1 1)).insert (0 : EuclideanSpace ℝ (Fin 1))).compl
  conv_lhs => rw [hs_eq]
  rw [measure_union hdisj2 (hs.inter hm_compl),
    measure_mono_null Set.inter_subset_right htwo_compl, add_zero,
    measure_union hdisj1 (hs.inter (MeasurableSet.singleton (eucl1 1)))]
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ s <;> by_cases h1 : eucl1 1 ∈ s <;>
    simp [h0, h1, Measure.dirac_apply' _ hs]

/-- **Unit-interval Fourier extinction**: if a Borel probability measure `ν` on
`EuclideanSpace ℝ (Fin 1)` is supported in `eucl1 '' [0, 1]` and `fourierMeasure ν (eucl1 (x₀ + k))`
vanishes for all `k : ℤ` with `x₀ ∈ [0, 1]`, then `x₀ = 1 / 2` and
`ν = (2⁻¹) • Measure.dirac 0 + (2⁻¹) • Measure.dirac (eucl1 1)`. -/
theorem eq_symTwoPoint_one_half_of_forall_fourierMeasure_int_eq_zero
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure ν]
    (hsupp : ν (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ k : ℤ, fourierMeasure ν (eucl1 (x₀ + k)) = 0) :
    x₀ = 1 / 2 ∧
      ν = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (eucl1 1) := by
  -- Step 1: Extend vanishing on integer translates to all continuous 1-periodic functions.
  have hL_all := forall_integral_addCircle_mul_expChar_eq_zero hzero
  -- Step 2: Conclude ν assigns zero mass to (0, 1), so ν is supported on {0, eucl1 1}.
  have hIoo_null : ν (eucl1 '' Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_image_ioo_eq_zero_of_icc_null (fun ha hb ↦
      measure_image_icc_eq_zero_of_addCircle hsupp hL_all ha hb)
  have htwo_compl : ν ({(0 : EuclideanSpace ℝ (Fin 1)), eucl1 1} : Set _)ᶜ = 0 := by
    have hsub : ({(0 : EuclideanSpace ℝ (Fin 1)), eucl1 1} : Set _)ᶜ ⊆
        (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ ∪ (eucl1 '' Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      by_cases hx_icc : x ∈ eucl1 '' Set.Icc (0 : ℝ) 1
      · right; rcases hx_icc with ⟨t, ht, rfl⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦ hx (by left; rw [← h0, eucl1_zero]),
          lt_of_le_of_ne ht.2 fun h1 ↦ hx (by right; simp [h1])⟩, rfl⟩
      · exact Or.inl hx_icc
    exact measure_mono_null hsub (measure_union_null hsupp hIoo_null)
  have hν_decomp := eq_dirac_zero_add_dirac_one_of_compl_null htwo_compl
  -- Step 3: Evaluate ν(ℝ) = 1 and fourierMeasure ν (eucl1 x₀) = 0 to force
  -- p = q = 1/2 and x₀ = 1/2.
  have hsum_real : ν.real {0} + ν.real {eucl1 1} = 1 := by
    have huniv := measure_univ (μ := ν)
    conv_lhs at huniv => rw [hν_decomp]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one] at huniv
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), huniv, ENNReal.toReal_one]
  have hF0 : fourierMeasure ν (eucl1 x₀) = 0 := by simpa using hzero 0
  have hF0_eq : (ν.real {0} : ℂ) + (ν.real {eucl1 1} : ℂ) * expChar (eucl1 x₀) (eucl1 1) = 0 := by
    have hfin0 : IsFiniteMeasure (ν {0} • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) :=
      ⟨by simp [measure_lt_top]⟩
    have hfin1 : IsFiniteMeasure (ν {eucl1 1} • Measure.dirac (eucl1 1)) :=
      ⟨by simp [measure_lt_top]⟩
    have hfm := hF0
    rw [hν_decomp, fourierMeasure_add, fourierMeasure_smul, fourierMeasure_smul,
      fourierMeasure_dirac, fourierMeasure_dirac, expChar_zero_right, mul_one] at hfm
    simpa [measureReal_def] using hfm
  have hp_eq : ν.real {0} = 1 / 2 := by
    have hnorm : ‖(ν.real {0} : ℂ)‖ =
        ‖-((ν.real {eucl1 1} : ℂ) * expChar (eucl1 x₀) (eucl1 1))‖ :=
      congrArg norm (eq_neg_of_add_eq_zero_left hF0_eq)
    rw [norm_neg, norm_mul, norm_expChar, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg] at hnorm
    linarith
  have hq_eq : ν.real {eucl1 1} = 1 / 2 := by linarith
  have hexp_neg1 : expChar (eucl1 x₀) (eucl1 1) = -1 := by
    rw [hp_eq, hq_eq] at hF0_eq
    have : (1 / 2 : ℂ) + (1 / 2 : ℂ) * expChar (eucl1 x₀) (eucl1 1) = 0 := by simpa using hF0_eq
    linear_combination 2 * this
  have hcos : Real.cos (2 * Real.pi * x₀) = -1 := by
    have hre := congrArg Complex.re hexp_neg1
    rw [expChar_def, inner_eucl1, mul_one] at hre
    have hre' : (Complex.exp (-(2 * Real.pi * Complex.I) * (x₀ : ℂ))).re =
        Real.cos (2 * Real.pi * x₀) := by
      have heq : -(2 * Real.pi * Complex.I) * (x₀ : ℂ) =
          ((-(2 * Real.pi * x₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre'] at hre; simpa using hre
  have hx₀_half : x₀ = 1 / 2 := by
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hcos
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_bound1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx₀.1]
    have hk_bound2 : (k : ℝ) < 1 := by nlinarith [hx₀.2]
    have hk0 : k = 0 := by
      have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk_bound1, by exact_mod_cast hk_bound2⟩
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    nlinarith
  refine ⟨hx₀_half, ?_⟩
  have hν0 : ν {0} = 2⁻¹ := by
    rw [← ofReal_measureReal (measure_ne_top ν _), hp_eq, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hν1 : ν {eucl1 1} = 2⁻¹ := by
    rw [← ofReal_measureReal (measure_ne_top ν _), hq_eq, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hν_decomp, hν0, hν1]

private lemma compl_closedBall_one_eq_zero_of_compl_Icc_eq_zero
    {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hsupp : ν (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ν (Metric.closedBall 0 1)ᶜ = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) hsupp
  rintro ⟨t, ht, rfl⟩
  apply hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_eucl1, abs_of_nonneg ht.1]
  exact ht.2

private lemma exists_pointwise_fourierMeasure_ge_of_separated_symTwoPoint {ι : Type*}
    (ν : ι → Measure (EuclideanSpace ℝ (Fin 1)))
    [hprob : ∀ i, IsProbabilityMeasure (ν i)]
    (hsupp : ∀ i, ν i (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsep : ¬ ∃ u : ℕ → ι, Tendsto (fun n ↦ (ν (u n)).toProbabilityMeasure) atTop
      (𝓝 ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (eucl1 1), ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩)) :
    ∃ c > 0, ∀ (i : ι) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ k : ℤ, c ≤ ‖fourierMeasure (ν i) (eucl1 (x + k))‖ := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ (i : ι) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ k : ℤ, ‖fourierMeasure (ν i) (eucl1 (x + k))‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose u x hx hsmall using hex
  have hK_compact : IsCompact (eucl1 '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image eucl1Equiv.continuous
  let S : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :=
    {μ | ∀ _ : ℕ, μ (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)}
  have hS_compact : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ ↦ (0 : ℝ≥0)) (K := fun _ ↦ eucl1 '' Set.Icc (0 : ℝ) 1)
      tendsto_const_nhds (fun _ ↦ hK_compact) (Or.inr monotone_const)
  have hmem_S : ∀ n : ℕ, (ν (u n)).toProbabilityMeasure ∈ S := fun n _ ↦ by
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simp [hsupp (u n)]
  obtain ⟨μ₀, hμ₀S, φ, hφ_mono, hφ_tendsto⟩ := hS_compact.isSeqCompact hmem_S
  obtain ⟨x₀, hx₀_mem, ψ, hψ_mono, hψ_tendsto⟩ :=
    isCompact_Icc.isSeqCompact (fun n ↦ hx (φ n))
  have hμ_tendsto : Tendsto (fun n ↦ (ν (u (φ (ψ n)))).toProbabilityMeasure) atTop (𝓝 μ₀) :=
    hφ_tendsto.comp hψ_mono.tendsto_atTop
  have hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    have h0 : μ₀ (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0) := hμ₀S 0
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h0
    exact nonpos_iff_eq_zero.mp (by simpa using h0)
  have hball_supp : ∀ i, ν i (Metric.closedBall 0 1)ᶜ = 0 := fun i ↦
    compl_closedBall_one_eq_zero_of_compl_Icc_eq_zero (hsupp i)
  have hzero : ∀ k : ℤ, fourierMeasure (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))
      (eucl1 (x₀ + k)) = 0 := by
    intro k
    have hlim : Tendsto (fun n ↦ fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x₀ + k))) atTop
        (𝓝 (fourierMeasure (μ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (eucl1 (x₀ + k)))) :=
      tendsto_fourierMeasure_of_tendsto_probabilityMeasure hμ_tendsto (eucl1 (x₀ + k))
    have hnorm_lim : Tendsto (fun n ↦ ‖fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x₀ + k))‖) atTop
        (𝓝 ‖fourierMeasure (μ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (eucl1 (x₀ + k))‖) :=
      hlim.norm
    have hnorm_zero : Tendsto (fun n ↦ ‖fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x₀ + k))‖) atTop
        (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ 2 * Real.pi * |x₀ - x (φ (ψ n))| +
          1 / ((φ (ψ n) : ℝ) + 1)) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · calc ‖fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x₀ + k))‖
            ≤ ‖fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x₀ + k)) -
                fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x (φ (ψ n)) + k))‖ +
              ‖fourierMeasure (ν (u (φ (ψ n)))) (eucl1 (x (φ (ψ n)) + k))‖ :=
                norm_le_norm_sub_add _ _
          _ ≤ 2 * Real.pi * 1 * ‖eucl1 (x₀ + k) - eucl1 (x (φ (ψ n)) + k)‖ +
              1 / (((φ (ψ n) : ℝ) + 1)) := by
                gcongr
                · exact norm_fourierMeasure_sub_le_of_compl_closedBall_eq_zero zero_le_one
                    (hball_supp _) _ _
                · exact (hsmall (φ (ψ n)) k).le
          _ = 2 * Real.pi * |x₀ - x (φ (ψ n))| + 1 / ((φ (ψ n) : ℝ) + 1) := by
                rw [← eucl1_sub, norm_eucl1]
                ring_nf
      · have h1 : Tendsto (fun n ↦ 2 * Real.pi * |x₀ - x (φ (ψ n))|) atTop (𝓝 0) := by
          have hd : Tendsto (fun n ↦ |x₀ - x (φ (ψ n))|) atTop (𝓝 0) := by
            have hsub : Tendsto (fun n ↦ x₀ - x (φ (ψ n))) atTop (𝓝 (x₀ - x₀)) :=
              tendsto_const_nhds.sub hψ_tendsto
            simpa [sub_self] using hsub.abs
          simpa [mul_zero] using hd.const_mul (2 * Real.pi)
        have h2 : Tendsto (fun n ↦ (1 : ℝ) / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 0) := by
          have hcomp : Tendsto (fun n : ℕ ↦ (φ (ψ n) : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp
              (hφ_mono.comp hψ_mono).tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hcomp
        simpa using h1.add h2
    exact norm_eq_zero.mp (tendsto_nhds_unique hnorm_lim hnorm_zero)
  have hrig := eq_symTwoPoint_one_half_of_forall_fourierMeasure_int_eq_zero hsupp₀ hx₀_mem hzero
  refine hsep ⟨fun n ↦ u (φ (ψ n)), ?_⟩
  have hμ₀_eq : μ₀ = ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (eucl1 1), ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩ := by
    ext s
    simp [hrig.2]
  rwa [← hμ₀_eq]

private lemma gt_of_le_fourierMeasure_of_abs_le
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure ν]
    (hball : ν (Metric.closedBall 0 1)ᶜ = 0)
    {C c ξ y : ℝ} (hC_pos : 0 < C) (hCc : C ≤ c / 2)
    (hc : c ≤ ‖fourierMeasure ν (eucl1 ξ)‖)
    (hy : y ∈ Set.Icc (-(C / (4 * Real.pi))) (C / (4 * Real.pi))) :
    C < ‖fourierMeasure ν (eucl1 (ξ + y))‖ := by
  have hlip := norm_fourierMeasure_sub_le_of_compl_closedBall_eq_zero zero_le_one hball
    (eucl1 ξ) (eucl1 (ξ + y))
  have hdiff : eucl1 ξ - eucl1 (ξ + y) = eucl1 (-y) := by
    rw [← eucl1_sub]; congr 1; ring
  rw [hdiff, norm_eucl1, abs_neg] at hlip
  have hrev : ‖fourierMeasure ν (eucl1 ξ)‖ - ‖fourierMeasure ν (eucl1 (ξ + y))‖ ≤
      ‖fourierMeasure ν (eucl1 ξ) - fourierMeasure ν (eucl1 (ξ + y))‖ :=
    norm_sub_norm_le _ _
  have hy_abs : |y| ≤ C / (4 * Real.pi) := abs_le.mpr hy
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 2 * Real.pi * 1 * |y| ≤ C / 2 := by
    calc 2 * Real.pi * 1 * |y| ≤ 2 * Real.pi * (C / (4 * Real.pi)) := by nlinarith
      _ = C / 2 := by field_simp [hpi.ne']; ring
  linarith

/-- **Unit-interval equi-positivity via Prokhorov compactness**: let `Φ` be a family of Borel
probability measures on `EuclideanSpace ℝ (Fin 1)` supported in `eucl1 '' [0, 1]`. Suppose no
sequence `ν_n ∈ Φ` converges weakly to the symmetric two-point measure
`2⁻¹ • δ_0 + 2⁻¹ • δ_{eucl1 1}`. Then there exist `C > 0` and `θ₀ > 0` such that for every
`ν ∈ Φ` and every `x ∈ [0, 1]`, there exists an integer `k : ℤ` (with `k = 0` when `x = 0`)
satisfying `C < ‖fourierMeasure ν (eucl1 (x + y + k))‖` for all `y ∈ [-θ₀, θ₀]`. -/
theorem exists_equiPositive_Icc_of_separated_symTwoPoint {ι : Type*}
    (ν : ι → Measure (EuclideanSpace ℝ (Fin 1)))
    [hprob : ∀ i, IsProbabilityMeasure (ν i)]
    (hsupp : ∀ i, ν i (eucl1 '' Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsep : ¬ ∃ u : ℕ → ι, Tendsto (fun n ↦ (ν (u n)).toProbabilityMeasure) atTop
      (𝓝 ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (eucl1 1), ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩)) :
    ∃ C > 0, ∃ θ₀ > 0, ∀ (i : ι) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ k : ℤ, (x = 0 → k = 0) ∧
        ∀ y ∈ Set.Icc (-θ₀) θ₀, C < ‖fourierMeasure (ν i) (eucl1 (x + y + k))‖ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pointwise_fourierMeasure_ge_of_separated_symTwoPoint ν hsupp hsep
  let C : ℝ := min (c / 2) (1 / 2)
  have hC_pos : 0 < C := lt_min (by positivity) (by norm_num)
  let θ₀ : ℝ := C / (4 * Real.pi)
  have hθ₀_pos : 0 < θ₀ := by positivity
  refine ⟨C, hC_pos, θ₀, hθ₀_pos, fun i x hx ↦ ?_⟩
  have hball_supp : ν i (Metric.closedBall 0 1)ᶜ = 0 :=
    compl_closedBall_one_eq_zero_of_compl_Icc_eq_zero (hsupp i)
  by_cases hx0 : x = 0
  · refine ⟨0, fun _ ↦ rfl, fun y hy ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ ‖fourierMeasure (ν i) (eucl1 0)‖ := by simp
    simpa [hx0] using gt_of_le_fourierMeasure_of_abs_le hball_supp hC_pos (min_le_right _ _) h1 hy
  · obtain ⟨k, hk⟩ := hc i x hx
    refine ⟨k, fun h ↦ absurd h hx0, fun y hy ↦ ?_⟩
    have hgt := gt_of_le_fourierMeasure_of_abs_le hball_supp hC_pos (min_le_left _ _) hk hy
    simpa only [show x + y + (k : ℝ) = x + (k : ℝ) + y by ring] using hgt

end UnitIntervalExtinction

end MeasureTheory
