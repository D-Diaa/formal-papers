module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteKernelBulk
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Bulk GUE Counting Mean and Mesoscopic Integral Helpers

Foundations (under standard Lean axioms) for the Gustavsson GUE bulk counting CLT:
1. Exact full-line and half-line trace identities for `hermiteKernel N` via reflection symmetry
   `hermiteKernel_neg`, yielding a uniform `O(1)` bulk mean bound without touching the spectral
   edges `±2`.
2. Christoffel--Darboux far-away tail bound `≤ 2 N / R²` using only `∫ ψ_n² = 1`.
3. Exact evaluation of the leading logarithmic double integral `log (δ / ε)` on the mesoscopic
   triangle `{u ≥ 0, v ≥ 0, ε ≤ u + v ≤ δ}`, the `O(δ)` bound on the `1 / (u + v)` error
   integral, and the `O(1)` integration-by-parts bound on the oscillatory cosine integral in
   angular coordinates `x = 2 cos θ`.

## Main declarations

* `ProbabilityTheory.integrable_hermiteKernel_diag`,
  `ProbabilityTheory.integral_hermiteKernel_diag`,
  `ProbabilityTheory.integral_hermiteKernel_diag_Ici_zero`: exact trace and half-line identities.
* `ProbabilityTheory.exists_abs_integral_hermiteKernel_Ici_sub_le`: uniform `O(1)` bulk
  half-line mean asymptotic.
* `ProbabilityTheory.hermiteKernel_sq_eq_double_sum`,
  `ProbabilityTheory.hermiteKernel_sq_integrable_snd`,
  `ProbabilityTheory.integrable_setIntegral_hermiteKernel_sq`,
  `ProbabilityTheory.far_hermiteKernel_sq_integral_le`: kernel-square integrability and far-away
  tail bound.
* `ProbabilityTheory.leading_log_double_integral`,
  `ProbabilityTheory.inv_sum_double_integral_le`,
  `ProbabilityTheory.abs_oscillatory_double_integral_le`,
  `ProbabilityTheory.mesoscopic_fubini_swap`: 2D mesoscopic integral estimates.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Exact trace, half-line symmetry, and uniform bulk mean asymptotic -/

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert c t, f i x) = fun x ↦ f c x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hc
    rw [hEq]
    exact (hf c (Finset.mem_insert_self c t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert c t, f i x) = fun x ↦ f c x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hc
    rw [hEq, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c t))
      (intervalIntegrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hc]

/-- Double-sum expansion of `hermiteKernel N X Y ^ 2`. -/
theorem hermiteKernel_sq_eq_double_sum (N : ℕ) (X Y : ℝ) :
    hermiteKernel N X Y ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
          (TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) := by
  rw [hermiteKernel_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Continuity of `Y ↦ hermiteKernel N X Y`. -/
theorem continuous_hermiteKernel_snd (N : ℕ) (X : ℝ) :
    Continuous (fun Y : ℝ ↦ hermiteKernel N X Y) := by
  have heq : (fun Y : ℝ ↦ hermiteKernel N X Y) =
      fun Y ↦ ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j X * TauCeti.hermiteFunction j Y :=
    funext fun Y ↦ hermiteKernel_def N X Y
  rw [heq]
  have hterm : ∀ j : ℕ, Continuous (fun Y : ℝ ↦
      TauCeti.hermiteFunction j X * TauCeti.hermiteFunction j Y) :=
    fun j ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction j)
  fun_prop

/-- Continuity of the diagonal Hermite kernel `X ↦ hermiteKernel N X X`. -/
theorem continuous_hermiteKernel_diag (N : ℕ) :
    Continuous (fun X : ℝ ↦ hermiteKernel N X X) := by
  have heq : (fun X : ℝ ↦ hermiteKernel N X X) =
      fun X ↦ ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j X * TauCeti.hermiteFunction j X :=
    funext fun X ↦ hermiteKernel_def N X X
  rw [heq]
  have hterm : ∀ j : ℕ, Continuous (fun X : ℝ ↦
      TauCeti.hermiteFunction j X * TauCeti.hermiteFunction j X) :=
    fun j ↦ (TauCeti.continuous_hermiteFunction j).mul (TauCeti.continuous_hermiteFunction j)
  fun_prop

/-- The diagonal Hermite kernel `x ↦ hermiteKernel N x x` is integrable on `ℝ`. -/
theorem integrable_hermiteKernel_diag (N : ℕ) :
    Integrable (fun x : ℝ ↦ hermiteKernel N x x) volume := by
  have heq : (fun x : ℝ ↦ hermiteKernel N x x) =
      fun x ↦ ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x :=
    funext fun x ↦ hermiteKernel_def N x x
  rw [heq]
  exact integrable_finset_sum' _ fun j _ ↦
    (TauCeti.memLp_two_hermiteFunction j).integrable_mul (TauCeti.memLp_two_hermiteFunction j)

/-- Exact trace identity `∫ x : ℝ, hermiteKernel N x x = N`. -/
theorem integral_hermiteKernel_diag (N : ℕ) :
    ∫ x : ℝ, hermiteKernel N x x = (N : ℝ) := by
  have heq : (fun x : ℝ ↦ hermiteKernel N x x) =
      fun x ↦ ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x :=
    funext fun x ↦ hermiteKernel_def N x x
  rw [heq, integral_finset_sum' (Finset.range N)
    (fun j x ↦ TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x) fun j _ ↦
      (TauCeti.memLp_two_hermiteFunction j).integrable_mul (TauCeti.memLp_two_hermiteFunction j)]
  simp [TauCeti.integral_hermiteFunction_mul_hermiteFunction]

/-- Exact half-line trace identity `∫ x in Ici 0, hermiteKernel N x x = N / 2` by evenness. -/
theorem integral_hermiteKernel_diag_Ici_zero (N : ℕ) :
    ∫ x in Ici (0 : ℝ), hermiteKernel N x x = (N : ℝ) / 2 := by
  have hcomp : ∫ x in (Ici (0 : ℝ))ᶜ, hermiteKernel N x x =
      ∫ x in Ici (0 : ℝ), hermiteKernel N x x := by
    rw [Set.compl_Ici, ← integral_Iic_eq_integral_Iio]
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by
      ext x; simp [MeasurableEquiv.neg]
    rw [← hpre]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ hermiteKernel N x x) (Ici (0 : ℝ))
    simpa only [MeasurableEquiv.neg_apply, hermiteKernel_neg] using h
  have hsum := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici
    (integrable_hermiteKernel_diag N)
  rw [hcomp, integral_hermiteKernel_diag] at hsum
  linarith

private lemma integral_hermiteKernel_diag_Ici_eq_sub (N : ℕ) (T : ℝ) :
    ∫ x in Ici T, hermiteKernel N x x =
      (N : ℝ) / 2 - ∫ x in (0 : ℝ)..T, hermiteKernel N x x := by
  have hint : Integrable (fun x : ℝ ↦ hermiteKernel N x x) volume :=
    integrable_hermiteKernel_diag N
  rcases le_total 0 T with hT | hT
  · have hdisj : Disjoint (Ico (0 : ℝ) T) (Ici T) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2 h1.2
    have hunion : Ico (0 : ℝ) T ∪ Ici T = Ici (0 : ℝ) := Set.Ico_union_Ici_eq_Ici hT
    have h := setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn
    rw [hunion, integral_hermiteKernel_diag_Ici_zero, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT] at h
    linarith
  · have hdisj : Disjoint (Ico T (0 : ℝ)) (Ici (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2 h1.2
    have hunion : Ico T (0 : ℝ) ∪ Ici (0 : ℝ) = Ici T := Set.Ico_union_Ici_eq_Ici hT
    have h := setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn
    rw [hunion, integral_hermiteKernel_diag_Ici_zero, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_symm 0 T] at h
    linarith

private lemma integral_stdSemicircleDensity_zero_to (t : ℝ) :
    ∫ y in (0 : ℝ)..t, stdSemicircleDensity y = cdf (semicircleReal 0 1) t - 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_cdf_semicircleReal_zero_one y)
    (continuous_stdSemicircleDensity.intervalIntegrable 0 t)
  simpa only [cdf_semicircleReal_zero_one_zero] using h

/-- **Uniform bulk half-line mean asymptotic**: for any `0 < δ < 2`, there exist `C > 0` and
`N₀ ≥ 5` such that for all `N ≥ N₀` and all `t ∈ [-2 + δ, 2 - δ]`,
`|(∫ x in Ici (√(N / 2) * t), hermiteKernel N x x) - N * (1 - cdf (semicircleReal 0 1) t)| ≤ C`. -/
theorem exists_abs_integral_hermiteKernel_Ici_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ C > 0, ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc (-2 + δ) (2 - δ),
      |(∫ x in Ici (Real.sqrt ((N : ℝ) / 2) * t), hermiteKernel N x x) -
          (N : ℝ) * (1 - cdf (semicircleReal 0 1) t)| ≤ C := by
  obtain ⟨Cd, hCd, N₀, hN₀, hdiag⟩ :=
    exists_abs_hermiteKernel_diag_sub_semicircle_le (show 0 < δ / 2 by linarith) (by linarith)
  refine ⟨2 * Cd, by positivity, N₀, hN₀, fun N hN t ht ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set s : ℝ := Real.sqrt ((N : ℝ) / 2)
  have hs_pos : 0 < s := by positivity
  have hs_mul_s2 : s * Real.sqrt (2 * (N : ℝ)) = (N : ℝ) := by
    simp only [s]
    rw [← Real.sqrt_mul (by positivity),
      show ((N : ℝ) / 2) * (2 * (N : ℝ)) = (N : ℝ) ^ 2 by ring, Real.sqrt_sq hNpos.le]
  have hcov : ∫ x in (0 : ℝ)..(s * t), hermiteKernel N x x =
      ∫ y in (0 : ℝ)..t, s * hermiteKernel N (s * y) (s * y) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x ↦ hermiteKernel N x x) hs_pos.ne']
    simp [mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hs_pos.ne']
  have hsc : (N : ℝ) * (1 - cdf (semicircleReal 0 1) t) =
      (N : ℝ) / 2 - ∫ y in (0 : ℝ)..t, (N : ℝ) * stdSemicircleDensity y := by
    rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_zero_to]; ring
  rw [integral_hermiteKernel_diag_Ici_eq_sub N (s * t), hcov, hsc]
  have hsub_eq : ((N : ℝ) / 2 - ∫ y in (0 : ℝ)..t, s * hermiteKernel N (s * y) (s * y)) -
      ((N : ℝ) / 2 - ∫ y in (0 : ℝ)..t, (N : ℝ) * stdSemicircleDensity y) =
      -(∫ y in (0 : ℝ)..t, (s * hermiteKernel N (s * y) (s * y) -
        (N : ℝ) * stdSemicircleDensity y)) := by
    have hcont1 : Continuous (fun y : ℝ ↦ s * hermiteKernel N (s * y) (s * y)) :=
      continuous_const.mul ((continuous_hermiteKernel_diag N).comp
        (continuous_const.mul continuous_id))
    have hcont2 : Continuous (fun y : ℝ ↦ (N : ℝ) * stdSemicircleDensity y) :=
      continuous_const.mul continuous_stdSemicircleDensity
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    ring
  rw [hsub_eq, abs_neg]
  have hpt : ∀ y ∈ Set.uIcc (0 : ℝ) t,
      |s * hermiteKernel N (s * y) (s * y) - (N : ℝ) * stdSemicircleDensity y| ≤ Cd := fun y hy ↦ by
    have hy_mem : y ∈ Icc (-2 + δ) (2 - δ) :=
      (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht) hy
    have hratio : s * y / Real.sqrt (2 * (N : ℝ)) = y / 2 := by
      rw [Real.sqrt_mul two_pos.le]; simp only [s]; rw [Real.sqrt_div hNpos.le]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      calc Real.sqrt (N : ℝ) / Real.sqrt 2 * y / (Real.sqrt 2 * Real.sqrt (N : ℝ))
          = y / (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hs2_ne, hsN_ne]
        _ = y / 2 := by rw [hs2, div_self hsN_ne, mul_one]
    have hbulk : |s * y / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δ / 2 := by
      rw [hratio, abs_le]; constructor <;> linarith [hy_mem.1, hy_mem.2]
    have hd := hdiag N hN (s * y) hbulk
    have hdiv_s : s * y / Real.sqrt ((N : ℝ) / 2) = y := by
      change s * y / s = y; exact mul_div_cancel_left₀ y hs_pos.ne'
    rw [hdiv_s] at hd
    have hfac : s * hermiteKernel N (s * y) (s * y) - (N : ℝ) * stdSemicircleDensity y =
        s * (hermiteKernel N (s * y) (s * y) -
          Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity y) := by
      rw [mul_sub, ← mul_assoc, hs_mul_s2]
    rw [hfac, abs_mul, abs_of_pos hs_pos]
    have hs_le : s ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc s * |hermiteKernel N (s * y) (s * y) -
            Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity y|
        ≤ Real.sqrt (N : ℝ) * (Cd / Real.sqrt (N : ℝ)) :=
          mul_le_mul hs_le hd (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = Cd := mul_div_cancel₀ Cd (Real.sqrt_pos.mpr hNpos).ne'
  have habs_int : |∫ y in (0 : ℝ)..t,
      (s * hermiteKernel N (s * y) (s * y) - (N : ℝ) * stdSemicircleDensity y)| ≤
      Cd * |t - 0| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := Cd) fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact hpt y (Set.uIoc_subset_uIcc hy)
    rwa [Real.norm_eq_abs] at hnorm
  have ht_abs : |t - 0| ≤ 2 := by
    rw [sub_zero, abs_le]; constructor <;> linarith [ht.1, ht.2]
  calc _ ≤ Cd * |t - 0| := habs_int
    _ ≤ Cd * 2 := mul_le_mul_of_nonneg_left ht_abs hCd.le
    _ = 2 * Cd := by ring

/-! ### Kernel-square integrability and Christoffel--Darboux far-away tail bound -/

/-- `Y ↦ hermiteKernel N X Y ^ 2` is integrable on `ℝ`. -/
theorem hermiteKernel_sq_integrable_snd (N : ℕ) (X : ℝ) :
    Integrable (fun Y : ℝ ↦ hermiteKernel N X Y ^ 2) volume := by
  rw [show (fun Y : ℝ ↦ hermiteKernel N X Y ^ 2) = _ from
    funext (hermiteKernel_sq_eq_double_sum N X)]
  exact integrable_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun k _ ↦
    ((TauCeti.memLp_two_hermiteFunction j).integrable_mul
      (TauCeti.memLp_two_hermiteFunction k)).const_mul _

/-- Cauchy--Schwarz bound `K_N(X, Y)² ≤ K_N(X, X) * K_N(Y, Y)`. -/
theorem hermiteKernel_sq_le_mul_diag (N : ℕ) (X Y : ℝ) :
    hermiteKernel N X Y ^ 2 ≤ hermiteKernel N X X * hermiteKernel N Y Y := by
  simp only [hermiteKernel_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j ↦ TauCeti.hermiteFunction j X) (fun j ↦ TauCeti.hermiteFunction j Y)
  have heq1 : ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j X ^ 2 =
      ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j X * TauCeti.hermiteFunction j X :=
    Finset.sum_congr rfl fun j _ ↦ sq _
  have heq2 : ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j Y ^ 2 =
      ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction j Y :=
    Finset.sum_congr rfl fun j _ ↦ sq _
  rwa [heq1, heq2] at hcs

/-- Set-integral expansion of `∫ Y in S, hermiteKernel N X Y ^ 2` as a finite bilinear sum. -/
theorem setIntegral_hermiteKernel_sq_eq_sum (N : ℕ) (X : ℝ) (S : Set ℝ) :
    ∫ Y in S, hermiteKernel N X Y ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
          ∫ Y in S, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y := by
  simp_rw [hermiteKernel_sq_eq_double_sum N X]
  rw [integral_finset_sum' (Finset.range N)
    (fun j Y ↦ ∑ k ∈ Finset.range N,
      (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
        (TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y)) fun j _ ↦
      integrable_finset_sum' _ fun k _ ↦
        (((TauCeti.memLp_two_hermiteFunction j).integrable_mul
          (TauCeti.memLp_two_hermiteFunction k)).integrableOn).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum' (Finset.range N)
    (fun k Y ↦ (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
      (TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y)) fun k _ ↦
      (((TauCeti.memLp_two_hermiteFunction j).integrable_mul
        (TauCeti.memLp_two_hermiteFunction k)).integrableOn).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- Interval-integral expansion of `∫ Y in a..b, hermiteKernel N X Y ^ 2` as a finite bilinear
sum. -/
theorem intervalIntegral_hermiteKernel_sq_eq_sum (N : ℕ) (X a b : ℝ) :
    ∫ Y in a..b, hermiteKernel N X Y ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
          ∫ Y in a..b, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y := by
  simp_rw [hermiteKernel_sq_eq_double_sum N X]
  rw [intervalIntegral_finset_sum' (Finset.range N)
    (fun j Y ↦ ∑ k ∈ Finset.range N,
      (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
        (TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y)) fun j _ ↦
      intervalIntegrable_finset_sum' (Finset.range N) fun k _ ↦
        (((TauCeti.memLp_two_hermiteFunction j).integrable_mul
          (TauCeti.memLp_two_hermiteFunction k)).intervalIntegrable).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_finset_sum' (Finset.range N)
    (fun k Y ↦ (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
      (TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y)) fun k _ ↦
      (((TauCeti.memLp_two_hermiteFunction j).integrable_mul
        (TauCeti.memLp_two_hermiteFunction k)).intervalIntegrable).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- `X ↦ ∫ Y in S, hermiteKernel N X Y ^ 2` is integrable on `ℝ` for every `S : Set ℝ`. -/
theorem integrable_setIntegral_hermiteKernel_sq (N : ℕ) (S : Set ℝ) :
    Integrable (fun X : ℝ ↦ ∫ Y in S, hermiteKernel N X Y ^ 2) volume := by
  have heq : (fun X : ℝ ↦ ∫ Y in S, hermiteKernel N X Y ^ 2) =
      fun X ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (∫ Y in S, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) *
          (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) := by
    funext X
    rw [setIntegral_hermiteKernel_sq_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [heq]
  exact integrable_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun k _ ↦
    ((TauCeti.memLp_two_hermiteFunction j).integrable_mul
      (TauCeti.memLp_two_hermiteFunction k)).const_mul _

/-- Far-away tail bound via Christoffel--Darboux and `∫ ψ_n² = 1`:
for `R > 0`, the region `|X - Y| ≥ R` contributes at most `2 N / R²`. -/
theorem far_hermiteKernel_sq_integral_le {N : ℕ} (hN : 1 ≤ N) {T R : ℝ} (hR : 0 < R) :
    ∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2 ≤
      2 * (N : ℝ) / R ^ 2 := by
  have hpt : ∀ X : ℝ, ∀ Y ∈ Iio T ∩ Iic (X - R),
      hermiteKernel N X Y ^ 2 ≤
        ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) :=
    fun X Y hY ↦ by
      have hY_le : Y ≤ X - R := hY.2
      have hdiff : R ≤ X - Y := by linarith
      have hne : X ≠ Y := fun h ↦ by subst h; linarith
      rw [hermiteKernel_christoffel_darboux hN hne, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hab : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
        nlinarith [sq_nonneg (a + b)]
      have hnum : (TauCeti.hermiteFunction N X * TauCeti.hermiteFunction (N - 1) Y -
          TauCeti.hermiteFunction (N - 1) X * TauCeti.hermiteFunction N Y) ^ 2 ≤
          2 * (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) := by
        calc _ ≤ 2 * ((TauCeti.hermiteFunction N X * TauCeti.hermiteFunction (N - 1) Y) ^ 2 +
                (TauCeti.hermiteFunction (N - 1) X * TauCeti.hermiteFunction N Y) ^ 2) := hab _ _
          _ = _ := by ring
      have hden : R ^ 2 ≤ (X - Y) ^ 2 := by nlinarith
      calc ((N : ℝ) / 2) *
              (TauCeti.hermiteFunction N X * TauCeti.hermiteFunction (N - 1) Y -
                TauCeti.hermiteFunction (N - 1) X * TauCeti.hermiteFunction N Y) ^ 2 / (X - Y) ^ 2
          ≤ ((N : ℝ) / 2) *
              (2 * (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
                TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2)) / R ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
              (by positivity) hden
        _ = _ := by ring
  have hinner : ∀ X : ℝ,
      ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2 ≤
        ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 + TauCeti.hermiteFunction (N - 1) X ^ 2) := fun X ↦ by
    have hg_int : Integrable (fun Y : ℝ ↦ ((N : ℝ) / R ^ 2) *
        (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
          TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2)) volume :=
      (((TauCeti.memLp_two_hermiteFunction (N - 1)).integrable_sq.const_mul _).add
        ((TauCeti.memLp_two_hermiteFunction N).integrable_sq.const_mul _)).const_mul _
    have hle1 : ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2 ≤
        ∫ Y in (Iio T ∩ Iic (X - R)), ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) :=
      setIntegral_mono_on (hermiteKernel_sq_integrable_snd N X).integrableOn hg_int.integrableOn
        (measurableSet_Iio.inter measurableSet_Iic) (fun Y hY ↦ hpt X Y hY)
    have hle2 : ∫ Y in (Iio T ∩ Iic (X - R)), ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) ≤
        ∫ Y : ℝ, ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) :=
      setIntegral_le_integral hg_int (ae_of_all _ fun Y ↦ by positivity)
    have heval : ∫ Y : ℝ, ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 * TauCeti.hermiteFunction (N - 1) Y ^ 2 +
            TauCeti.hermiteFunction (N - 1) X ^ 2 * TauCeti.hermiteFunction N Y ^ 2) =
        ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 + TauCeti.hermiteFunction (N - 1) X ^ 2) := by
      rw [integral_const_mul,
        integral_add ((TauCeti.memLp_two_hermiteFunction (N - 1)).integrable_sq.const_mul _)
          ((TauCeti.memLp_two_hermiteFunction N).integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul]
      have hsq : ∀ m : ℕ, ∫ Y : ℝ, TauCeti.hermiteFunction m Y ^ 2 = 1 := fun m ↦ by
        simpa only [sq, ite_true] using TauCeti.integral_hermiteFunction_mul_hermiteFunction m m
      rw [hsq (N - 1), hsq N, mul_one, mul_one]
    exact (hle1.trans hle2).trans_eq heval
  have houter_dom : Integrable (fun X : ℝ ↦ ((N : ℝ) / R ^ 2) *
      (TauCeti.hermiteFunction N X ^ 2 + TauCeti.hermiteFunction (N - 1) X ^ 2)) volume :=
    ((TauCeti.memLp_two_hermiteFunction N).integrable_sq.add
      (TauCeti.memLp_two_hermiteFunction (N - 1)).integrable_sq).const_mul _
  have houter_int : IntegrableOn
      (fun X : ℝ ↦ ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2) (Ici T) volume := by
    refine Integrable.mono' houter_dom.integrableOn ?_ ?_
    · have hcont : Continuous
          (fun X : ℝ ↦ ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2) := by
        have heq : ∀ X : ℝ, ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2 =
            ∫ Y in Iic (min T (X - R)), hermiteKernel N X Y ^ 2 := fun X ↦ by
          by_cases h : X - R < T
          · rw [min_eq_right h.le, Set.inter_eq_right.mpr fun y hy ↦ lt_of_le_of_lt hy h]
          · push Not at h
            rw [min_eq_left h, Set.inter_eq_left.mpr fun y hy ↦ le_trans (le_of_lt hy) h,
              integral_Iic_eq_integral_Iio]
        simp_rw [heq, setIntegral_hermiteKernel_sq_eq_sum]
        have hterm : ∀ j k : ℕ, Continuous (fun X : ℝ ↦
            (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
              ∫ Y in Iic (min T (X - R)),
                TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) := fun j k ↦ by
          have hf_int : Integrable (fun Y : ℝ ↦
              TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) volume :=
            (TauCeti.memLp_two_hermiteFunction j).integrable_mul
              (TauCeti.memLp_two_hermiteFunction k)
          have hIic_cont : Continuous (fun a : ℝ ↦ ∫ Y in Iic a,
              TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) := by
            have hsplit : (fun a : ℝ ↦ ∫ Y in Iic a,
                TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) =
                fun a ↦ (∫ Y in Iic (0 : ℝ),
                  TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) +
                  ∫ Y in (0 : ℝ)..a,
                    TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y := by
              funext a
              rcases le_total 0 a with ha | ha
              · have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 a) :=
                  Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1
                have hunion : Iic (0 : ℝ) ∪ Ioc 0 a = Iic a := Set.Iic_union_Ioc_eq_Iic ha
                rw [intervalIntegral.integral_of_le ha, ← setIntegral_union hdisj measurableSet_Ioc
                  hf_int.integrableOn hf_int.integrableOn, hunion]
              · have hdisj : Disjoint (Iic a) (Ioc a 0) :=
                  Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1
                have hunion : Iic a ∪ Ioc a 0 = Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic ha
                rw [intervalIntegral.integral_symm a 0, intervalIntegral.integral_of_le ha,
                  ← hunion, setIntegral_union hdisj measurableSet_Ioc
                    hf_int.integrableOn hf_int.integrableOn]
                ring
            rw [hsplit]
            exact continuous_const.add
              (intervalIntegral.continuous_primitive (fun a b ↦ hf_int.intervalIntegrable) 0)
          exact ((TauCeti.continuous_hermiteFunction j).mul
            (TauCeti.continuous_hermiteFunction k)).mul
            (hIic_cont.comp (continuous_const.min (continuous_id.sub continuous_const)))
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with X
      rw [Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_Iio.inter measurableSet_Iic)
        fun _ _ ↦ sq_nonneg _)]
      exact hinner X
  calc ∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R)), hermiteKernel N X Y ^ 2
      ≤ ∫ X in Ici T, ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 + TauCeti.hermiteFunction (N - 1) X ^ 2) :=
        setIntegral_mono_on houter_int houter_dom.integrableOn measurableSet_Ici
          fun X _ ↦ hinner X
    _ ≤ ∫ X : ℝ, ((N : ℝ) / R ^ 2) *
          (TauCeti.hermiteFunction N X ^ 2 + TauCeti.hermiteFunction (N - 1) X ^ 2) :=
        setIntegral_le_integral houter_dom (ae_of_all _ fun X ↦ by positivity)
    _ = 2 * (N : ℝ) / R ^ 2 := by
        rw [integral_const_mul,
          integral_add (TauCeti.memLp_two_hermiteFunction N).integrable_sq
            (TauCeti.memLp_two_hermiteFunction (N - 1)).integrable_sq]
        have hsq : ∀ m : ℕ, ∫ X : ℝ, TauCeti.hermiteFunction m X ^ 2 = 1 := fun m ↦ by
          simpa only [sq, ite_true] using TauCeti.integral_hermiteFunction_mul_hermiteFunction m m
        rw [hsq N, hsq (N - 1)]; ring

/-! ### Mesoscopic 2D integral evaluations and oscillatory IBP bound -/

/-- Exact evaluation of the inner `((u + v) ^ 2)⁻¹` integral on `[max 0 (ε - u), δ - u]`. -/
theorem inner_inv_sq_integral {ε δ u : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hu : u ∈ Icc (0 : ℝ) δ) :
    ∫ v in (max (0 : ℝ) (ε - u))..(δ - u), ((u + v) ^ 2)⁻¹ = (max u ε)⁻¹ - δ⁻¹ := by
  set a := max (0 : ℝ) (ε - u)
  set b := δ - u
  have ha_ge : ε ≤ u + a := by simp only [a]; linarith [le_max_right (0 : ℝ) (ε - u)]
  have hab : a ≤ b := by simp only [a, b]; exact max_le (by linarith [hu.2]) (by linarith)
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun w : ℝ ↦ -(u + w)⁻¹) (((u + v) ^ 2)⁻¹) v := fun v hv ↦ by
    rw [Set.uIcc_of_le hab] at hv
    have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
    have h1 : HasDerivAt (fun w : ℝ ↦ u + w) 1 v := by
      simpa using (hasDerivAt_id' v).const_add u
    convert (h1.inv hpos.ne').neg using 1; field_simp [hpos.ne']
  have hint : IntervalIntegrable (fun v : ℝ ↦ ((u + v) ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab] at hv
    have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
    exact (((continuous_const.add continuous_id).pow 2).continuousAt.inv₀
      (pow_ne_zero 2 hpos.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hub : u + b = δ := by simp only [b]; ring
  have hua : u + a = max u ε := by
    simp only [a]
    rcases le_total u ε with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  rw [hub, hua]; ring

/-- Exact evaluation of the inner `(u + v)⁻¹` integral on `[max 0 (ε - u), δ - u]`. -/
theorem inner_inv_integral {ε δ u : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hu : u ∈ Icc (0 : ℝ) δ) :
    ∫ v in (max (0 : ℝ) (ε - u))..(δ - u), (u + v)⁻¹ = Real.log (δ / max u ε) := by
  set a := max (0 : ℝ) (ε - u)
  set b := δ - u
  have ha_ge : ε ≤ u + a := by simp only [a]; linarith [le_max_right (0 : ℝ) (ε - u)]
  have hab : a ≤ b := by simp only [a, b]; exact max_le (by linarith [hu.2]) (by linarith)
  have hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun w : ℝ ↦ Real.log (u + w)) (u + v)⁻¹ v :=
    fun v hv ↦ by
      rw [Set.uIcc_of_le hab] at hv
      have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
      simpa using ((hasDerivAt_id' v).const_add u).log hpos.ne'
  have hint : IntervalIntegrable (fun v : ℝ ↦ (u + v)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab] at hv
    have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
    exact ((continuous_const.add continuous_id).continuousAt.inv₀ hpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hub : u + b = δ := by simp only [b]; ring
  have hua : u + a = max u ε := by
    simp only [a]
    rcases le_total u ε with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  rw [hub, hua, ← Real.log_div (lt_of_lt_of_le hε hεδ).ne'
    (lt_of_lt_of_le hε (le_max_right u ε)).ne']

/-- Exact value of the leading logarithmic double integral on `{u ≥ 0, v ≥ 0, ε ≤ u + v ≤ δ}`. -/
theorem leading_log_double_integral {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), ((u + v) ^ 2)⁻¹) =
      Real.log (δ / ε) := by
  have hcongr : ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), ((u + v) ^ 2)⁻¹) =
      ∫ u in (0 : ℝ)..δ, ((max u ε)⁻¹ - δ⁻¹) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (hε.le.trans hεδ)] at hu
    exact inner_inv_sq_integral hε hεδ hu
  rw [hcongr]
  have hcont : Continuous (fun u : ℝ ↦ (max u ε)⁻¹ - δ⁻¹) :=
    ((continuous_id.max continuous_const).inv₀ fun u ↦
      (lt_of_lt_of_le hε (le_max_right u ε)).ne').sub continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 ε) (hcont.intervalIntegrable ε δ)]
  have hpart1 : ∫ u in (0 : ℝ)..ε, ((max u ε)⁻¹ - δ⁻¹) = 1 - ε / δ := by
    have heq : ∫ u in (0 : ℝ)..ε, ((max u ε)⁻¹ - δ⁻¹) = ∫ _u in (0 : ℝ)..ε, (ε⁻¹ - δ⁻¹) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hε.le] at hu; rw [max_eq_right hu.2]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hε.ne', (lt_of_lt_of_le hε hεδ).ne']; ring
  have hpart2 : ∫ u in ε..δ, ((max u ε)⁻¹ - δ⁻¹) = Real.log (δ / ε) - (1 - ε / δ) := by
    have heq : ∫ u in ε..δ, ((max u ε)⁻¹ - δ⁻¹) = ∫ u in ε..δ, (u⁻¹ - δ⁻¹) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hεδ] at hu; rw [max_eq_left hu.1]
    have hinv_int : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume ε δ := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le hεδ] at hu
      exact (continuousAt_id.inv₀ (lt_of_lt_of_le hε hu.1).ne').continuousWithinAt
    rw [heq, intervalIntegral.integral_sub hinv_int intervalIntegrable_const,
      integral_inv_of_pos hε (lt_of_lt_of_le hε hεδ),
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [(lt_of_lt_of_le hε hεδ).ne']
  rw [hpart1, hpart2]; ring

/-- Bound `≤ δ` for the `(u + v)⁻¹` integral on `{u ≥ 0, v ≥ 0, ε ≤ u + v ≤ δ}`. -/
theorem inv_sum_double_integral_le {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), (u + v)⁻¹) ≤ δ := by
  have hcongr : ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), (u + v)⁻¹) =
      ∫ u in (0 : ℝ)..δ, Real.log (δ / max u ε) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (hε.le.trans hεδ)] at hu
    exact inner_inv_integral hε hεδ hu
  rw [hcongr]
  have hcont : Continuous (fun u : ℝ ↦ Real.log (δ / max u ε)) :=
    (continuous_const.div (continuous_id.max continuous_const) fun u ↦
      (lt_of_lt_of_le hε (le_max_right u ε)).ne').log fun u ↦
      (div_pos (lt_of_lt_of_le hε hεδ) (lt_of_lt_of_le hε (le_max_right u ε))).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 ε) (hcont.intervalIntegrable ε δ)]
  have hp1 : ∫ u in (0 : ℝ)..ε, Real.log (δ / max u ε) = ε * Real.log (δ / ε) := by
    have heq : ∫ u in (0 : ℝ)..ε, Real.log (δ / max u ε) = ∫ _u in (0 : ℝ)..ε, Real.log (δ / ε) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hε.le] at hu; rw [max_eq_right hu.2]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hp2 : ∫ u in ε..δ, Real.log (δ / max u ε) = δ - ε - ε * Real.log (δ / ε) := by
    have heq : ∫ u in ε..δ, Real.log (δ / max u ε) = ∫ u in ε..δ, Real.log (δ / u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hεδ] at hu; rw [max_eq_left hu.1]
    rw [heq]
    have hderiv : ∀ u ∈ Set.uIcc ε δ,
        HasDerivAt (fun w : ℝ ↦ w * (Real.log (δ / w) + 1)) (Real.log (δ / u)) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hεδ] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε hu.1
      have hδ_pos : 0 < δ := lt_of_lt_of_le hε hεδ
      have hdiv : HasDerivAt (fun w : ℝ ↦ δ / w) (-(δ / u ^ 2)) u := by
        have h := (hasDerivAt_const u δ).div (hasDerivAt_id' u) hu_pos.ne'
        convert h using 1; ring
      have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (δ / w) + 1) (-(1 / u)) u := by
        have h := (hdiv.log (div_pos hδ_pos hu_pos).ne').add_const 1
        convert h using 1; field_simp [hδ_pos.ne', hu_pos.ne']
      have hmul := (hasDerivAt_id' u).mul hlog
      convert hmul using 1; field_simp [hu_pos.ne']; ring
    have hint_log : IntervalIntegrable (fun u : ℝ ↦ Real.log (δ / u)) volume ε δ := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le hεδ] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε hu.1
      have hδ_pos : 0 < δ := lt_of_lt_of_le hε hεδ
      exact ((continuousAt_const.div continuousAt_id hu_pos.ne').log
        (div_pos hδ_pos hu_pos).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_log,
      div_self (lt_of_lt_of_le hε hεδ).ne', Real.log_one]
    ring
  rw [hp1, hp2]; linarith

/-- Oscillatory cancellation via `x = 2 cos θ` substitution and integration by parts in `θ`. -/
private lemma abs_oscillatory_inner_integral_le {δθ : ℝ} (hδ0 : 0 < δθ) (hδpi : δθ < Real.pi / 2)
    {N : ℕ} (hN : 1 ≤ N) {y x₀ x₁ : ℝ} (hx₀₁ : x₀ ≤ x₁) (hyx₀ : y < x₀)
    (hx₀_bulk : Real.arccos (x₀ / 2) ∈ Icc δθ (Real.pi - δθ))
    (hx₁_bulk : Real.arccos (x₁ / 2) ∈ Icc δθ (Real.pi - δθ))
    (hx₀_le2 : |x₀ / 2| ≤ 1) (hx₁_le2 : |x₁ / 2| ≤ 1) (φ₀ : ℝ) :
    |∫ x in x₀..x₁, Real.cos (2 * hermiteBulkPhase N (Real.arccos (x / 2)) - φ₀) / (x - y) ^ 2| ≤
      ((2 + Real.pi) / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsinδ : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hsinδ_le1 : Real.sin δθ ≤ 1 := Real.sin_le_one δθ
  have hxy_pos : 0 < x₀ - y := sub_pos.mpr hyx₀
  set θ₀ : ℝ := Real.arccos (x₀ / 2)
  set θ₁ : ℝ := Real.arccos (x₁ / 2)
  have hθ₁₀ : θ₁ ≤ θ₀ := Real.arccos_le_arccos (by linarith)
  have hcos_θ₀ : 2 * Real.cos θ₀ = x₀ := by
    rw [Real.cos_arccos (abs_le.mp hx₀_le2).1 (abs_le.mp hx₀_le2).2]; ring
  have hcos_θ₁ : 2 * Real.cos θ₁ = x₁ := by
    rw [Real.cos_arccos (abs_le.mp hx₁_le2).1 (abs_le.mp hx₁_le2).2]; ring
  have hmem_θ : ∀ θ ∈ Set.uIcc θ₁ θ₀,
      θ ∈ Icc δθ (Real.pi - δθ) ∧ Real.sin δθ ≤ Real.sin θ ∧ x₀ ≤ 2 * Real.cos θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hθ₁₀] at hθ
    have hmem : θ ∈ Icc δθ (Real.pi - δθ) := ⟨hx₁_bulk.1.trans hθ.1, hθ.2.trans hx₀_bulk.2⟩
    have hsin_ge : Real.sin δθ ≤ Real.sin θ := by
      rcases le_total θ (Real.pi / 2) with hhalf | hhalf
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hmem.1
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hmem.2])
          (by linarith [hmem.2])
    have hcos_ge : Real.cos θ₀ ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        ⟨by linarith [hx₀_bulk.1], by linarith [hx₀_bulk.2]⟩ hθ.2
    exact ⟨hmem, hsin_ge, by linarith [hcos_θ₀]⟩
  let g : ℝ → ℝ := fun x ↦
    Real.cos (2 * hermiteBulkPhase N (Real.arccos (x / 2)) - φ₀) / (x - y) ^ 2
  have hΦ_cont : Continuous (hermiteBulkPhase N) := by
    have heq : hermiteBulkPhase N = fun t : ℝ ↦
        ((N : ℝ) / 2) * Real.sin (2 * t) - ((N : ℝ) + 1 / 2) * t + Real.pi / 4 :=
      funext fun t ↦ hermiteBulkPhase_def N t
    rw [heq]; fun_prop
  have hg_cont : ContinuousOn g (Set.uIcc x₀ x₁) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact (Real.continuous_cos.comp ((continuous_const.mul (hΦ_cont.comp
        (Real.continuous_arccos.comp (continuous_id.div_const 2)))).sub
        continuous_const)).continuousOn
    · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
    · rw [Set.uIcc_of_le hx₀₁] at hx
      exact pow_ne_zero 2 (by linarith [hx.1, hyx₀])
  have hsub : ∫ x in x₀..x₁, g x =
      ∫ θ in θ₁..θ₀,
        Real.cos (2 * hermiteBulkPhase N θ - φ₀) * (2 * Real.sin θ) / (2 * Real.cos θ - y) ^ 2 := by
    have hderiv_f : ∀ θ ∈ Set.uIcc θ₁ θ₀,
        HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t) (-(2 * Real.sin θ)) θ := fun θ _ ↦ by
      have h := (Real.hasDerivAt_cos θ).const_mul (2 : ℝ)
      convert h using 1; ring
    have hf'_cont : ContinuousOn (fun t : ℝ ↦ -(2 * Real.sin t)) (Set.uIcc θ₁ θ₀) :=
      (continuous_const.mul Real.continuous_sin).neg.continuousOn
    have hg_img : ContinuousOn g ((fun t : ℝ ↦ 2 * Real.cos t) '' Set.uIcc θ₁ θ₀) := by
      refine hg_cont.mono ?_
      rintro x ⟨θ, hθ, rfl⟩
      rw [Set.uIcc_of_le hx₀₁]
      rw [Set.uIcc_of_le hθ₁₀] at hθ
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hx₁_bulk.1], by linarith [hx₁_bulk.2]⟩
        ⟨by linarith [hx₁_bulk.1, hθ.1], by linarith [hx₀_bulk.2, hθ.2]⟩ hθ.1
      have h2 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hx₁_bulk.1, hθ.1], by linarith [hx₀_bulk.2, hθ.2]⟩
        ⟨by linarith [hx₀_bulk.1], by linarith [hx₀_bulk.2]⟩ hθ.2
      exact ⟨by linarith [hcos_θ₀], by linarith [hcos_θ₁]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv_f hf'_cont hg_img
    rw [hcos_θ₁, hcos_θ₀, intervalIntegral.integral_symm x₀ x₁] at hcomp
    dsimp only [Function.comp_def] at hcomp
    have hneg : ∫ x in x₀..x₁, g x =
        -(∫ θ in θ₁..θ₀, g (2 * Real.cos θ) * (-(2 * Real.sin θ))) := by linarith [hcomp]
    rw [hneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hm := (hmem_θ θ hθ).1
    have harc : Real.arccos (2 * Real.cos θ / 2) = θ := by
      rw [mul_div_cancel_left₀ _ two_ne_zero,
        Real.arccos_cos (by linarith [hm.1]) (by linarith [hm.2])]
    simp only [g, harc]; ring
  rw [hsub]
  let A : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ / (4 * (N : ℝ) * Real.sin θ ^ 2 + 1)
  let A' : ℝ → ℝ := fun θ ↦
    2 * Real.cos θ * (1 - 4 * (N : ℝ) * Real.sin θ ^ 2) /
      (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) ^ 2
  let B : ℝ → ℝ := fun θ ↦ ((2 * Real.cos θ - y) ^ 2)⁻¹
  let B' : ℝ → ℝ := fun θ ↦ 4 * Real.sin θ / (2 * Real.cos θ - y) ^ 3
  let w : ℝ → ℝ := fun θ ↦ -(A θ * B θ)
  let w' : ℝ → ℝ := fun θ ↦ -(A' θ * B θ + A θ * B' θ)
  let v : ℝ → ℝ := fun θ ↦ Real.sin (2 * hermiteBulkPhase N θ - φ₀)
  let v' : ℝ → ℝ := fun θ ↦
    -(4 * (N : ℝ) * Real.sin θ ^ 2 + 1) * Real.cos (2 * hermiteBulkPhase N θ - φ₀)
  have hdenA_pos : ∀ θ : ℝ, 0 < 4 * (N : ℝ) * Real.sin θ ^ 2 + 1 := fun θ ↦ by positivity
  have hA_deriv : ∀ θ : ℝ, HasDerivAt A (A' θ) θ := fun θ ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t) (2 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul 2
    have hden : HasDerivAt (fun t : ℝ ↦ 4 * (N : ℝ) * Real.sin t ^ 2 + 1)
        (8 * (N : ℝ) * Real.sin θ * Real.cos θ) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).pow 2).const_mul (4 * (N : ℝ))
      convert h1.add_const 1 using 1; ring
    have hd := hnum.div hden (hdenA_pos θ).ne'
    convert hd using 1; simp only [A']; ring
  have hB_deriv : ∀ θ ∈ Set.uIcc θ₁ θ₀, HasDerivAt B (B' θ) θ := fun θ hθ ↦ by
    have hpos : 0 < 2 * Real.cos θ - y := by linarith [(hmem_θ θ hθ).2.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.cos t - y) ^ 2)
        (-(4 * Real.sin θ * (2 * Real.cos θ - y))) θ := by
      have h0 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t - y) (-(2 * Real.sin θ)) θ := by
        have := ((Real.hasDerivAt_cos θ).const_mul (2 : ℝ)).sub_const y
        convert this using 1; ring
      convert h0.pow 2 using 1; ring
    have hd := h1.inv (pow_ne_zero 2 hpos.ne')
    convert hd using 1; simp only [B']; field_simp [hpos.ne']
  have hw_deriv : ∀ θ ∈ Set.uIcc θ₁ θ₀, HasDerivAt w (w' θ) θ := fun θ hθ ↦
    ((hA_deriv θ).mul (hB_deriv θ hθ)).neg
  have hv_deriv : ∀ θ : ℝ, HasDerivAt v (v' θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * hermiteBulkPhase N t - φ₀)
        (-(4 * (N : ℝ) * Real.sin θ ^ 2 + 1)) θ := by
      have h := ((hasDerivAt_hermiteBulkPhase N θ).const_mul 2).sub_const φ₀
      convert h using 1; ring
    have h2 := h1.sin
    have hv'eq : Real.cos (2 * hermiteBulkPhase N θ - φ₀) * (-(4 * (N : ℝ) * Real.sin θ ^ 2 + 1)) =
        v' θ := by simp only [v']; ring
    rwa [hv'eq] at h2
  have hwv'_eq : ∀ θ ∈ Set.uIcc θ₁ θ₀,
      w θ * v' θ =
        Real.cos (2 * hermiteBulkPhase N θ - φ₀) * (2 * Real.sin θ) / (2 * Real.cos θ - y) ^ 2 :=
    fun θ _ ↦ by simp only [w, A, B, v']; field_simp [(hdenA_pos θ).ne']
  have hw'_int : IntervalIntegrable w' volume θ₁ θ₀ := by
    refine ContinuousOn.intervalIntegrable fun θ hθ ↦ ?_
    have hpos : 0 < 2 * Real.cos θ - y := by linarith [(hmem_θ θ hθ).2.2]
    have hA_c : ContinuousAt A θ := (hA_deriv θ).continuousAt
    have hA'_c : ContinuousAt A' θ := by
      have hden_c : ContinuousAt (fun t : ℝ ↦ (4 * (N : ℝ) * Real.sin t ^ 2 + 1) ^ 2) θ := by
        fun_prop
      have hnum_c : ContinuousAt (fun t : ℝ ↦
          2 * Real.cos t * (1 - 4 * (N : ℝ) * Real.sin t ^ 2)) θ := by fun_prop
      exact hnum_c.div hden_c (pow_ne_zero 2 (hdenA_pos θ).ne')
    have hB_c : ContinuousAt B θ := (hB_deriv θ hθ).continuousAt
    have hB'_c : ContinuousAt B' θ := by
      have hnum_c : ContinuousAt (fun t : ℝ ↦ 4 * Real.sin t) θ := by fun_prop
      have hden_c : ContinuousAt (fun t : ℝ ↦ (2 * Real.cos t - y) ^ 3) θ := by fun_prop
      exact hnum_c.div hden_c (pow_ne_zero 3 hpos.ne')
    exact ((hA'_c.mul hB_c).add (hA_c.mul hB'_c)).neg.continuousWithinAt
  have hv'_int : IntervalIntegrable v' volume θ₁ θ₀ := by
    have hv'_cont : Continuous v' := by simp only [v']; fun_prop
    exact hv'_cont.intervalIntegrable _ _
  have hibp : ∫ θ in θ₁..θ₀, w θ * v' θ =
      w θ₀ * v θ₀ - w θ₁ * v θ₁ - ∫ θ in θ₁..θ₀, w' θ * v θ := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub hw_deriv (fun θ _ ↦ hv_deriv θ)
      hw'_int hv'_int
    have hadd := intervalIntegral.integral_add
      (hw'_int.mul_continuousOn fun θ _ ↦ (hv_deriv θ).continuousAt.continuousWithinAt)
      (hv'_int.continuousOn_mul fun θ hθ ↦ (hw_deriv θ hθ).continuousAt.continuousWithinAt)
    linarith [h, hadd]
  have hcongr_wv' : (∫ θ in θ₁..θ₀,
      Real.cos (2 * hermiteBulkPhase N θ - φ₀) * (2 * Real.sin θ) / (2 * Real.cos θ - y) ^ 2) =
      ∫ θ in θ₁..θ₀, w θ * v' θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ (hwv'_eq θ hθ).symm
  rw [hcongr_wv', hibp]
  have hA_bd : ∀ θ ∈ Set.uIcc θ₁ θ₀, |A θ| ≤ 1 / (2 * (N : ℝ) * Real.sin δθ) := fun θ hθ ↦ by
    have hsin_ge := (hmem_θ θ hθ).2.1
    have hsin_p : 0 < Real.sin θ := lt_of_lt_of_le hsinδ hsin_ge
    simp only [A]
    rw [abs_of_pos (div_pos (by positivity) (hdenA_pos θ))]
    calc 2 * Real.sin θ / (4 * (N : ℝ) * Real.sin θ ^ 2 + 1)
        ≤ 2 * Real.sin θ / (4 * (N : ℝ) * Real.sin θ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 1 / (2 * (N : ℝ) * Real.sin θ) := by field_simp [hNpos.ne', hsin_p.ne']; ring
      _ ≤ 1 / (2 * (N : ℝ) * Real.sin δθ) := by gcongr
  have hA'_bd : ∀ θ ∈ Set.uIcc θ₁ θ₀, |A' θ| ≤ 1 / (2 * (N : ℝ) * Real.sin δθ ^ 2) := fun θ hθ ↦ by
    have hsin_ge := (hmem_θ θ hθ).2.1
    simp only [A']
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos (hdenA_pos θ) 2)]
    have h1 : |1 - 4 * (N : ℝ) * Real.sin θ ^ 2| ≤ 4 * (N : ℝ) * Real.sin θ ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sin θ)]
    have hnum : 2 * |Real.cos θ| * |1 - 4 * (N : ℝ) * Real.sin θ ^ 2| ≤
        2 * (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) := by
      calc _ ≤ 2 * 1 * (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity))
              h1 (abs_nonneg _) (by positivity)
        _ = 2 * (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) := by ring
    have hsq_le : Real.sin δθ ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
    calc _ ≤ 2 * (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) / (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 / (4 * (N : ℝ) * Real.sin θ ^ 2 + 1) := by field_simp [(hdenA_pos θ).ne']
      _ ≤ 2 / (4 * (N : ℝ) * Real.sin δθ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 1 / (2 * (N : ℝ) * Real.sin δθ ^ 2) := by ring
  have hB_bd : ∀ θ ∈ Set.uIcc θ₁ θ₀, 0 ≤ B θ ∧ B θ ≤ ((x₀ - y) ^ 2)⁻¹ := fun θ hθ ↦ by
    have hx_ge := (hmem_θ θ hθ).2.2
    refine ⟨by positivity, ?_⟩
    simp only [B]
    exact inv_anti₀ (pow_pos hxy_pos 2) (by nlinarith)
  have hB'_nn : ∀ θ ∈ Set.uIcc θ₁ θ₀, 0 ≤ B' θ := fun θ hθ ↦ by
    have hsin_p : 0 < Real.sin θ := lt_of_lt_of_le hsinδ (hmem_θ θ hθ).2.1
    have hpos : 0 < 2 * Real.cos θ - y := by linarith [(hmem_θ θ hθ).2.2]
    simp only [B']; positivity
  have hbd_end : ∀ θ ∈ Set.uIcc θ₁ θ₀,
      |w θ * v θ| ≤ 1 / (2 * (N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) := fun θ hθ ↦ by
    simp only [w, abs_mul, abs_neg]
    have hB0 := hB_bd θ hθ
    rw [abs_of_nonneg hB0.1]
    calc |A θ| * B θ * |v θ|
        ≤ (1 / (2 * (N : ℝ) * Real.sin δθ)) * ((x₀ - y) ^ 2)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul (hA_bd θ hθ) hB0.2 hB0.1 (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) := by
          field_simp [hNpos.ne', hsinδ.ne', hxy_pos.ne']
  have hbd_tot : |w θ₀ * v θ₀ - w θ₁ * v θ₁| ≤ 1 / ((N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) := by
    calc _ ≤ |w θ₀ * v θ₀| + |w θ₁ * v θ₁| := abs_sub _ _
      _ ≤ 1 / (2 * (N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) +
            1 / (2 * (N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) :=
          add_le_add (hbd_end θ₀ Set.right_mem_uIcc) (hbd_end θ₁ Set.left_mem_uIcc)
      _ = 1 / ((N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) := by
          field_simp [hNpos.ne', hsinδ.ne', hxy_pos.ne']; ring
  set c₁ : ℝ := 1 / (2 * (N : ℝ) * Real.sin δθ ^ 2 * (x₀ - y) ^ 2)
  set c₂ : ℝ := 1 / (2 * (N : ℝ) * Real.sin δθ)
  have hint_pt : ∀ θ ∈ Set.uIcc θ₁ θ₀, |w' θ * v θ| ≤ c₁ + c₂ * B' θ := fun θ hθ ↦ by
    rw [abs_mul]
    have hv1 : |v θ| ≤ 1 := Real.abs_sin_le_one _
    have hw'_le : |w' θ| ≤ c₁ + c₂ * B' θ := by
      simp only [w', abs_neg]
      have hB0 := hB_bd θ hθ
      have ht1 : |A' θ * B θ| ≤ c₁ := by
        rw [abs_mul, abs_of_nonneg hB0.1]
        calc |A' θ| * B θ ≤ (1 / (2 * (N : ℝ) * Real.sin δθ ^ 2)) * ((x₀ - y) ^ 2)⁻¹ :=
              mul_le_mul (hA'_bd θ hθ) hB0.2 hB0.1 (by positivity)
          _ = c₁ := by simp only [c₁]; field_simp [hNpos.ne', hsinδ.ne', hxy_pos.ne']
      have ht2 : |A θ * B' θ| ≤ c₂ * B' θ := by
        rw [abs_mul, abs_of_nonneg (hB'_nn θ hθ)]
        exact mul_le_mul_of_nonneg_right (hA_bd θ hθ) (hB'_nn θ hθ)
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    exact (mul_le_of_le_one_right (abs_nonneg _) hv1).trans hw'_le
  have hB'_int : IntervalIntegrable B' volume θ₁ θ₀ := by
    refine ContinuousOn.intervalIntegrable fun θ hθ ↦ ?_
    have hpos : 0 < 2 * Real.cos θ - y := by linarith [(hmem_θ θ hθ).2.2]
    have hnum_c : ContinuousAt (fun t : ℝ ↦ 4 * Real.sin t) θ := by fun_prop
    have hden_c : ContinuousAt (fun t : ℝ ↦ (2 * Real.cos t - y) ^ 3) θ := by fun_prop
    exact (hnum_c.div hden_c (pow_ne_zero 3 hpos.ne')).continuousWithinAt
  have hB'_eval : ∫ θ in θ₁..θ₀, B' θ ≤ ((x₀ - y) ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_int]
    have hBθ₀ : B θ₀ = ((x₀ - y) ^ 2)⁻¹ := by simp only [B, hcos_θ₀]
    have hBθ₁_nn : 0 ≤ B θ₁ := (hB_bd θ₁ Set.left_mem_uIcc).1
    linarith
  have hint_bd : |∫ θ in θ₁..θ₀, w' θ * v θ| ≤ Real.pi * c₁ + c₂ * ((x₀ - y) ^ 2)⁻¹ := by
    have h1 : |∫ θ in θ₁..θ₀, w' θ * v θ| ≤ ∫ θ in θ₁..θ₀, (c₁ + c₂ * B' θ) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := θ₁) (b := θ₀) hθ₁₀
        (g := fun θ ↦ c₁ + c₂ * B' θ)
        (ae_of_all _ fun θ hθ ↦ by
          rw [Real.norm_eq_abs]
          exact hint_pt θ (Set.uIcc_of_le hθ₁₀ ▸ ⟨hθ.1.le, hθ.2⟩))
        (intervalIntegrable_const.add (hB'_int.const_mul c₂))
      rwa [Real.norm_eq_abs] at hnorm
    rw [intervalIntegral.integral_add intervalIntegrable_const (hB'_int.const_mul c₂),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
    have hθ_len : θ₀ - θ₁ ≤ Real.pi := by linarith [hx₀_bulk.2, hx₁_bulk.1, hδ0]
    have hc1_nn : 0 ≤ c₁ := by positivity
    have hc2_nn : 0 ≤ c₂ := by positivity
    calc _ ≤ (θ₀ - θ₁) * c₁ + c₂ * ∫ θ in θ₁..θ₀, B' θ := h1
      _ ≤ Real.pi * c₁ + c₂ * ((x₀ - y) ^ 2)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right hθ_len hc1_nn)
            (mul_le_mul_of_nonneg_left hB'_eval hc2_nn)
  have hsin_inv : 1 / Real.sin δθ ≤ 1 / Real.sin δθ ^ 2 := by
    rw [sq]; refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_; nlinarith
  calc _ ≤ |w θ₀ * v θ₀ - w θ₁ * v θ₁| + |∫ θ in θ₁..θ₀, w' θ * v θ| := abs_sub _ _
    _ ≤ 1 / ((N : ℝ) * Real.sin δθ * (x₀ - y) ^ 2) + (Real.pi * c₁ + c₂ * ((x₀ - y) ^ 2)⁻¹) :=
        add_le_add hbd_tot hint_bd
    _ = (3 / 2) * (1 / Real.sin δθ) / ((N : ℝ) * (x₀ - y) ^ 2) +
          (Real.pi / 2) * (1 / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) := by
        simp only [c₁, c₂]; field_simp [hNpos.ne', hsinδ.ne', hxy_pos.ne']; ring
    _ ≤ (3 / 2) * (1 / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) +
          (Real.pi / 2) * (1 / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) := by gcongr
    _ = ((3 / 2 + Real.pi / 2) / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) := by ring
    _ ≤ ((2 + Real.pi) / Real.sin δθ ^ 2) / ((N : ℝ) * (x₀ - y) ^ 2) := by
        have hnum : (3 : ℝ) / 2 + Real.pi / 2 ≤ 2 + Real.pi := by linarith [Real.pi_pos]
        gcongr

/-- Uniform `O(1)` bound on the 2D oscillatory integral over `{u ≥ 0, v ≥ 0, 1/N ≤ u + v ≤ δ₀}`. -/
theorem abs_oscillatory_double_integral_le {δ₀ δθ : ℝ} (hδ0 : 0 < δ₀)
    (hδθ0 : 0 < δθ) (hδθpi : δθ < Real.pi / 2)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (hbulk : ∀ z ∈ Icc (t - δ₀) (t + δ₀),
      |z / 2| ≤ 1 ∧ Real.arccos (z / 2) ∈ Icc δθ (Real.pi - δθ))
    (hNδ : (1 : ℝ) / (N : ℝ) ≤ δ₀) :
    |∫ v in (0 : ℝ)..δ₀,
        (∫ u in (max (0 : ℝ) (1 / (N : ℝ) - v))..(δ₀ - v),
          Real.cos (2 * (hermiteBulkPhase N (Real.arccos ((t + u) / 2)) -
            hermiteBulkPhase N (Real.arccos ((t - v) / 2)))) / (u + v) ^ 2)| ≤
      2 * ((2 + Real.pi) / Real.sin δθ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set ε : ℝ := 1 / (N : ℝ)
  have hε_pos : 0 < ε := by positivity
  set Kosc : ℝ := (2 + Real.pi) / Real.sin δθ ^ 2
  have hKosc_pos : 0 < Kosc := by
    have : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hδθ0 (by linarith)
    positivity
  have hinner_bd : ∀ v ∈ Icc (0 : ℝ) δ₀,
      |∫ u in (max (0 : ℝ) (ε - v))..(δ₀ - v),
          Real.cos (2 * (hermiteBulkPhase N (Real.arccos ((t + u) / 2)) -
            hermiteBulkPhase N (Real.arccos ((t - v) / 2)))) / (u + v) ^ 2| ≤
        Kosc / ((N : ℝ) * (max v ε) ^ 2) := fun v hv ↦ by
    set a := max (0 : ℝ) (ε - v)
    set b := δ₀ - v
    have hab : a ≤ b := max_le (by linarith [hv.2]) (by linarith)
    have hshift :
        (∫ u in a..b,
          Real.cos (2 * (hermiteBulkPhase N (Real.arccos ((t + u) / 2)) -
            hermiteBulkPhase N (Real.arccos ((t - v) / 2)))) / (u + v) ^ 2) =
        ∫ x in (t + a)..(t + b),
          Real.cos (2 * hermiteBulkPhase N (Real.arccos (x / 2)) -
            2 * hermiteBulkPhase N (Real.arccos ((t - v) / 2))) / (x - (t - v)) ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_left
        (fun x : ℝ ↦ Real.cos (2 * hermiteBulkPhase N (Real.arccos (x / 2)) -
          2 * hermiteBulkPhase N (Real.arccos ((t - v) / 2))) / (x - (t - v)) ^ 2) t
        (a := a) (b := b)
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 2 <;> ring
    rw [hshift]
    have hx₀_mem : t + a ∈ Icc (t - δ₀) (t + δ₀) :=
      ⟨by simp only [a]; linarith [le_max_left (0 : ℝ) (ε - v)],
        by simp only [a]; linarith [hab, hv.1]⟩
    have hx₁_mem : t + b ∈ Icc (t - δ₀) (t + δ₀) :=
      ⟨by simp only [b]; linarith [hv.2], by simp only [b]; linarith [hv.1]⟩
    have hva_eq : (t + a) - (t - v) = max v ε := by
      simp only [a]
      rcases le_total v ε with h | h
      · rw [max_eq_right (by linarith), max_eq_right h]; ring
      · rw [max_eq_left (by linarith), max_eq_left h]; ring
    have hyx₀ : t - v < t + a := by
      have hpos : 0 < max v ε := lt_of_lt_of_le hε_pos (le_max_right v ε)
      linarith [hva_eq]
    have hosc := abs_oscillatory_inner_integral_le hδθ0 hδθpi hN (by linarith : t + a ≤ t + b) hyx₀
      (hbulk (t + a) hx₀_mem).2 (hbulk (t + b) hx₁_mem).2
      (hbulk (t + a) hx₀_mem).1 (hbulk (t + b) hx₁_mem).1
      (2 * hermiteBulkPhase N (Real.arccos ((t - v) / 2)))
    rwa [hva_eq] at hosc
  have hdom_int :
      IntervalIntegrable (fun v : ℝ ↦ Kosc / ((N : ℝ) * (max v ε) ^ 2)) volume 0 δ₀ := by
    refine ContinuousOn.intervalIntegrable fun v _ ↦ ?_
    have hpos : 0 < (N : ℝ) * (max v ε) ^ 2 := by
      have : 0 < max v ε := lt_of_lt_of_le hε_pos (le_max_right v ε)
      positivity
    exact (continuousAt_const.div (continuousAt_const.mul
      ((continuous_id.max continuous_const).pow 2).continuousAt) hpos.ne').continuousWithinAt
  have h1 : |∫ v in (0 : ℝ)..δ₀,
      (∫ u in (max (0 : ℝ) (ε - v))..(δ₀ - v),
        Real.cos (2 * (hermiteBulkPhase N (Real.arccos ((t + u) / 2)) -
          hermiteBulkPhase N (Real.arccos ((t - v) / 2)))) / (u + v) ^ 2)| ≤
      ∫ v in (0 : ℝ)..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hδ0.le
      (ae_of_all _ fun v hv ↦ by rw [Real.norm_eq_abs]; exact hinner_bd v ⟨hv.1.le, hv.2⟩)
      hdom_int
    rwa [Real.norm_eq_abs] at hnorm
  have hdom_eval : ∫ v in (0 : ℝ)..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) ≤ 2 * Kosc := by
    have hsplit : ∫ v in (0 : ℝ)..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) =
        (∫ v in (0 : ℝ)..ε, Kosc / ((N : ℝ) * (max v ε) ^ 2)) +
          ∫ v in ε..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hdom_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.uIcc_of_le hδ0.le ▸ ⟨hε_pos.le, hNδ⟩)))
        (hdom_int.mono_set (Set.uIcc_subset_uIcc
          (Set.uIcc_of_le hδ0.le ▸ ⟨hε_pos.le, hNδ⟩) Set.right_mem_uIcc))).symm
    rw [hsplit]
    have hp1 : ∫ v in (0 : ℝ)..ε, Kosc / ((N : ℝ) * (max v ε) ^ 2) = Kosc := by
      have heq : ∫ v in (0 : ℝ)..ε, Kosc / ((N : ℝ) * (max v ε) ^ 2) =
          ∫ _v in (0 : ℝ)..ε, Kosc / ((N : ℝ) * ε ^ 2) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Set.uIcc_of_le hε_pos.le] at hv; rw [max_eq_right hv.2]
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      simp only [ε]; field_simp [hNpos.ne']
    have hp2 : ∫ v in ε..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) ≤ Kosc := by
      have heq : ∫ v in ε..δ₀, Kosc / ((N : ℝ) * (max v ε) ^ 2) =
          ∫ v in ε..δ₀, (Kosc / (N : ℝ)) * (v ^ 2)⁻¹ :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Set.uIcc_of_le hNδ] at hv; rw [max_eq_left hv.1]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hderiv : ∀ v ∈ Set.uIcc ε δ₀, HasDerivAt (fun w : ℝ ↦ -w⁻¹) ((v ^ 2)⁻¹) v :=
        fun v hv ↦ by
          rw [Set.uIcc_of_le hNδ] at hv
          have hv_pos : 0 < v := lt_of_lt_of_le hε_pos hv.1
          have h := (hasDerivAt_id' v).inv hv_pos.ne' |>.neg
          convert h using 1; field_simp [hv_pos.ne']
      have hint_v2 : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume ε δ₀ := by
        refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
        rw [Set.uIcc_of_le hNδ] at hv
        have hv_pos : 0 < v := lt_of_lt_of_le hε_pos hv.1
        exact ((continuous_id.pow 2).continuousAt.inv₀
          (pow_ne_zero 2 hv_pos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v2]
      have hval : (Kosc / (N : ℝ)) * (-δ₀⁻¹ - -ε⁻¹) = Kosc * (1 - 1 / ((N : ℝ) * δ₀)) := by
        simp only [ε]; field_simp [hNpos.ne', hδ0.ne']; ring
      rw [hval]
      have : 0 ≤ 1 / ((N : ℝ) * δ₀) := by positivity
      nlinarith
    linarith
  exact h1.trans hdom_eval

/-- Fubini swap and outer `IntervalIntegrable` on the mesoscopic triangle
`{u ≥ 0, v ≥ 0, ε ≤ u + v ≤ δ}`. -/
theorem mesoscopic_fubini_swap {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    {f : ℝ → ℝ → ℝ} (hf_cont : ContinuousOn (Function.uncurry f)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc 0 δ ∧ ε ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ δ}) :
    IntervalIntegrable (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ - u), f u v) volume 0 δ ∧
    ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), f u v) =
      ∫ v in (0 : ℝ)..δ, (∫ u in (max (0 : ℝ) (ε - v))..(δ - v), f u v) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ε ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ δ}
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := δ)).prod (isCompact_Icc (a := (0 : ℝ)) (b := δ)))
      ((isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const))))
      (fun ⟨u, v⟩ ⟨hu, hv, _, huv⟩ ↦ ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩)
  have hS_meas : MeasurableSet S := hS_compact.isClosed.measurableSet
  have hf_int : IntegrableOn (Function.uncurry f) S (volume.prod volume) :=
    (hf_cont.mono fun ⟨u, v⟩ ⟨hu, hv, h1, h2⟩ ↦
      ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩, h1, h2⟩).integrableOn_compact hS_compact
  let g : ℝ × ℝ → ℝ := S.indicator (Function.uncurry f)
  have hg_int : Integrable g (volume.prod volume) :=
    (integrable_indicator_iff hS_meas).mpr hf_int
  have hslice_u : ∀ u ∈ Icc (0 : ℝ) δ,
      (∫ v : ℝ, g (u, v)) = ∫ v in (max (0 : ℝ) (ε - u))..(δ - u), f u v := fun u hu ↦ by
    rw [intervalIntegral.integral_of_le (max_le (by linarith [hu.2]) (by linarith)),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ Icc (max (0 : ℝ) (ε - u)) (δ - u)
    · have hmem : (u, v) ∈ S :=
        ⟨hu.1, (le_max_left _ _).trans hv.1, by linarith [le_max_right (0 : ℝ) (ε - u), hv.1],
          by linarith [hv.2]⟩
      simp [g, hmem, hv]
    · have hnot : (u, v) ∉ S := fun ⟨_, hv0, hlo, hhi⟩ ↦
        hv ⟨max_le hv0 (by linarith), by linarith⟩
      simp [g, hnot, hv]
  have hint_u : IntervalIntegrable
      (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ - u), f u v) volume 0 δ := by
    refine (hg_int.integral_prod_left.intervalIntegrable (a := (0 : ℝ)) (b := δ)).congr
      fun u hu ↦ ?_
    rw [Set.uIoc_of_le (hε.le.trans hεδ)] at hu
    exact hslice_u u ⟨hu.1.le, hu.2⟩
  have h1 : ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) =
      ∫ u in (0 : ℝ)..δ, (∫ v in (max (0 : ℝ) (ε - u))..(δ - u), f u v) := by
    rw [integral_prod g hg_int, intervalIntegral.integral_of_le (hε.le.trans hεδ),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Icc (0 : ℝ) δ
    · rw [Set.indicator_of_mem hu]; exact hslice_u u hu
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ v : ℝ, g (u, v) = 0 := fun v ↦ by
        have hnot : (u, v) ∉ S := fun ⟨hu0, hv0, _, hhi⟩ ↦ hu ⟨hu0, by linarith⟩
        simp [g, hnot]
      dsimp only; simp [hzero]
  have h2 : ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) =
      ∫ v in (0 : ℝ)..δ, (∫ u in (max (0 : ℝ) (ε - v))..(δ - v), f u v) := by
    rw [integral_prod_symm g hg_int, intervalIntegral.integral_of_le (hε.le.trans hεδ),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ Icc (0 : ℝ) δ
    · rw [Set.indicator_of_mem hv]; dsimp only
      rw [intervalIntegral.integral_of_le (max_le (by linarith [hv.2]) (by linarith)),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Icc (max (0 : ℝ) (ε - v)) (δ - v)
      · have hmem : (u, v) ∈ S :=
          ⟨(le_max_left _ _).trans hu.1, hv.1, by linarith [le_max_right (0 : ℝ) (ε - v), hu.1],
            by linarith [hu.2]⟩
        simp [g, hmem, hu]
      · have hnot : (u, v) ∉ S := fun ⟨hu0, _, hlo, hhi⟩ ↦
          hu ⟨max_le hu0 (by linarith), by linarith⟩
        simp [g, hnot, hu]
    · rw [Set.indicator_of_notMem hv]
      have hzero : ∀ u : ℝ, g (u, v) = 0 := fun u ↦ by
        have hnot : (u, v) ∉ S := fun ⟨hu0, hv0, _, hhi⟩ ↦ hv ⟨hv0, by linarith⟩
        simp [g, hnot]
      dsimp only; simp [hzero]
  exact ⟨hint_u, h1.symm.trans h2⟩

end ProbabilityTheory

end
