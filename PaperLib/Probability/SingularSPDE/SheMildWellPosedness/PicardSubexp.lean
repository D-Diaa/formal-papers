/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Bdg
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.SlabBdg
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Picard Iteration and Sub-Exponential `L^{2p}` Existence for the Whole-Line Mild SHE

Constructs global continuous-path solutions on `[0, T] × ℝ` to the whole-line 1D multiplicative
stochastic heat equation (SHE)
$\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z + \lambda Z\,\xi$ with continuous
sub-exponential initial datum $z_0 \in C(\mathbb{R})$ (`HasSubexpGrowth z₀`) via Picard iteration,
the Walsh BDG/Minkowski $L^{2p}$ inequalities, Beta–Gamma Volterra contraction, and
Borel-measurable Kolmogorov continuity patching.

## Main declarations

* `ProbabilityTheory.SheCore.isWholeLineMildSheSolution_zero_coupling_caloric`: proved in Lean with
  standard axioms, caloric base case for arbitrary continuous sub-exponential initial data at
  $\lambda = 0$.
* `ProbabilityTheory.SheCore.exists_isWholeLineMildSheSolution`:
  existence of a mild Itô–Walsh solution on any `IsLineWalshIntegralFor μ ℱ T W J` together with
  uniform-in-time sub-exponential $L^{2p}(\mu)$ moment bounds for all $p \ge 1$.
* `ProbabilityTheory.SheCore.exists_canonical_isWholeLineMildSheSolution`:
  universe-polymorphic canonical existence of a causal space-time white noise, Walsh integral,
  and whole-line mild SHE solution.
* `ProbabilityTheory.SheCore.exists_canonical_isWholeLineMildSheSolution_nontrivial`: proved under
  standard Lean axioms, nontrivial witness on a `[Nontrivial]` probability space at $\lambda = 1$,
  $z_0(x) = e^x$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Picard Iteration Construction and Convergence in All `L^{2p}` Spaces -/

section PicardIteration

private lemma integral_Ioc_inv_sqrt_mul_const {t B : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * B = 2 * Real.sqrt t * B := by
  rw [integral_mul_const, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self,
    sub_zero, integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

private lemma intervalIntegrable_inv_sqrt_mul_const {r B : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ (r - s) ^ (-(1 / 2 : ℝ)) * B) (Ioc 0 r) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine IntervalIntegrable.mul_const ?_ B
  simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
    (r := -(1 / 2 : ℝ)) (by norm_num) (a := r - r) (b := r - 0)).symm.comp_sub_left r

private noncomputable def picardKp (α lam T κ : ℝ) (p : ℕ) : ℝ :=
  walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
    Real.exp (α * (2 * κ) ^ 2 * T / 4)

private noncomputable def picardM0 (α T C₀ κ : ℝ) : ℝ :=
  2 * C₀ * Real.exp (α * κ ^ 2 * T / 2)

private noncomputable def picardTerm (α lam T C₀ κ : ℝ) (p n : ℕ) : ℝ :=
  Real.sqrt (picardKp α lam T κ p * picardM0 α T C₀ κ ^ 2 * (2 * Real.sqrt T)) *
    (Real.sqrt (picardKp α lam T κ p * Real.sqrt Real.pi * Real.sqrt T) ^ n /
      Real.sqrt (Real.Gamma (1 + (n : ℝ) / 2)))

private lemma picardKp_nonneg {α : ℝ} (hα : 0 ≤ α) (lam T κ : ℝ) (p : ℕ) :
    0 ≤ picardKp α lam T κ p := by
  have hwb : 0 ≤ walshBdgConst p ^ (1 / (p : ℝ)) := Real.rpow_nonneg (walshBdgConst_pos p).le _
  have hpi : 0 ≤ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  unfold picardKp; positivity

private lemma picardM0_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (α T κ : ℝ) :
    0 ≤ picardM0 α T C₀ κ := by
  unfold picardM0; positivity

private lemma picardTerm_nonneg (α lam T C₀ κ : ℝ) (p n : ℕ) :
    0 ≤ picardTerm α lam T C₀ κ p n := by
  unfold picardTerm; positivity

private lemma summable_picardTerm (α lam T C₀ κ : ℝ) (p : ℕ) :
    Summable (picardTerm α lam T C₀ κ p) :=
  (summable_pow_div_sqrt_gamma_one_add_half _ (Real.sqrt_nonneg _)).mul_left _

private lemma tendsto_tsum_picardTerm_tail (α lam T C₀ κ : ℝ) (p k₀ : ℕ) :
    Tendsto (fun n ↦ ∑' k, picardTerm α lam T C₀ κ p (n + k₀ + k)) atTop (𝓝 0) := by
  have heq : ∀ n, ∑' k, picardTerm α lam T C₀ κ p (n + k₀ + k) =
      (∑' k, picardTerm α lam T C₀ κ p k) -
        ∑ k ∈ Finset.range (n + k₀), picardTerm α lam T C₀ κ p k := fun n ↦ by
    have hs := (summable_picardTerm α lam T C₀ κ p).sum_add_tsum_nat_add (n + k₀)
    have hadd : (fun k ↦ picardTerm α lam T C₀ κ p (n + k₀ + k)) =
        fun k ↦ picardTerm α lam T C₀ κ p (k + (n + k₀)) := by
      ext k; rw [add_comm (n + k₀) k]
    rw [hadd]; linarith
  simp_rw [heq]
  rw [← sub_self (∑' k, picardTerm α lam T C₀ κ p k)]
  exact tendsto_const_nhds.sub
    ((summable_picardTerm α lam T C₀ κ p).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat k₀))

private lemma exists_lp_limit_of_summable_diff {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u : ℕ → E) {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hdiff : ∀ n, ‖u (n + 1) - u n‖ ≤ a n) :
    ∃ u_lim : E, Tendsto u atTop (𝓝 u_lim) ∧
      (∀ n, ‖u_lim - u n‖ ≤ ∑' k, a (n + k)) ∧
      (∀ n, ‖u n‖ ≤ ‖u 0‖ + ∑' k, a k) := by
  have hsum_diff : Summable (fun n ↦ u (n + 1) - u n) :=
    Summable.of_norm_bounded ha_sum hdiff
  let u_lim : E := u 0 + ∑' n, (u (n + 1) - u n)
  have htel : ∀ M N : ℕ, u (N + M) - u N = ∑ k ∈ Finset.range M, (u (N + k + 1) - u (N + k)) := by
    intro M N; induction M with
    | zero => simp
    | succ M ih =>
      rw [show N + (M + 1) = N + M + 1 by omega, Finset.sum_range_succ, ← ih]; abel
  have htel0 : ∀ N : ℕ, u N = u 0 + ∑ n ∈ Finset.range N, (u (n + 1) - u n) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel
  have htend : Tendsto u atTop (𝓝 u_lim) := by
    have hu : u = fun N ↦ u 0 + ∑ n ∈ Finset.range N, (u (n + 1) - u n) := funext htel0
    rw [hu]
    exact tendsto_const_nhds.add hsum_diff.hasSum.tendsto_sum_nat
  refine ⟨u_lim, htend, fun N ↦ ?_, fun N ↦ ?_⟩
  · have hM : ∀ M : ℕ, ‖u (M + N) - u N‖ ≤ ∑' k, a (N + k) := fun M ↦ by
      rw [add_comm M N, htel M N]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hdiff (N + k)).trans
        ((ha_sum.comp_injective (add_right_injective N)).sum_le_tsum _ fun k _ ↦ ha_nn _))
    exact le_of_tendsto ((htend.comp (tendsto_add_atTop_nat N)).sub_const (u N)).norm
      (Eventually.of_forall hM)
  · calc ‖u N‖ ≤ ‖u 0‖ + ‖∑ n ∈ Finset.range N, (u (n + 1) - u n)‖ := by
          rw [htel0]; exact norm_add_le _ _
      _ ≤ ‖u 0‖ + ∑ n ∈ Finset.range N, a n :=
          add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hdiff n)) _
      _ ≤ ‖u 0‖ + ∑' k, a k :=
          add_le_add_right (ha_sum.sum_le_tsum _ fun k _ ↦ ha_nn k) _

private def PicardInv {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (z₀ : C(ℝ, ℝ)) (A : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
  Measurable Z ∧
  (∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y) ∧
  (∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (ω : Ω) (x : ℝ), Z ω ⟨0, h0⟩ x = z₀ x) ∧
  (∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z ω t x) 12 μ) ∧
  (∃ B ≥ (0 : ℝ), ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
    lpSqNorm μ 6 (fun ω ↦ Z ω s y) ≤ B * Real.exp (A * |y|))

private def PicardConv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T α lam C₀ κ : ℝ)
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (X_lim : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
    MemLp (X_lim t.1 x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    (∀ n, lpSqNorm μ p (fun ω ↦ Z_seq n ω t x) ≤
      (picardM0 α T C₀ κ + ∑' k, picardTerm α lam T C₀ κ p k) ^ 2 * Real.exp ((2 * κ) * |x|)) ∧
    lpSqNorm μ p (X_lim t.1 x) ≤
      (picardM0 α T C₀ κ + ∑' k, picardTerm α lam T C₀ κ p k) ^ 2 * Real.exp ((2 * κ) * |x|) ∧
    ∀ n, lpSqNorm μ p (fun ω ↦ Z_seq n ω t x - X_lim t.1 x ω) ≤
      (∑' k, picardTerm α lam T C₀ κ p (n + k)) ^ 2 * Real.exp ((2 * κ) * |x|)

private lemma exists_picard_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (hZ : PicardInv μ ℱ T z₀ (2 * κ) Z) :
    ∃ Z' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      PicardInv μ ℱ T z₀ (2 * κ) Z' ∧
      ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        (fun ω ↦ Z' ω t x) =ᵐ[μ] fun ω ↦
          caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam Z t x) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ with ⟨hZm, hZad, _, hZ12, B, hB, hZ_bd⟩
  have hA : 0 ≤ 2 * κ := by positivity
  have hZgr : HasExpGrowthBound μ T Z := by
    refine ⟨B, hB, 2 * κ, hA, fun s y ↦ ⟨(hZ12 s y).mono_exponent (by norm_num), ?_⟩⟩
    rw [← lpSqNorm_one μ (fun ω ↦ Z ω s y)]
    exact (lpSqNorm_mono_exp (by norm_num) (by norm_num) (hZ12 s y)).trans (hZ_bd s y)
  have hH_pred := isPredictable_mildIntegrand hJ hα lam hZm hZad hZgr
  let N : ℝ → ℝ → Ω → ℝ := fun t x ω ↦
    if ht : t ∈ Icc (0 : ℝ) T then J (lineSheMildIntegrand α lam Z ⟨t, ht⟩ x) ω else 0
  have hN_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, AEStronglyMeasurable (N t x) μ :=
    fun t ht x ↦ by
      simp only [N, ht, ↓reduceDIte]
      exact (hJ.isometry _ (hH_pred ⟨t, ht⟩ x)).1.aestronglyMeasurable
  have hN_12 := lpSqNorm_walsh_mildIntegrand_le hJ hα hT lam hA (by norm_num : 1 ≤ 6)
    hZm hH_pred hZ12 hB hZ_bd
  have hN_hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |N t₁ x₁ ω - N t₂ x₂ ω| ^ (12 : ℝ)) μ :=
    fun _ _ t₁ ht₁ t₂ ht₂ x₁ _ x₂ _ ↦ by
      simp only [N, ht₁, ht₂, ↓reduceDIte]
      have hint2 := integrable_abs_pow_two_mul (by norm_num : 1 ≤ 6)
        ((hN_12 ⟨t₁, ht₁⟩ x₁).1.sub (hN_12 ⟨t₂, ht₂⟩ x₂).1)
      simpa only [Pi.sub_apply, show (12 : ℝ) = ((2 * 6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using hint2
  have hN_hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |N t₁ x₁ ω - N t₂ x₂ ω| ^ (12 : ℝ) ∂μ ≤
          C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
    intro R _
    obtain ⟨C_G, hCG, hinc⟩ := exists_weighted_green_increment_bound hα hT hA (Nat.cast_nonneg R)
    refine ⟨64 * (walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * B * C_G) ^ 6, by positivity,
      fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simp only [N, ht₁, ht₂, ↓reduceDIte]
    exact mild_increment_pow_12_le hJ hα lam hA hZm hZad hZ12 hB hZ_bd hCG.le hinc
      ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hx₁ hx₂
  have hN_0 : ∀ x : ℝ, N 0 x =ᵐ[μ] 0 := fun x ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    simp only [N, h0, ↓reduceDIte]
    have hzero : lineSheMildIntegrand α lam Z ⟨0, h0⟩ x = 0 :=
      funext fun z ↦ funext (lineSheMildIntegrand_of_not_mem _ _ _ fun h ↦ not_lt.mpr h.2 h.1)
    rw [hzero]; exact hJ.map_zero_ae_eq
  obtain ⟨N_path, hN_path_m, hN_path_0, hN_path_ae⟩ :=
    exists_measurable_continuous_modification_Icc_zero_init hT (p := 12) (q₁ := 3) (q₂ := 6)
      (by norm_num) (by norm_num) (by norm_num) hN_meas hN_hint hN_hmom hN_0
  let Z' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ caloricFlowPath hα hz₀ + N_path ω
  have hZ'_m : Measurable Z' := measurable_add_const_Icc hN_path_m (caloricFlowPath hα hz₀)
  have hZ'_ae : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z' ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam Z t x) ω := fun t x ↦ by
    filter_upwards [hN_path_ae t x] with ω hω
    have hN_eq : N t.1 x ω = J (lineSheMildIntegrand α lam Z t x) ω := by
      simp only [N, t.2, ↓reduceDIte]
    change caloricFlow α z₀ t.1 x + N_path ω t x = _
    rw [hω, hN_eq]
  have hZ'_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z' ω t x) =ᵐ[μ] Y := fun t x ↦ by
    obtain ⟨Y, hYm, hYae⟩ :=
      IsLineWalshIntegralFor.adapted_of_support t.2.1 hJ (hH_pred t x) fun z hz ω ↦
      lineSheMildIntegrand_of_not_mem _ _ _ (fun h ↦ not_lt.mpr h.2 hz) ω
    refine ⟨fun ω ↦ caloricFlow α z₀ t.1 x + Y ω, measurable_const.add hYm, ?_⟩
    filter_upwards [hZ'_ae t x, hYae] with ω h1 h2; rw [h1, h2]
  have hZ'_0 : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (ω : Ω) (x : ℝ), Z' ω ⟨0, h0⟩ x = z₀ x :=
    fun h0 ω x ↦ by
      have heq : (⟨0, h0⟩ : Icc (0 : ℝ) T) = ⟨0, left_mem_Icc.mpr hT⟩ := rfl
      simp [Z', heq, hN_path_0 ω x]
  have hZ'_12 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z' ω t x) 12 μ := fun t x ↦
    (memLp_const (caloricFlow α z₀ t.1 x) |>.add (hN_12 t x).1).ae_eq (hZ'_ae t x).symm
  let B_N : ℝ := picardKp α lam T κ 6 * B * (2 * Real.sqrt T)
  have hBN : 0 ≤ B_N := mul_nonneg (mul_nonneg (picardKp_nonneg hα.le lam T κ 6) hB) (by positivity)
  have hZ'_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ 6 (fun ω ↦ Z' ω s y) ≤
        (2 * picardM0 α T C₀ κ ^ 2 + 2 * B_N) * Real.exp ((2 * κ) * |y|) := by
    intro s y
    rw [lpSqNorm_congr_ae 6 (hZ'_ae s y)]
    have hsum_eq : (fun ω ↦ caloricFlow α z₀ s.1 y + J (lineSheMildIntegrand α lam Z s y) ω) =
        (fun _ ↦ caloricFlow α z₀ s.1 y) + J (lineSheMildIntegrand α lam Z s y) := rfl
    have htri := lpSqNorm_add_le (by norm_num : 1 ≤ 6) (memLp_const (caloricFlow α z₀ s.1 y))
      (hN_12 s y).1
    rw [← hsum_eq, lpSqNorm_const (by norm_num : 1 ≤ 6)] at htri
    have hcal := caloricFlow_sq_bound hα hC₀ hκ hz₀_bd s y
    have hNbd := (hN_12 s y).2
    change lpSqNorm μ 6 (J (lineSheMildIntegrand α lam Z s y)) ≤ B_N * Real.exp ((2 * κ) * |y|)
      at hNbd
    change (caloricFlow α z₀ s.1 y) ^ 2 ≤ picardM0 α T C₀ κ ^ 2 * Real.exp ((2 * κ) * |y|) at hcal
    linarith [Real.exp_pos (2 * κ * |y|)]
  exact ⟨Z', ⟨hZ'_m, hZ'_ad, hZ'_0, hZ'_12, 2 * picardM0 α T C₀ κ ^ 2 + 2 * B_N,
    by positivity, hZ'_bd⟩, hZ'_ae⟩

private lemma picard_memLp_and_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ0 : Z_seq 0 = fun _ ↦ caloricFlowPath hα hz₀)
    (hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n))
    (hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ n : ℕ, (∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        MemLp (fun ω ↦ Z_seq n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        lpSqNorm μ p (fun ω ↦ Z_seq n ω t x) ≤ B * Real.exp (2 * κ * |x|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro n; induction n with
  | zero =>
    refine ⟨fun t x ↦ by rw [hZ0]; exact memLp_const _, picardM0 α T C₀ κ ^ 2, sq_nonneg _,
      fun t x ↦ ?_⟩
    rw [hZ0]; simp only [caloricFlowPath_apply]; rw [lpSqNorm_const hp]
    exact caloricFlow_sq_bound hα hC₀ hκ hz₀_bd t x
  | succ n ih =>
    rcases ih with ⟨hmem_n, B_n, hB_n, hbd_n⟩
    rcases hZ_inv n with ⟨hZm_n, hZad_n, _, hZ12_n, B12, hB12, hbd12⟩
    have hZgr_n : HasExpGrowthBound μ T (Z_seq n) := by
      refine ⟨B12, hB12, 2 * κ, by positivity, fun s y ↦
        ⟨(hZ12_n s y).mono_exponent (by norm_num), ?_⟩⟩
      rw [← lpSqNorm_one μ (fun ω ↦ Z_seq n ω s y)]
      exact (lpSqNorm_mono_exp (by norm_num) (by norm_num) (hZ12_n s y)).trans (hbd12 s y)
    have hN := lpSqNorm_walsh_mildIntegrand_le hJ hα hT lam (by positivity : 0 ≤ 2 * κ) hp
      hZm_n (isPredictable_mildIntegrand hJ hα lam hZm_n hZad_n hZgr_n) hmem_n hB_n hbd_n
    have hKp := picardKp_nonneg hα.le lam T κ p
    refine ⟨fun t x ↦ (memLp_const (caloricFlow α z₀ t.1 x) |>.add (hN t x).1).ae_eq
        (hZ_step n t x).symm,
      2 * picardM0 α T C₀ κ ^ 2 + 2 * (picardKp α lam T κ p * B_n * (2 * Real.sqrt T)),
      by positivity, fun t x ↦ ?_⟩
    rw [lpSqNorm_congr_ae p (hZ_step n t x)]
    have hsum_eq :
        (fun ω ↦ caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω) =
        (fun _ ↦ caloricFlow α z₀ t.1 x) + J (lineSheMildIntegrand α lam (Z_seq n) t x) := rfl
    have htri := lpSqNorm_add_le hp (memLp_const (caloricFlow α z₀ t.1 x)) (hN t x).1
    rw [← hsum_eq, lpSqNorm_const hp] at htri
    have h1 := caloricFlow_sq_bound hα hC₀ hκ hz₀_bd t x
    have h2 := (hN t x).2
    change (caloricFlow α z₀ t.1 x) ^ 2 ≤ picardM0 α T C₀ κ ^ 2 * Real.exp (2 * κ * |x|) at h1
    change lpSqNorm μ p (J (lineSheMildIntegrand α lam (Z_seq n) t x)) ≤
      picardKp α lam T κ p * B_n * (2 * Real.sqrt T) * Real.exp (2 * κ * |x|) at h2
    linarith

private lemma picard_diff_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ0 : Z_seq 0 = fun _ ↦ caloricFlowPath hα hz₀)
    (hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n))
    (hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω)
    {p : ℕ} (hp : 1 ≤ p)
    (hZ_lp : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z_seq n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lpSqNorm μ p (fun ω ↦ Z_seq (n + 1) ω t x - Z_seq n ω t x) ≤
      (picardKp α lam T κ p * picardM0 α T C₀ κ ^ 2 * (2 * Real.sqrt T)) *
        (picardKp α lam T κ p * Real.sqrt Real.pi) ^ n * t.1 ^ ((n : ℝ) / 2) /
          Real.Gamma (1 + (n : ℝ) / 2) * Real.exp (2 * κ * |x|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hK_nn := picardKp_nonneg hα.le lam T κ p
  have hM₀_nn := picardM0_nonneg hC₀ α T κ
  have hM₁_nn : 0 ≤ picardKp α lam T κ p * picardM0 α T C₀ κ ^ 2 * (2 * Real.sqrt T) := by
    positivity
  have hA : 0 ≤ 2 * κ := by positivity
  have hH : ∀ m (s : Icc (0 : ℝ) T) (y : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam (Z_seq m) s y) := by
    intro m s y
    rcases hZ_inv m with ⟨hZm_m, hZad_m, _, hZ12_m, B12, hB12, hbd12⟩
    have hZgr_m : HasExpGrowthBound μ T (Z_seq m) := by
      refine ⟨B12, hB12, 2 * κ, hA, fun r u ↦ ⟨(hZ12_m r u).mono_exponent (by norm_num), ?_⟩⟩
      rw [← lpSqNorm_one μ (fun ω ↦ Z_seq m ω r u)]
      exact (lpSqNorm_mono_exp (by norm_num) (by norm_num) (hZ12_m r u)).trans (hbd12 r u)
    exact isPredictable_mildIntegrand hJ hα lam hZm_m hZad_m hZgr_m s y
  induction n generalizing t x with
  | zero =>
    have hsub : (fun ω ↦ Z_seq 1 ω t x - Z_seq 0 ω t x) =ᵐ[μ]
        J (lineSheMildIntegrand α lam (Z_seq 0) t x) := by
      filter_upwards [hZ_step 0 t x] with ω hω
      have hz0 : Z_seq 0 ω t x = caloricFlow α z₀ t.1 x := by simp [hZ0]
      linarith
    rw [lpSqNorm_congr_ae p hsub]
    have hbd0 : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
        lpSqNorm μ p (fun ω ↦ Z_seq 0 ω s y) ≤ picardM0 α T C₀ κ ^ 2 * Real.exp (2 * κ * |y|) :=
      fun s y ↦ by
        rw [hZ0]; simp only [caloricFlowPath_apply]; rw [lpSqNorm_const hp]
        exact caloricFlow_sq_bound hα hC₀ hκ hz₀_bd s y
    have hN0 := (lpSqNorm_walsh_mildIntegrand_le hJ hα hT lam hA hp (hZ_inv 0).1 (hH 0)
      (hZ_lp 0) (sq_nonneg _) hbd0 t x).2
    simpa [picardKp, picardM0, Real.Gamma_one, mul_assoc] using hN0
  | succ n ih =>
    have hsub : (fun ω ↦ Z_seq (n + 2) ω t x - Z_seq (n + 1) ω t x) =ᵐ[μ]
        fun ω ↦ J (lineSheMildIntegrand α lam (Z_seq (n + 1)) t x) ω -
          J (lineSheMildIntegrand α lam (Z_seq n) t x) ω := by
      filter_upwards [hZ_step (n + 1) t x, hZ_step n t x] with ω h1 h2; linarith
    rw [lpSqNorm_congr_ae p hsub]
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
    · have hzero : (fun ω ↦ Z_seq (n + 2) ω t x - Z_seq (n + 1) ω t x) = 0 := by
        ext ω; have ht_eq : t = ⟨0, left_mem_Icc.mpr hT⟩ := Subtype.ext ht0.symm
        simp only [Pi.zero_apply]
        rw [ht_eq, (hZ_inv (n + 2)).2.2.1 _ ω x, (hZ_inv (n + 1)).2.2.1 _ ω x, sub_self]
      rw [← lpSqNorm_congr_ae p hsub, hzero, lpSqNorm_zero μ hp]
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hM₁_nn
        (pow_nonneg (mul_nonneg hK_nn (Real.sqrt_nonneg _)) _))
        (Real.rpow_nonneg t.2.1 _)) (Real.Gamma_pos_of_pos (by positivity)).le)
        (Real.exp_pos _).le
    · set M₁ := picardKp α lam T κ p * picardM0 α T C₀ κ ^ 2 * (2 * Real.sqrt T)
      set A_n : ℝ := M₁ * (picardKp α lam T κ p * Real.sqrt Real.pi) ^ n /
        Real.Gamma (1 + (n : ℝ) / 2)
      have hAn_nn : 0 ≤ A_n :=
        div_nonneg (mul_nonneg hM₁_nn (pow_nonneg (mul_nonneg hK_nn (Real.sqrt_nonneg _)) _))
          (Real.Gamma_pos_of_pos (by positivity)).le
      let g : ℝ → ℝ := fun s ↦ A_n * s ^ ((n : ℝ) / 2)
      have hg_int : ∀ r ∈ Ioc (0 : ℝ) T,
          IntegrableOn (fun s ↦ (r - s) ^ (-(1 / 2 : ℝ)) * g s) (Ioc 0 r) := fun r hr ↦ by
        have hβ : -(1 / 2 : ℝ) < ((n : ℝ) + 1) / 2 := by
          linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
        have hint := integrableOn_beta_volterra hr.1 hβ
        have heq : (fun s ↦ (r - s) ^ (-(1 / 2 : ℝ)) * g s) =
            fun s ↦ A_n * ((r - s) ^ (-(1 / 2 : ℝ)) * s ^ ((((n : ℝ) + 1) / 2) - 1 / 2)) := by
          ext s; dsimp only [g]; ring_nf
        rw [heq]; exact hint.const_mul A_n
      have hvol := (lpSqNorm_walsh_mildIntegrand_sub_le hJ hα hT lam hA hp
        (hZ_inv (n + 1)).1 (hZ_inv n).1 (hH (n + 1)) (hH n) (hZ_lp (n + 1)) (hZ_lp n)
        (fun s hs ↦ mul_nonneg hAn_nn (Real.rpow_nonneg hs.1 _))
        (fun s hs ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 (by positivity)) hAn_nn)
        hg_int (fun s y ↦ (ih s y).trans_eq (by dsimp only [A_n, g]; ring)) t x).2
      have hint_eval : ∫ s in Ioc (0 : ℝ) t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * g s =
          A_n * (t.1 ^ ((n : ℝ) / 2 + 1 / 2) *
            (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2 + 1) /
              Real.Gamma ((n : ℝ) / 2 + 3 / 2))) := by
        have heq : (fun s ↦ (t.1 - s) ^ (-(1 / 2 : ℝ)) * g s) =
            fun s ↦ A_n * ((t.1 - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2)) := by
          ext s; dsimp only [g]; ring
        rw [heq, integral_const_mul, integral_Ioc_rpow_half_sub ht_pos
          (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity]), Real.Gamma_one_half_eq]
      rw [hint_eval] at hvol
      have hGne : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2)).ne'
      refine hvol.trans_eq ?_
      rw [show (n : ℝ) / 2 + 1 = 1 + (n : ℝ) / 2 by ring,
        show (n : ℝ) / 2 + 3 / 2 = 1 + ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
        show (n : ℝ) / 2 + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
      simp only [A_n, picardKp, pow_succ]; field_simp [hGne]

private lemma picard_conv_lp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ0 : Z_seq 0 = fun _ ↦ caloricFlowPath hα hz₀)
    {p : ℕ} (hp : 1 ≤ p) [Fact ((1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞))]
    (hZ_all : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z_seq n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hdiff_lp : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ),
      (eLpNorm (fun ω ↦ Z_seq (n + 1) ω t x - Z_seq n ω t x)
        ((2 * p : ℕ) : ℝ≥0∞) μ).toReal ≤ picardTerm α lam T C₀ κ p n * Real.exp (κ * |x|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    ∃ u_lim : Lp ℝ ((2 * p : ℕ) : ℝ≥0∞) μ,
      Tendsto (fun n ↦ (hZ_all n t x).toLp (fun ω ↦ Z_seq n ω t x)) atTop (𝓝 u_lim) ∧
      (∀ n, ‖u_lim - (hZ_all n t x).toLp (fun ω ↦ Z_seq n ω t x)‖ ≤
        (∑' k, picardTerm α lam T C₀ κ p (n + k)) * Real.exp (κ * |x|)) ∧
      (∀ n, ‖(hZ_all n t x).toLp (fun ω ↦ Z_seq n ω t x)‖ ≤
        (picardM0 α T C₀ κ + ∑' k, picardTerm α lam T C₀ κ p k) * Real.exp (κ * |x|)) := by
  let u : ℕ → Lp ℝ ((2 * p : ℕ) : ℝ≥0∞) μ := fun n ↦
    (hZ_all n t x).toLp (fun ω ↦ Z_seq n ω t x)
  have hdiff_norm : ∀ n, ‖u (n + 1) - u n‖ ≤
      picardTerm α lam T C₀ κ p n * Real.exp (κ * |x|) := fun n ↦ by
    have heq : u (n + 1) - u n = ((hZ_all (n + 1) t x).sub (hZ_all n t x)).toLp
        (fun ω ↦ Z_seq (n + 1) ω t x - Z_seq n ω t x) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (u (n + 1)) (u n), (hZ_all (n + 1) t x).coeFn_toLp,
        (hZ_all n t x).coeFn_toLp,
        ((hZ_all (n + 1) t x).sub (hZ_all n t x)).coeFn_toLp] with ω hs h1 h2 h3
      change (u (n + 1) - u n) ω = _ at hs
      rw [hs]; change (u (n + 1) : Ω → ℝ) ω - (u n : Ω → ℝ) ω = _
      dsimp only [u]; rw [h1, h2]; exact h3.symm
    rw [heq, Lp.norm_toLp]
    exact hdiff_lp n t x
  obtain ⟨u_lim, htend, htail, hunif⟩ := exists_lp_limit_of_summable_diff u
    (fun n ↦ mul_nonneg (picardTerm_nonneg _ _ _ _ _ _ _) (Real.exp_pos _).le)
    ((summable_picardTerm α lam T C₀ κ p).mul_right _) hdiff_norm
  have hu0 : ‖u 0‖ ≤ picardM0 α T C₀ κ * Real.exp (κ * |x|) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hZ_all 0 t x).coeFn_toLp,
      eLpNorm_two_mul_toReal_eq hp (hZ_all 0 t x)]
    have h0_eq : (fun ω ↦ Z_seq 0 ω t x) = fun _ ↦ caloricFlow α z₀ t.1 x := by
      ext ω; simp [hZ0]
    rw [h0_eq, lpSqNorm_const hp, Real.sqrt_sq_eq_abs]
    exact caloricFlow_unif_bound hα hC₀ hκ hz₀_bd t x
  refine ⟨u_lim, htend, fun n ↦ (htail n).trans_eq tsum_mul_right, fun n ↦ ?_⟩
  calc ‖u n‖ ≤ ‖u 0‖ + ∑' k, picardTerm α lam T C₀ κ p k * Real.exp (κ * |x|) := hunif n
    _ ≤ _ := by rw [tsum_mul_right]; linarith [hu0]

private lemma picard_lp_convergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ0 : Z_seq 0 = fun _ ↦ caloricFlowPath hα hz₀)
    (hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n))
    (hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω) :
    ∃ X_lim : ℝ → ℝ → Ω → ℝ, PicardConv μ T α lam C₀ κ Z_seq X_lim := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hZ_all_lp : ∀ {p : ℕ}, 1 ≤ p → ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z_seq n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ := fun {p} hp n t x ↦
    (picard_memLp_and_bound hJ hα hT lam hz₀ hC₀ hκ hz₀_bd Z_seq hZ0 hZ_inv hZ_step hp n).1 t x
  have hdiff_lp : ∀ {p : ℕ}, 1 ≤ p → ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ),
      (eLpNorm (fun ω ↦ Z_seq (n + 1) ω t x - Z_seq n ω t x)
          ((2 * p : ℕ) : ℝ≥0∞) μ).toReal ≤ picardTerm α lam T C₀ κ p n * Real.exp (κ * |x|) := by
    intro p hp n t x
    have hbd := picard_diff_bound hJ hα hT lam hz₀ hC₀ hκ hz₀_bd Z_seq hZ0 hZ_inv hZ_step hp
      (hZ_all_lp hp) n t x
    have ht_pow : t.1 ^ ((n : ℝ) / 2) ≤ (Real.sqrt T) ^ n :=
      (Real.rpow_le_rpow t.2.1 t.2.2 (by positivity)).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT]; ring_nf)
    have hKnn := picardKp_nonneg hα.le lam T κ p
    have hM0nn := picardM0_nonneg hC₀ α T κ
    have hbd2 : lpSqNorm μ p (fun ω ↦ Z_seq (n + 1) ω t x - Z_seq n ω t x) ≤
        ((picardKp α lam T κ p * picardM0 α T C₀ κ ^ 2 * (2 * Real.sqrt T)) *
          ((picardKp α lam T κ p * Real.sqrt Real.pi * Real.sqrt T) ^ n /
            Real.Gamma (1 + (n : ℝ) / 2))) * Real.exp (2 * κ * |x|) := by
      refine hbd.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow (by positivity))
          (Real.Gamma_pos_of_pos (by positivity)).le) (Real.exp_pos _).le) ?_)
      rw [mul_pow]; ring
    change (eLpNorm ((fun ω ↦ Z_seq (n + 1) ω t x) - (fun ω ↦ Z_seq n ω t x))
      ((2 * p : ℕ) : ℝ≥0∞) μ).toReal ≤ _
    rw [eLpNorm_two_mul_toReal_eq hp ((hZ_all_lp hp (n + 1) t x).sub (hZ_all_lp hp n t x))]
    have hsqrt := Real.sqrt_le_sqrt hbd2
    let base : ℝ := picardKp α lam T κ p * Real.sqrt Real.pi * Real.sqrt T
    have hbase : 0 ≤ base := by positivity
    have hr_sq : Real.sqrt (base ^ n) = Real.sqrt base ^ n := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_natCast _ n,
        ← Real.rpow_mul hbase, ← Real.rpow_mul hbase, mul_comm]
    have hexp_sq : Real.sqrt (Real.exp (2 * κ * |x|)) = Real.exp (κ * |x|) := by
      rw [← Real.sqrt_sq (Real.exp_pos (κ * |x|)).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity), hr_sq, hexp_sq] at hsqrt
    exact hsqrt
  have : Fact ((1 : ℝ≥0∞) ≤ ((2 * 6 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h12_conv := fun t x ↦ picard_conv_lp hα lam hz₀ hC₀ hκ hz₀_bd Z_seq hZ0
    (by norm_num : 1 ≤ 6) (hZ_all_lp (by norm_num)) (hdiff_lp (by norm_num)) t x
  choose u12 hu12_tend _ _ using h12_conv
  let X_lim : ℝ → ℝ → Ω → ℝ := fun t x ω ↦
    if ht : t ∈ Icc (0 : ℝ) T then (u12 ⟨t, ht⟩ x : Ω → ℝ) ω else 0
  refine ⟨X_lim, fun {p} hp t x ↦ ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * p)⟩
  obtain ⟨up, hup_tend, hup_tail, hup_unif⟩ := picard_conv_lp hα lam hz₀ hC₀ hκ hz₀_bd
    Z_seq hZ0 hp (hZ_all_lp hp) (hdiff_lp hp) t x
  have h_ae : X_lim t.1 x =ᵐ[μ] (up : Ω → ℝ) := by
    have to_meas : ∀ {q : ℕ} (hq : 1 ≤ q) [Fact ((1 : ℝ≥0∞) ≤ ((2 * q : ℕ) : ℝ≥0∞))]
        {w : Lp ℝ ((2 * q : ℕ) : ℝ≥0∞) μ},
        Tendsto (fun n ↦ (hZ_all_lp hq n t x).toLp (fun ω ↦ Z_seq n ω t x)) atTop (𝓝 w) →
        TendstoInMeasure μ (fun n ω ↦ Z_seq n ω t x) atTop (w : Ω → ℝ) := fun {q} hq _ w htw ↦ by
      have hq_ne : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 :=
        (Nat.cast_pos.mpr (by omega : 0 < 2 * q) : (0 : ℝ≥0∞) < _).ne'
      refine tendstoInMeasure_of_tendsto_eLpNorm hq_ne ?_
      have hnorm : (fun n ↦ eLpNorm ((fun ω ↦ Z_seq n ω t x) - (w : Ω → ℝ))
          ((2 * q : ℕ) : ℝ≥0∞) μ) =
          fun n ↦ ENNReal.ofReal ‖(hZ_all_lp hq n t x).toLp (fun ω ↦ Z_seq n ω t x) - w‖ := by
        ext n
        have heq : ((fun ω ↦ Z_seq n ω t x) - (w : Ω → ℝ)) =ᵐ[μ]
            (((hZ_all_lp hq n t x).toLp (fun ω ↦ Z_seq n ω t x) - w :
              Lp ℝ ((2 * q : ℕ) : ℝ≥0∞) μ) : Ω → ℝ) := by
          filter_upwards [(hZ_all_lp hq n t x).coeFn_toLp,
            Lp.coeFn_sub ((hZ_all_lp hq n t x).toLp (fun ω ↦ Z_seq n ω t x)) w] with ω h1 h2
          rw [h2]; change _ = ((hZ_all_lp hq n t x).toLp _ : Ω → ℝ) ω - (w : Ω → ℝ) ω; rw [h1]; rfl
        rw [eLpNorm_congr_ae heq, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [hnorm, ← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp htw)
    have heq_u : (u12 t x : Ω → ℝ) = X_lim t.1 x := funext fun ω ↦ by
      simp only [X_lim, t.2, ↓reduceDIte]
    have hm12 : TendstoInMeasure μ (fun n ω ↦ Z_seq n ω t x) atTop (X_lim t.1 x) := by
      rw [← heq_u]
      exact to_meas (by norm_num : 1 ≤ 6) (hu12_tend t x)
    obtain ⟨ns, hns_mono, hns_ae⟩ := hm12.exists_seq_tendsto_ae
    obtain ⟨ms, hms_mono, hms_ae⟩ :=
      ((to_meas hp hup_tend).comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hns_ae, hms_ae] with ω h1 h2
    exact tendsto_nhds_unique (h1.comp hms_mono.tendsto_atTop) h2
  have hexp_sq : ∀ r : ℝ, (r * Real.exp (κ * |x|)) ^ 2 = r ^ 2 * Real.exp ((2 * κ) * |x|) :=
    fun r ↦ by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  refine ⟨(Lp.memLp up).ae_eq h_ae.symm, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · rw [lpSqNorm_eq_norm_sq hp (hZ_all_lp hp n t x), ← hexp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hup_unif n) 2
  · rw [lpSqNorm_congr_ae p h_ae, lpSqNorm_eq_norm_sq hp (Lp.memLp up),
      show (Lp.memLp up).toLp (up : Ω → ℝ) = up from Lp.toLp_coeFn _ _, ← hexp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_of_tendsto hup_tend.norm (Eventually.of_forall hup_unif)) 2
  · have heq_diff : (fun ω ↦ Z_seq n ω t x - X_lim t.1 x ω) =ᵐ[μ]
        (((hZ_all_lp hp n t x).toLp (fun ω ↦ Z_seq n ω t x) - up :
          Lp ℝ ((2 * p : ℕ) : ℝ≥0∞) μ) : Ω → ℝ) := by
      filter_upwards [h_ae, (hZ_all_lp hp n t x).coeFn_toLp,
        Lp.coeFn_sub ((hZ_all_lp hp n t x).toLp (fun ω ↦ Z_seq n ω t x)) up] with ω hae h1 h2
      change (((hZ_all_lp hp n t x).toLp _ - up :
        Lp ℝ ((2 * p : ℕ) : ℝ≥0∞) μ) : Ω → ℝ) ω = _ at h2
      rw [hae, h2]; change _ = ((hZ_all_lp hp n t x).toLp (fun ω ↦ Z_seq n ω t x) : Ω → ℝ) ω -
        (up : Ω → ℝ) ω
      rw [h1]
    rw [lpSqNorm_congr_ae p heq_diff, lpSqNorm_eq_norm_sq hp (Lp.memLp _),
      Lp.toLp_coeFn, ← neg_sub up, norm_neg, ← hexp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hup_tail n) 2

private lemma mild_limit_increment_pow_12_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {C₀ κ : ℝ} (hκ : 0 ≤ κ)
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n))
    (hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω)
    {X_lim : ℝ → ℝ → Ω → ℝ} (hX_conv : PicardConv μ T α lam C₀ κ Z_seq X_lim) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |(X_lim t₁ x₁ ω - caloricFlow α z₀ t₁ x₁) -
          (X_lim t₂ x₂ ω - caloricFlow α z₀ t₂ x₂)| ^ (12 : ℝ) ∂μ ≤
          C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hA : 0 ≤ 2 * κ := by positivity
  let B6 : ℝ := (picardM0 α T C₀ κ + ∑' k, picardTerm α lam T C₀ κ 6 k) ^ 2
  obtain ⟨C_G, hCG, hinc⟩ := exists_weighted_green_increment_bound hα hT hA (Nat.cast_nonneg R)
  let K : ℝ := walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * B6 * C_G
  refine ⟨64 * K ^ 6, by positivity, fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  let s₁ : Icc (0 : ℝ) T := ⟨t₁, ht₁⟩
  let s₂ : Icc (0 : ℝ) T := ⟨t₂, ht₂⟩
  let f : Ω → ℝ := fun ω ↦
    (X_lim t₁ x₁ ω - caloricFlow α z₀ t₁ x₁) - (X_lim t₂ x₂ ω - caloricFlow α z₀ t₂ x₂)
  let f_n : ℕ → Ω → ℝ := fun n ω ↦
    (Z_seq (n + 1) ω s₁ x₁ - caloricFlow α z₀ t₁ x₁) -
      (Z_seq (n + 1) ω s₂ x₂ - caloricFlow α z₀ t₂ x₂)
  have hf_mem : MemLp f 12 μ :=
    ((hX_conv (by norm_num : 1 ≤ 6) s₁ x₁).1.sub (memLp_const _)).sub
      ((hX_conv (by norm_num : 1 ≤ 6) s₂ x₂).1.sub (memLp_const _))
  have hfn_mem : ∀ n, MemLp (f_n n) 12 μ := fun n ↦
    (((hZ_inv (n + 1)).2.2.2.1 s₁ x₁).sub (memLp_const _)).sub
      (((hZ_inv (n + 1)).2.2.2.1 s₂ x₂).sub (memLp_const _))
  have hn_bd : ∀ n : ℕ, ∫ ω, |f_n n ω| ^ (12 : ℝ) ∂μ ≤
      (64 * K ^ 6) * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := fun n ↦ by
    have hsub_ae : f_n n =ᵐ[μ] fun ω ↦ J (lineSheMildIntegrand α lam (Z_seq n) s₁ x₁) ω -
        J (lineSheMildIntegrand α lam (Z_seq n) s₂ x₂) ω := by
      filter_upwards [hZ_step n s₁ x₁, hZ_step n s₂ x₂] with ω h1 h2; simp only [f_n, h1, h2]; ring
    rw [integral_congr_ae (hsub_ae.mono fun _ hω ↦ by rw [hω])]
    exact mild_increment_pow_12_le hJ hα lam hA (hZ_inv n).1 (hZ_inv n).2.1
      (hZ_inv n).2.2.2.1 (sq_nonneg _) (fun s y ↦ (hX_conv (by norm_num : 1 ≤ 6) s y).2.1 n)
      hCG.le hinc s₁ s₂ hx₁ hx₂
  have : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
  have hdiff_tend : Tendsto (fun n ↦ ‖(hfn_mem n).toLp (f_n n) - hf_mem.toLp f‖) atTop (𝓝 0) := by
    have hnorm_le : ∀ n, ‖(hfn_mem n).toLp (f_n n) - hf_mem.toLp f‖ ≤
        (eLpNorm (fun ω ↦ Z_seq (n + 1) ω s₁ x₁ - X_lim t₁ x₁ ω) 12 μ).toReal +
          (eLpNorm (fun ω ↦ Z_seq (n + 1) ω s₂ x₂ - X_lim t₂ x₂ ω) 12 μ).toReal := fun n ↦ by
      have hm1 := ((hZ_inv (n + 1)).2.2.2.1 s₁ x₁).sub (hX_conv (by norm_num : 1 ≤ 6) s₁ x₁).1
      have hm2 := ((hZ_inv (n + 1)).2.2.2.1 s₂ x₂).sub (hX_conv (by norm_num : 1 ≤ 6) s₂ x₂).1
      have heq_f : (((hfn_mem n).toLp (f_n n) - hf_mem.toLp f : Lp ℝ 12 μ) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ (Z_seq (n + 1) ω s₁ x₁ - X_lim t₁ x₁ ω) -
            (Z_seq (n + 1) ω s₂ x₂ - X_lim t₂ x₂ ω) := by
        filter_upwards [Lp.coeFn_sub ((hfn_mem n).toLp (f_n n)) (hf_mem.toLp f),
          (hfn_mem n).coeFn_toLp, hf_mem.coeFn_toLp] with ω h1 h2 h3
        change (((hfn_mem n).toLp (f_n n) - hf_mem.toLp f : Lp ℝ 12 μ) : Ω → ℝ) ω = _ at h1
        rw [h1]; change ((hfn_mem n).toLp (f_n n)) ω - (hf_mem.toLp f) ω = _
        rw [h2, h3]; simp only [f_n, f]; ring
      rw [Lp.norm_def, eLpNorm_congr_ae heq_f]
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_ne_top, hm2.eLpNorm_ne_top⟩)
        (eLpNorm_sub_le (by norm_num) :
          eLpNorm ((fun ω ↦ Z_seq (n + 1) ω s₁ x₁ - X_lim t₁ x₁ ω) -
              fun ω ↦ Z_seq (n + 1) ω s₂ x₂ - X_lim t₂ x₂ ω) 12 μ ≤
            eLpNorm (fun ω ↦ Z_seq (n + 1) ω s₁ x₁ - X_lim t₁ x₁ ω) 12 μ +
              eLpNorm (fun ω ↦ Z_seq (n + 1) ω s₂ x₂ - X_lim t₂ x₂ ω) 12 μ)
      rwa [ENNReal.toReal_add hm1.eLpNorm_ne_top hm2.eLpNorm_ne_top] at hto
    have htend_tail : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
        Tendsto (fun n ↦ (eLpNorm (fun ω ↦ Z_seq (n + 1) ω s y - X_lim s.1 y ω) 12 μ).toReal)
          atTop (𝓝 0) := fun s y ↦ by
      have hbd : ∀ n, (eLpNorm (fun ω ↦ Z_seq (n + 1) ω s y - X_lim s.1 y ω) 12 μ).toReal ≤
          (∑' k, picardTerm α lam T C₀ κ 6 (n + 1 + k)) * Real.exp (κ * |y|) := fun n ↦ by
        have hm := ((hZ_inv (n + 1)).2.2.2.1 s y).sub (hX_conv (by norm_num : 1 ≤ 6) s y).1
        change (eLpNorm ((fun ω ↦ Z_seq (n + 1) ω s y) - X_lim s.1 y) 12 μ).toReal ≤ _
        rw [show (12 : ℝ≥0∞) = ((2 * 6 : ℕ) : ℝ≥0∞) by norm_num,
          eLpNorm_two_mul_toReal_eq (by norm_num : 1 ≤ 6) hm]
        have hsq := Real.sqrt_le_sqrt ((hX_conv (by norm_num : 1 ≤ 6) s y).2.2.2 (n + 1))
        have hexp_sq : Real.sqrt (Real.exp (2 * κ * |y|)) = Real.exp (κ * |y|) := by
          rw [← Real.sqrt_sq (Real.exp_pos (κ * |y|)).le, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsum_nonneg fun _ ↦
          picardTerm_nonneg _ _ _ _ _ _ _), hexp_sq] at hsq
        exact hsq
      have hc : Tendsto (fun _ : ℕ ↦ Real.exp (κ * |y|)) atTop (𝓝 (Real.exp (κ * |y|))) :=
        tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_tsum_picardTerm_tail α lam T C₀ κ 6 1).mul hc)
        (fun _ ↦ ENNReal.toReal_nonneg) hbd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (htend_tail s₁ x₁).add (htend_tail s₂ x₂))
      (fun _ ↦ norm_nonneg _) hnorm_le
  have hnorm_tend := (tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_tend).norm
  have hpow_eq : ∀ {g : Ω → ℝ} (hg : MemLp g 12 μ),
      ‖hg.toLp g‖ ^ (12 : ℕ) = ∫ ω, |g ω| ^ (12 : ℝ) ∂μ := fun {g} hg ↦ by
    have h12 : (fun ω ↦ |g ω| ^ (12 : ℝ)) = fun ω ↦ |g ω| ^ (2 * 6) := by
      ext ω; rw [← Real.rpow_natCast]; norm_num
    rw [h12, integral_abs_pow_eq_lpSqNorm_pow (by norm_num : 1 ≤ 6),
      lpSqNorm_eq_norm_sq (by norm_num : 1 ≤ 6) hg, show (12 : ℕ) = 2 * 6 by rfl, pow_mul]
  rw [← hpow_eq hf_mem]
  refine le_of_tendsto (hnorm_tend.pow 12) (Eventually.of_forall fun n ↦ ?_)
  rw [hpow_eq (hfn_mem n)]; exact hn_bd n

private lemma mild_limit_eq_duhamel {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {C₀ κ : ℝ} (hκ : 0 ≤ κ)
    (Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n))
    (hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω)
    {X_lim : ℝ → ℝ → Ω → ℝ} (hX_conv : PicardConv μ T α lam C₀ κ Z_seq X_lim)
    {Z_sol : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_sol_m : Measurable Z_sol)
    (hZ_sol_ae : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_sol ω t x) =ᵐ[μ] X_lim t.1 x)
    (hZ_sol_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z_sol ω t x) =ᵐ[μ] Y)
    (hZ_sol_gr : HasExpGrowthBound μ T Z_sol)
    (t : Icc (0 : ℝ) T) (ht : 0 < t.1) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z_sol t x) ∧
    (fun ω ↦ Z_sol ω t x) =ᵐ[μ]
      fun ω ↦ lineHeatPropagator α t.1 z₀ x + J (lineSheMildIntegrand α lam Z_sol t x) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hA : 0 ≤ 2 * κ := by positivity
  have hpred_sol := isPredictable_mildIntegrand hJ hα lam hZ_sol_m hZ_sol_ad hZ_sol_gr t x
  refine ⟨hpred_sol, ?_⟩
  let R : Ω → ℝ := fun ω ↦
    lineHeatPropagator α t.1 z₀ x + J (lineSheMildIntegrand α lam Z_sol t x) ω
  have hR_mem : MemLp R 2 μ := (memLp_const _).add (hJ.isometry _ hpred_sol).1
  have hZ_mem : MemLp (fun ω ↦ Z_sol ω t x) 2 μ :=
    (hX_conv (by norm_num : 1 ≤ 1) t x).1.ae_eq (hZ_sol_ae t x).symm
  have hdiff_zero : ∫ ω, (Z_sol ω t x - R ω) ^ 2 ∂μ = 0 := by
    have hbd_n : ∀ n : ℕ, ∫ ω, (Z_sol ω t x - R ω) ^ 2 ∂μ ≤
        2 * ((∑' k, picardTerm α lam T C₀ κ 1 (n + 1 + k)) ^ 2 * Real.exp ((2 * κ) * |x|)) +
        2 * (picardKp α lam T κ 1 * Real.exp ((2 * κ) * |x|) * (2 * Real.sqrt T) *
          (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2) := fun n ↦ by
      have htri : lpSqNorm μ 1 (fun ω ↦ Z_sol ω t x - R ω) ≤
          2 * lpSqNorm μ 1 (fun ω ↦ Z_sol ω t x - Z_seq (n + 1) ω t x) +
            2 * lpSqNorm μ 1 (fun ω ↦ Z_seq (n + 1) ω t x - R ω) := by
        have h1 := lpSqNorm_add_le (by norm_num : 1 ≤ 1)
          (hZ_mem.sub ((hZ_inv (n + 1)).2.2.2.1 t x |>.mono_exponent (by norm_num)))
          (((hZ_inv (n + 1)).2.2.2.1 t x |>.mono_exponent (by norm_num)).sub hR_mem)
        have hadd_eq : ((fun ω ↦ Z_sol ω t x) - fun ω ↦ Z_seq (n + 1) ω t x) +
            ((fun ω ↦ Z_seq (n + 1) ω t x) - R) = (fun ω ↦ Z_sol ω t x) - R := by ext ω; simp
        rwa [hadd_eq] at h1
      have hleft : lpSqNorm μ 1 (fun ω ↦ Z_sol ω t x - Z_seq (n + 1) ω t x) ≤
          (∑' k, picardTerm α lam T C₀ κ 1 (n + 1 + k)) ^ 2 * Real.exp ((2 * κ) * |x|) := by
        have hae : (fun ω ↦ Z_sol ω t x - Z_seq (n + 1) ω t x) =ᵐ[μ]
            -(fun ω ↦ Z_seq (n + 1) ω t x - X_lim t.1 x ω) := by
          filter_upwards [hZ_sol_ae t x] with ω hω; simp [hω]
        rw [lpSqNorm_congr_ae 1 hae, lpSqNorm_neg]
        exact (hX_conv (by norm_num : 1 ≤ 1) t x).2.2.2 (n + 1)
      have hright : lpSqNorm μ 1 (fun ω ↦ Z_seq (n + 1) ω t x - R ω) ≤
          picardKp α lam T κ 1 * Real.exp ((2 * κ) * |x|) * (2 * Real.sqrt T) *
            (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2 := by
        have hae : (fun ω ↦ Z_seq (n + 1) ω t x - R ω) =ᵐ[μ]
            fun ω ↦ J (lineSheMildIntegrand α lam (Z_seq n) t x) ω -
              J (lineSheMildIntegrand α lam Z_sol t x) ω := by
          filter_upwards [hZ_step n t x] with ω hω
          simp only [R, hω, caloricFlow_of_pos ht]; ring
        rw [lpSqNorm_congr_ae 1 hae]
        have hHn : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
            IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam (Z_seq n) s y) := by
          intro s y
          rcases hZ_inv n with ⟨hZm_n, hZad_n, _, hZ12_n, B12, hB12, hbd12⟩
          have hZgr_n : HasExpGrowthBound μ T (Z_seq n) := by
            refine ⟨B12, hB12, 2 * κ, hA, fun r u ↦
              ⟨(hZ12_n r u).mono_exponent (by norm_num), ?_⟩⟩
            rw [← lpSqNorm_one μ (fun ω ↦ Z_seq n ω r u)]
            exact (lpSqNorm_mono_exp (by norm_num) (by norm_num) (hZ12_n r u)).trans (hbd12 r u)
          exact isPredictable_mildIntegrand hJ hα lam hZm_n hZad_n hZgr_n s y
        have hsub_lp := (lpSqNorm_walsh_mildIntegrand_sub_le hJ hα hT lam hA (by norm_num : 1 ≤ 1)
          (hZ_inv n).1 hZ_sol_m hHn
          (isPredictable_mildIntegrand hJ hα lam hZ_sol_m hZ_sol_ad hZ_sol_gr)
          (fun s y ↦ (hZ_inv n).2.2.2.1 s y |>.mono_exponent (by norm_num))
          (fun s y ↦ (hX_conv (by norm_num : 1 ≤ 1) s y).1.ae_eq (hZ_sol_ae s y).symm)
          (g := fun _ ↦ (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2)
          (M := (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl)
          (fun r hr ↦ intervalIntegrable_inv_sqrt_mul_const hr.1.le)
          (fun s y ↦ by
            have hae2 : (fun ω ↦ Z_seq n ω s y - Z_sol ω s y) =ᵐ[μ]
                fun ω ↦ Z_seq n ω s y - X_lim s.1 y ω := by
              filter_upwards [hZ_sol_ae s y] with ω hω; rw [hω]
            rw [lpSqNorm_congr_ae 1 hae2]
            exact (hX_conv (by norm_num : 1 ≤ 1) s y).2.2.2 n) t x).2
        rw [integral_Ioc_inv_sqrt_mul_const t.2.1] at hsub_lp
        have hsqt : Real.sqrt t.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt t.2.2
        have hK1 := picardKp_nonneg hα.le lam T κ 1
        refine hsub_lp.trans ?_
        dsimp only [picardKp] at hK1 hsub_lp ⊢
        push_cast at hK1 ⊢
        have hcoeff : 0 ≤ walshBdgConst 1 ^ (1 / (1 : ℝ)) * lam ^ 2 * 2 *
            (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * (2 * κ) ^ 2 * T / 4) *
            Real.exp (2 * κ * |x|) * (2 * (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2) := by
          positivity
        calc walshBdgConst 1 ^ (1 / (1 : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
              Real.exp (α * (2 * κ) ^ 2 * T / 4) * Real.exp (2 * κ * |x|) *
              (2 * Real.sqrt t.1 * (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2)
          _ = walshBdgConst 1 ^ (1 / (1 : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
                Real.exp (α * (2 * κ) ^ 2 * T / 4) * Real.exp (2 * κ * |x|) *
                (2 * (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2) * Real.sqrt t.1 := by ring
          _ ≤ walshBdgConst 1 ^ (1 / (1 : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
                Real.exp (α * (2 * κ) ^ 2 * T / 4) * Real.exp (2 * κ * |x|) *
                (2 * (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2) * Real.sqrt T :=
              mul_le_mul_of_nonneg_left hsqt hcoeff
          _ = _ := by ring
      rw [← lpSqNorm_one μ]; linarith
    have h1 := tendsto_tsum_picardTerm_tail α lam T C₀ κ 1 0
    have h2 := tendsto_tsum_picardTerm_tail α lam T C₀ κ 1 1
    have hts_tend : Tendsto (fun n ↦
        2 * ((∑' k, picardTerm α lam T C₀ κ 1 (n + 1 + k)) ^ 2 * Real.exp ((2 * κ) * |x|)) +
        2 * (picardKp α lam T κ 1 * Real.exp ((2 * κ) * |x|) * (2 * Real.sqrt T) *
          (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2)) atTop (𝓝 0) := by
      simpa using (((h2.pow 2).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Real.exp ((2 * κ) * |x|)) atTop (𝓝 _))
        ).const_mul 2).add
        ((((h1.pow 2).const_mul (picardKp α lam T κ 1 * Real.exp ((2 * κ) * |x|) *
          (2 * Real.sqrt T)))).const_mul 2)
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hts_tend (Eventually.of_forall hbd_n))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsub_sq : Integrable (fun ω ↦ (Z_sol ω t x - R ω) ^ 2) μ := (hZ_mem.sub hR_mem).integrable_sq
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsub_sq] at hdiff_zero
  filter_upwards [hdiff_zero] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- **Existence and All-`L^{2p}` Sub-Exponential Bounds for the Whole-Line Mild SHE**:
for any whole-line Walsh stochastic integral `IsLineWalshIntegralFor μ ℱ T W J`, diffusivity
`α > 0`, horizon `T ≥ 0`, coupling `λ ∈ ℝ`, and continuous sub-exponential initial datum
`z₀ : C(ℝ, ℝ)`, there exists a mild solution `Z : Ω → C(Icc 0 T, C(ℝ, ℝ))` satisfying
uniform-in-time sub-exponential $L^{2p}(\mu)$ moment bounds for every integer `p ≥ 1`. -/
theorem exists_isWholeLineMildSheSolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 ≤ T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z ∧
      ∃ κ ≥ (0 : ℝ), ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ),
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          MemLp (fun ω ↦ Z ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
          ∫ ω, |Z ω t x| ^ (2 * p) ∂μ ≤ C_p * Real.exp (2 * p * κ * |x|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C₀, hC₀, κ, hκ, hz₀_bd⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  let Z0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun _ ↦ caloricFlowPath hα hz₀
  have hZ0_inv : PicardInv μ ℱ T z₀ (2 * κ) Z0 := by
    refine ⟨measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
      fun _ _ x ↦ by simp [Z0], fun _ _ ↦ memLp_const _, picardM0 α T C₀ κ ^ 2, sq_nonneg _,
      fun s y ↦ ?_⟩
    simp only [Z0, caloricFlowPath_apply]; rw [lpSqNorm_const (by norm_num : 1 ≤ 6)]
    exact caloricFlow_sq_bound hα hC₀ hκ hz₀_bd s y
  let iter : ℕ → Σ' Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)), PicardInv μ ℱ T z₀ (2 * κ) Z :=
    Nat.rec ⟨Z0, hZ0_inv⟩ fun _ prev ↦
      let hstep := exists_picard_step hJ hα hT lam hz₀ hC₀ hκ hz₀_bd prev.1 prev.2
      ⟨Classical.choose hstep, (Classical.choose_spec hstep).1⟩
  let Z_seq : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun n ↦ (iter n).1
  have hZ_inv : ∀ n, PicardInv μ ℱ T z₀ (2 * κ) (Z_seq n) := fun n ↦ (iter n).2
  have hZ_step : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_seq (n + 1) ω t x) =ᵐ[μ] fun ω ↦
      caloricFlow α z₀ t.1 x + J (lineSheMildIntegrand α lam (Z_seq n) t x) ω :=
    fun n t x ↦ (Classical.choose_spec
      (exists_picard_step hJ hα hT lam hz₀ hC₀ hκ hz₀_bd (iter n).1 (iter n).2)).2 t x
  obtain ⟨X_lim, hX_conv⟩ :=
    picard_lp_convergence hJ hα hT lam hz₀ hC₀ hκ hz₀_bd Z_seq rfl hZ_inv hZ_step
  let N_lim : ℝ → ℝ → Ω → ℝ := fun t x ω ↦ X_lim t x ω - caloricFlow α z₀ t x
  have hN_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, AEStronglyMeasurable (N_lim t x) μ :=
    fun t ht x ↦ (hX_conv (by norm_num : 1 ≤ 6) ⟨t, ht⟩ x).1.aestronglyMeasurable.sub
      aestronglyMeasurable_const
  have hN_hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |N_lim t₁ x₁ ω - N_lim t₂ x₂ ω| ^ (12 : ℝ)) μ :=
    fun _ _ t₁ ht₁ t₂ ht₂ x₁ _ x₂ _ ↦ by
      have h1 := (hX_conv (by norm_num : 1 ≤ 6) ⟨t₁, ht₁⟩ x₁).1.sub
        (memLp_const (caloricFlow α z₀ t₁ x₁))
      have h2 := (hX_conv (by norm_num : 1 ≤ 6) ⟨t₂, ht₂⟩ x₂).1.sub
        (memLp_const (caloricFlow α z₀ t₂ x₂))
      simpa only [N_lim, Pi.sub_apply, show (12 : ℝ) = ((2 * 6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using integrable_abs_pow_two_mul (by norm_num : 1 ≤ 6) (h1.sub h2)
  have hN_0 : ∀ x : ℝ, N_lim 0 x =ᵐ[μ] 0 := fun x ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    let s0 : Icc (0 : ℝ) T := ⟨0, h0⟩
    have ht0 : ∀ n ω, Z_seq n ω s0 x = z₀ x := fun n ω ↦ (hZ_inv n).2.2.1 h0 ω x
    have h_ae0 : X_lim 0 x =ᵐ[μ] fun _ ↦ z₀ x := by
      have hmem := (hX_conv (by norm_num : 1 ≤ 1) s0 x).1.sub (memLp_const (z₀ x))
      have hint0 : ∫ ω, (X_lim 0 x ω - z₀ x) ^ 2 ∂μ = 0 := by
        have hle : ∀ n, ∫ ω, (X_lim 0 x ω - z₀ x) ^ 2 ∂μ ≤
            (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2 * Real.exp ((2 * κ) * |x|) := fun n ↦ by
          have heq : (fun ω ↦ X_lim 0 x ω - z₀ x) = -(fun ω ↦ Z_seq n ω s0 x - X_lim 0 x ω) := by
            ext ω; simp [ht0 n]
          rw [← lpSqNorm_one μ, heq, lpSqNorm_neg]
          exact (hX_conv (by norm_num : 1 ≤ 1) s0 x).2.2.2 n
        have hts : Tendsto (fun n ↦ (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2 *
            Real.exp ((2 * κ) * |x|)) atTop (𝓝 0) := by
          simpa using ((tendsto_tsum_picardTerm_tail α lam T C₀ κ 1 0).pow 2).mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Real.exp ((2 * κ) * |x|)) atTop (𝓝 _))
        exact le_antisymm
          (le_of_tendsto_of_tendsto tendsto_const_nhds hts (Eventually.of_forall hle))
          (integral_nonneg fun _ ↦ sq_nonneg _)
      have hsub_sq : Integrable (fun ω ↦ (X_lim 0 x ω - z₀ x) ^ 2) μ := hmem.integrable_sq
      rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsub_sq] at hint0
      filter_upwards [hint0] with ω hω; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    filter_upwards [h_ae0] with ω hω; simp [N_lim, hω]
  obtain ⟨N_sol, hN_sol_m, hN_sol_0, hN_sol_ae⟩ :=
    exists_measurable_continuous_modification_Icc_zero_init hT (p := 12) (q₁ := 3) (q₂ := 6)
      (by norm_num) (by norm_num) (by norm_num) hN_meas hN_hint
      (fun R _ ↦ mild_limit_increment_pow_12_le hJ hα hT lam hκ Z_seq hZ_inv hZ_step hX_conv R)
      hN_0
  let Z_sol : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ caloricFlowPath hα hz₀ + N_sol ω
  have hZ_sol_m : Measurable Z_sol := measurable_add_const_Icc hN_sol_m (caloricFlowPath hα hz₀)
  have hZ_sol_ae : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_sol ω t x) =ᵐ[μ] X_lim t.1 x :=
    fun t x ↦ by
      filter_upwards [hN_sol_ae t x] with ω hω
      simpa [Z_sol, N_lim] using congrArg (caloricFlow α z₀ t.1 x + ·) hω
  have hZ_sol_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z_sol ω t x) =ᵐ[μ] Y := fun t x ↦ by
    have hZ_seq_mem : ∀ n, MemLp (fun ω ↦ Z_seq n ω t x) 2 μ := fun n ↦
      (hZ_inv n).2.2.2.1 t x |>.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 12)
    have hZ_sol_mem : MemLp (fun ω ↦ Z_sol ω t x) 2 μ :=
      (hX_conv (by norm_num : 1 ≤ 1) t x).1.ae_eq (hZ_sol_ae t x).symm
    have heq_int : ∀ n, ∫ ω, (Z_seq n ω t x - Z_sol ω t x) ^ 2 ∂μ ≤
        (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2 * Real.exp ((2 * κ) * |x|) := fun n ↦ by
      have hae : (fun ω ↦ Z_seq n ω t x - Z_sol ω t x) =ᵐ[μ]
          fun ω ↦ Z_seq n ω t x - X_lim t.1 x ω := by
        filter_upwards [hZ_sol_ae t x] with ω hω; rw [hω]
      rw [← lpSqNorm_one μ, lpSqNorm_congr_ae 1 hae]
      exact (hX_conv (by norm_num : 1 ≤ 1) t x).2.2.2 n
    have hts : Tendsto (fun n ↦ (∑' k, picardTerm α lam T C₀ κ 1 (n + k)) ^ 2 *
        Real.exp ((2 * κ) * |x|)) atTop (𝓝 0) := by
      simpa using ((tendsto_tsum_picardTerm_tail α lam T C₀ κ 1 0).pow 2).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Real.exp ((2 * κ) * |x|)) atTop (𝓝 _))
    have htend : Tendsto (fun n ↦ ∫ ω, (Z_seq n ω t x - Z_sol ω t x) ^ 2 ∂μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hts
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) heq_int
    have hmeas_tend : TendstoInMeasure μ (fun n ω ↦ Z_seq n ω t x) atTop
        (fun ω ↦ Z_sol ω t x) := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      have hε2_pos : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
      have h_bound (n : ℕ) : μ {ω | ε ≤ dist (Z_seq n ω t x) (Z_sol ω t x)} ≤
          ENNReal.ofReal (∫ ω, (Z_seq n ω t x - Z_sol ω t x) ^ 2 ∂μ) /
            ENNReal.ofReal (ε ^ 2) := by
        let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((Z_seq n ω t x - Z_sol ω t x) ^ 2)
        have hg_meas : AEMeasurable g μ :=
          (((hZ_seq_mem n).sub hZ_sol_mem).aestronglyMeasurable.aemeasurable.pow_const
            2).ennreal_ofReal
        have hg_eq : ∫⁻ ω, g ω ∂μ =
            ENNReal.ofReal (∫ ω, (Z_seq n ω t x - Z_sol ω t x) ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((hZ_seq_mem n).sub hZ_sol_mem).integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
        have hsub : {ω | ε ≤ dist (Z_seq n ω t x) (Z_sol ω t x)} ⊆
            {ω | ENNReal.ofReal (ε ^ 2) ≤ g ω} := by
          intro ω hω
          rw [mem_ofPred_eq, Real.dist_eq] at hω
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : ε ^ 2 ≤ |Z_seq n ω t x - Z_sol ω t x| ^ 2 := by nlinarith
          simpa only [sq_abs] using hsq
        refine (measure_mono hsub).trans ?_
        have hmk := meas_ge_le_lintegral_div hg_meas hε2_pos.ne' ENNReal.ofReal_ne_top
        rwa [hg_eq] at hmk
      have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (Z_seq n ω t x - Z_sol ω t x) ^ 2 ∂μ) /
          ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
        simp_rw [div_eq_mul_inv]
        have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend)
          (Or.inr (ENNReal.inv_ne_top.mpr hε2_pos.ne'))
        simpa [ENNReal.ofReal_zero] using ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ bot_le) h_bound
    obtain ⟨ns, _, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
    choose Y_seq hY_meas hY_ae using fun n ↦ (hZ_inv n).2.1 t x
    have hae_eq : ∀ᵐ ω ∂μ, ∀ k : ℕ, Z_seq (ns k) ω t x = Y_seq (ns k) ω :=
      ae_all_iff.mpr fun k ↦ hY_ae (ns k)
    let Y : Ω → ℝ := fun ω ↦ (limsup (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop).toReal
    have hY_m : Measurable[ℱ t.1] Y :=
      measurable_ereal_toReal.comp (Measurable.limsup fun k ↦
        measurable_coe_real_ereal.comp (hY_meas (ns k)))
    refine ⟨Y, hY_m, ?_⟩
    filter_upwards [hns_ae, hae_eq] with ω hω_lim hω_eq
    have h_ereal : Tendsto (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop (𝓝 (Z_sol ω t x : EReal)) :=
      EReal.tendsto_coe.mpr (hω_lim.congr hω_eq)
    simp only [Y, h_ereal.limsup_eq, EReal.toReal_coe]
  have hZ_sol_moments : ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ),
      ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        MemLp (fun ω ↦ Z_sol ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        ∫ ω, |Z_sol ω t x| ^ (2 * p) ∂μ ≤ C_p * Real.exp (2 * p * κ * |x|) := fun p hp ↦ by
    refine ⟨((picardM0 α T C₀ κ + ∑' k, picardTerm α lam T C₀ κ p k) ^ 2) ^ p,
      pow_nonneg (sq_nonneg _) _, fun t x ↦ ⟨(hX_conv hp t x).1.ae_eq (hZ_sol_ae t x).symm, ?_⟩⟩
    rw [integral_abs_pow_eq_lpSqNorm_pow hp, lpSqNorm_congr_ae p (hZ_sol_ae t x)]
    have h1 := pow_le_pow_left₀ (lpSqNorm_nonneg μ p _) (hX_conv hp t x).2.2.1 p
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    refine h1.trans_eq ?_; congr 2; ring
  have hZ_sol_gr : HasExpGrowthBound μ T Z_sol := by
    obtain ⟨C1, hC1, hbd1⟩ := hZ_sol_moments 1 (by norm_num)
    refine ⟨C1, hC1, 2 * κ, by positivity, fun t x ↦ ?_⟩
    obtain ⟨hm, hi⟩ := hbd1 t x
    exact ⟨by simpa using hm, by simpa [sq_abs, mul_assoc] using hi⟩
  have hZ_sol_init : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (ω : Ω) (x : ℝ), Z_sol ω ⟨0, h0⟩ x = z₀ x :=
    fun h0 ω x ↦ by
      have heq : (⟨0, h0⟩ : Icc (0 : ℝ) T) = ⟨0, left_mem_Icc.mpr hT⟩ := rfl
      simp [Z_sol, heq, hN_sol_0 ω x]
  exact ⟨Z_sol, ⟨hZ_sol_m, hZ_sol_ad, hZ_sol_gr, hZ_sol_init,
    fun t ht x ↦ mild_limit_eq_duhamel hJ hα hT lam hκ Z_seq hZ_inv hZ_step hX_conv
      hZ_sol_m hZ_sol_ae hZ_sol_ad hZ_sol_gr t ht x⟩, κ, hκ, hZ_sol_moments⟩

/-! ### standard Lean axioms Caloric Base Case and Universe-Polymorphic Canonical Existence -/

/-- **standard Lean axioms Caloric Base Case** ($\lambda = 0$, arbitrary $z_0 \in
C(\mathbb{R})$ with
`HasSubexpGrowth z₀`): the deterministic caloric flow `caloricFlowPath hα hz₀` solves the
whole-line mild SHE on any `IsLineWalshIntegralFor μ ℱ T W J`. -/
theorem isWholeLineMildSheSolution_zero_coupling_caloric {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {α : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    IsWholeLineMildSheSolution μ ℱ T J α 0 z₀ (fun _ ↦ caloricFlowPath hα hz₀) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C₀, hC₀, κ, hκ, hz₀_bd⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  have hgr : HasExpGrowthBound μ T (fun _ : Ω ↦ caloricFlowPath hα hz₀) := by
    refine ⟨(2 * C₀ * Real.exp (α * κ ^ 2 * max T 0 / 2)) ^ 2, sq_nonneg _, 2 * κ, by positivity,
      fun t x ↦ ⟨memLp_const _, ?_⟩⟩
    simp only [caloricFlowPath_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact caloricFlow_sq_bound hα hC₀ hκ hz₀_bd ⟨t.1, ⟨t.2.1, t.2.2.trans (le_max_left T 0)⟩⟩ x
  refine ⟨measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩, hgr,
    fun _ _ x ↦ by simp, fun t ht x ↦
    ⟨by rw [lineSheMildIntegrand_zero_coupling]; exact isLinePredictableWalshIntegrand_zero _ _ T,
      ?_⟩⟩
  rw [lineSheMildIntegrand_zero_coupling]
  filter_upwards [hJ.map_zero_ae_eq] with ω hω
  simp only [hω, Pi.zero_apply, add_zero, caloricFlowPath_apply, caloricFlow_of_pos ht]

/-- **Universe-Polymorphic Canonical Existence of Whole-Line Mild SHE Solutions**: for every
`α > 0`, `lam : ℝ`, `T > 0`, and continuous `z₀ : C(ℝ, ℝ)` with `HasSubexpGrowth z₀`, there
exists a space-time white noise, Walsh stochastic integral, and continuous mild SHE solution in
universe `u`. -/
theorem exists_canonical_isWholeLineMildSheSolution.{u} (α lam T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (z₀ : C(ℝ, ℝ)) (hz₀ : HasSubexpGrowth z₀) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z := by
  obtain ⟨Ω, _, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} T
  obtain ⟨Z, hZ, _⟩ := exists_isWholeLineMildSheSolution hT.le hJ hα lam hz₀
  exact ⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩

/-- **standard Lean axioms Nontrivial Witness** ($\lambda = 1$, $z_0(x) = e^x$): there exists a
`[Nontrivial]`
probability space carrying a causal space-time white noise, Walsh integral, and global mild SHE
solution with `HasSubexpGrowth` initial datum $e^x$. -/
theorem exists_canonical_isWholeLineMildSheSolution_nontrivial.{u} (α T : ℝ) (hα : 0 < α)
    (hT : 0 < T) :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsWholeLineMildSheSolution μ ℱ T J α 1 ⟨Real.exp, Real.continuous_exp⟩ Z := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} T
  have hz₀ : HasSubexpGrowth (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)) :=
    (hasSubexpGrowth_iff _).mpr ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ by
      simp only [ContinuousMap.coe_mk, one_mul, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_abs_self x)⟩
  obtain ⟨Z, hZ, _⟩ := exists_isWholeLineMildSheSolution hT.le hJ hα 1 hz₀
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩

end PicardIteration

end ProbabilityTheory.SheCore
