module

public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.Analysis.MellinTransform.Differential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Smoothed Divisor-Character Sums and Mellin Inversion Representation

Defines the smoothed divisor-character sum
`DirichletCharacter.smoothedDivisorSum χ W N = ∑' n ≥ 1, (∑ d ∈ n.divisors, χ d) * W (n / N)`,
proves its algebraic rules and finite-sum reductions for dyadically supported weights, and
establishes its Mellin inversion representation along the vertical line `Re s = 2`.

## Main declarations

* `DirichletCharacter.smoothedDivisorSum`, `DirichletCharacter.smoothedDivisorSum_def`,
  `DirichletCharacter.smoothedDivisorSum_zero_right`,
  `DirichletCharacter.smoothedDivisorSum_const_smul_right`,
  `DirichletCharacter.smoothedDivisorSum_neg_right`,
  `DirichletCharacter.smoothedDivisorSum_eq_sum_Icc`,
  `DirichletCharacter.smoothedDivisorSum_eq_sum_Icc_half`: smoothed divisor-character sum
  definition, algebraic rules, and finite-sum reductions under dyadic support `[1 / 2, 1]`.
* `DirichletCharacter.differentiable_mellin_ofReal`,
  `DirichletCharacter.mellin_ofReal_one`,
  `DirichletCharacter.exists_norm_mellin_vertical_le`,
  `DirichletCharacter.smoothedDivisorSum_eq_mellinInv_two`: entire Mellin transform, evaluation at
  `s = 1`, uniform vertical rapid decay, and Mellin inversion representation along `Re s = 2`.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ContDiff LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Smoothed divisor-character sum definition and finite-sum reductions -/

/-- Smoothed divisor-character sum
`∑_{n ≥ 1} (∑_{d ∣ n} χ(d)) * W(n / N)` for a Dirichlet character `χ` modulo `q`,
real weight `W : ℝ → ℝ`, and scale `N : ℝ`. -/
noncomputable def smoothedDivisorSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℝ) (N : ℝ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n then (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) else 0

/-- Definitional unfolding of `DirichletCharacter.smoothedDivisorSum`. -/
theorem smoothedDivisorSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℝ) :
    smoothedDivisorSum χ W N =
      ∑' n : ℕ, if 1 ≤ n then (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) else 0 :=
  rfl

/-- `DirichletCharacter.smoothedDivisorSum` vanishes when the weight function is `0`. -/
@[simp, grind =]
theorem smoothedDivisorSum_zero_right {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℝ) :
    smoothedDivisorSum χ 0 N = 0 := by
  simp [smoothedDivisorSum_def]

/-- Real scalar multiplication on the weight factors out of `DirichletCharacter.smoothedDivisorSum`.
-/
@[simp]
theorem smoothedDivisorSum_const_smul_right {q : ℕ} (χ : DirichletCharacter ℂ q)
    (c : ℝ) (W : ℝ → ℝ) (N : ℝ) :
    smoothedDivisorSum χ (c • W) N = (c : ℂ) * smoothedDivisorSum χ W N := by
  simp only [smoothedDivisorSum_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> ring

/-- Negating the weight negates `DirichletCharacter.smoothedDivisorSum`. -/
@[simp]
theorem smoothedDivisorSum_neg_right {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℝ) :
    smoothedDivisorSum χ (-W) N = -smoothedDivisorSum χ W N := by
  simpa using smoothedDivisorSum_const_smul_right χ (-1) W N

/-- When `Function.support W ⊆ Set.Icc (1 / 2) 1` and `0 < N`, `smoothedDivisorSum χ W N`
truncates to the finite sum over `Finset.Icc 1 ⌊N⌋₊`. -/
theorem smoothedDivisorSum_eq_sum_Icc {q : ℕ} (χ : DirichletCharacter ℂ q)
    {W : ℝ → ℝ} (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) {N : ℝ} (hN : 0 < N) :
    smoothedDivisorSum χ W N =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) := by
  rw [smoothedDivisorSum_def, tsum_eq_sum (s := Finset.Icc 1 ⌊N⌋₊)]
  · exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left (Finset.mem_Icc.mp hn).1]
  · intro n hn
    split_ifs with hn1
    · have hlt : ⌊N⌋₊ < n := by
        rw [Finset.mem_Icc, not_and_or] at hn
        rcases hn with h | h
        · exact absurd hn1 h
        · exact not_le.mp h
      have h1lt : 1 < (n : ℝ) / N := (one_lt_div hN).mpr ((Nat.floor_lt hN.le).mp hlt)
      rw [Function.notMem_support.mp (fun hm ↦ not_le_of_gt h1lt (hsupp hm).2),
        Complex.ofReal_zero, mul_zero]
    · rfl

/-- Dyadic lower-cutoff refinement of `smoothedDivisorSum_eq_sum_Icc` over
`Finset.Icc ⌈N / 2⌉₊ ⌊N⌋₊`. -/
theorem smoothedDivisorSum_eq_sum_Icc_half {q : ℕ} (χ : DirichletCharacter ℂ q)
    {W : ℝ → ℝ} (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) {N : ℝ} (hN : 0 < N) :
    smoothedDivisorSum χ W N =
      ∑ n ∈ Finset.Icc ⌈N / 2⌉₊ ⌊N⌋₊, (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) := by
  rw [smoothedDivisorSum_eq_sum_Icc χ hsupp hN]
  refine (Finset.sum_subset (fun n hn ↦ ?_) fun n hn hnot ↦ ?_).symm
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    have hceil1 : 1 ≤ ⌈N / 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact Finset.mem_Icc.mpr ⟨hceil1.trans hlo, hhi⟩
  · have hlt : n < ⌈N / 2⌉₊ := by
      have hmem := Finset.mem_Icc.mp hn
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with h | h
      · exact not_le.mp h
      · exact absurd hmem.2 h
    have hnlt : (n : ℝ) < N / 2 := by
      have hceil : (⌈N / 2⌉₊ : ℝ) < N / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (⌈N / 2⌉₊ : ℝ) := Nat.cast_le.mpr hlt
      push_cast at hn1; linarith
    have hdivlt : (n : ℝ) / N < 1 / 2 := (div_lt_iff₀ hN).mpr (by linarith)
    rw [Function.notMem_support.mp (fun hm ↦ not_le_of_gt hdivlt (hsupp hm).1),
      Complex.ofReal_zero, mul_zero]

/-! ### Section 2: Divisor-count bound and `Re s = 2` Dirichlet series representation -/

private lemma card_divisors_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := by
  set k : ℕ := ⌊Real.sqrt n⌋₊
  have hsub : n.divisors ⊆ Finset.Icc 1 k ∪ (Finset.Icc 1 k).image (n / ·) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hdk : d ≤ k
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hdk⟩)
    · have hkd : k + 1 ≤ d := Nat.lt_of_not_ge hdk
      have hsqrt_lt_d : Real.sqrt n < (d : ℝ) := by
        have h1 : Real.sqrt n < (k : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt n)
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
        push_cast at h2; linarith
      set m : ℕ := n / d
      have hmd : m * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      have hm_pos : 0 < m := by
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0, zero_mul] at hmd; omega
        · exact Nat.pos_of_ne_zero hm0
      have hnm : n / m = d := by rw [← hmd, mul_comm, Nat.mul_div_cancel _ hm_pos]
      have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n := by
        by_contra! hgt
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hmul_lt : Real.sqrt n * Real.sqrt n < (m : ℝ) * (d : ℝ) :=
          mul_lt_mul' hgt.le hsqrt_lt_d (Real.sqrt_nonneg n) (by positivity)
        have hmd_real : (m : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmd
        linarith
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, Nat.le_floor hm_le_sqrt⟩, hnm⟩)
  have hcard1 : ((Finset.Icc 1 k).card : ℝ) ≤ Real.sqrt n := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (Real.sqrt_nonneg n)
  have hcard2 : (((Finset.Icc 1 k).image (n / ·)).card : ℝ) ≤ Real.sqrt n :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hcard1
  have hunion : (n.divisors.card : ℝ) ≤
      ((Finset.Icc 1 k).card : ℝ) + (((Finset.Icc 1 k).image (n / ·)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

private lemma norm_sum_divisors_le {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ d ∈ n.divisors, χ d‖ ≤ 2 * Real.sqrt n := by
  calc ‖∑ d ∈ n.divisors, χ d‖
      ≤ ∑ d ∈ n.divisors, ‖χ d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ χ.norm_le_one d
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ 2 * Real.sqrt n := card_divisors_le_two_mul_sqrt hn

private lemma summable_divisor_char_div_sq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then ‖∑ d ∈ n.divisors, χ d‖ * (n : ℝ) ^ (-2 : ℝ) else 0) := by
  have hzeta : Summable (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hzeta
  · split_ifs <;> positivity
  · split_ifs with hn1
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpow : Real.sqrt n * (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      calc ‖∑ d ∈ n.divisors, χ d‖ * (n : ℝ) ^ (-2 : ℝ)
          ≤ (2 * Real.sqrt n) * (n : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (norm_sum_divisors_le χ hn1) (by positivity)
        _ = 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_assoc, hpow]
    · positivity

private lemma riemannZeta_mul_LFunction_eq_tsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * χ.LFunction s =
      ∑' n : ℕ, if 1 ≤ n then (∑ d ∈ n.divisors, χ d) * (n : ℂ) ^ (-s) else 0 := by
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, χ.LFunction_eq_LSeries hs]
  have h1 : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have h2 : LSeriesSummable (fun n : ℕ ↦ χ n) s := χ.LSeriesSummable_of_one_lt_re hs
  rw [← LSeries_convolution' h1 h2, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [ite_eq_left hn1, LSeries.term_of_ne_zero hn0, LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal' (f := fun u v ↦ (ArithmeticFunction.zeta u : ℂ) * χ v)]
    have hsum : ∑ d ∈ n.divisors, (ArithmeticFunction.zeta (n / d) : ℂ) * χ d =
        ∑ d ∈ n.divisors, χ d := Finset.sum_congr rfl fun d hd ↦ by
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
      simp [ArithmeticFunction.zeta_apply_ne hq_pos.ne']
    rw [hsum, div_eq_mul_inv, ← Complex.cpow_neg]

/-! ### Section 3: Mellin transform and vertical decay of smooth compactly supported weights -/

private noncomputable def ofRealWeight (W : ℝ → ℝ) (x : ℝ) : ℂ := (W x : ℂ)

private lemma contDiff_eulerHomogOp_iterate {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (eulerHomogOp^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [eulerHomogOp_iterate_succ]
    have hd : ContDiff ℝ ∞ (deriv (eulerHomogOp^[k] f)) := (contDiff_infty_iff_deriv.mp ih).2
    have hmul : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * deriv (eulerHomogOp^[k] f) t) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_id).mul hd
    have heq : (fun t : ℝ ↦ (t : ℂ) * deriv (eulerHomogOp^[k] f) t) =
        eulerHomogOp (eulerHomogOp^[k] f) := by ext t; simp [Complex.real_smul]
    rwa [← heq]

private lemma eulerHomogOp_iterate_zero_fun (k : ℕ) : eulerHomogOp^[k] (0 : ℝ → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eulerHomogOp_iterate_succ, ih, eulerHomogOp_zero]

private lemma eqOn_zero_compl_Icc_eulerHomogOp_iterate {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) (k : ℕ) :
    EqOn (eulerHomogOp^[k] (ofRealWeight W)) 0 (Set.Icc (1 / 2) 1)ᶜ := by
  have h0 : EqOn (ofRealWeight W) 0 (Set.Icc (1 / 2) 1)ᶜ := fun x hx ↦ by
    simp [ofRealWeight, Function.notMem_support.mp (fun hmem ↦ hx (hsupp hmem))]
  have heq := eulerHomogOp_iterate_congr_open k isClosed_Icc.isOpen_compl h0
  rwa [eulerHomogOp_iterate_zero_fun] at heq

private lemma mellinConvergent_eulerHomogOp_iterate {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1)
    (k : ℕ) (s : ℂ) :
    MellinConvergent (eulerHomogOp^[k] (ofRealWeight W)) s := by
  set g : ℝ → ℂ := eulerHomogOp^[k] (ofRealWeight W)
  have hg_cont : Continuous g :=
    (contDiff_eulerHomogOp_iterate (Complex.ofRealCLM.contDiff.comp hW) k).continuous
  have hg_zero : EqOn g 0 (Set.Icc (1 / 2) 1)ᶜ :=
    eqOn_zero_compl_Icc_eulerHomogOp_iterate hsupp k
  have hloc : LocallyIntegrableOn g (Set.Ioi 0) := hg_cont.locallyIntegrable.locallyIntegrableOn _
  have htop : g =O[atTop] (fun t : ℝ ↦ t ^ (-(s.re + 1))) :=
    Asymptotics.IsBigO.of_bound 0
      (Filter.Eventually.mono (eventually_gt_atTop (1 : ℝ)) fun t ht ↦ by
        have hnot : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hm ↦ by rw [Set.mem_Icc] at hm; linarith
        simp [hg_zero hnot])
  have hbot : g =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(s.re - 1))) :=
    Asymptotics.IsBigO.of_bound 0
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ by
        have hnot : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hm ↦ by
          rw [Set.mem_Icc] at hm; linarith [ht.2]
        simp [hg_zero hnot])
  exact mellinConvergent_of_isBigO_rpow hloc htop (lt_add_one _) hbot (sub_one_lt _)

/-- The Mellin transform of a smooth real weight `W` supported in `[1 / 2, 1]` is an entire
function on `ℂ`. -/
theorem differentiable_mellin_ofReal {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) :
    Differentiable ℂ (fun s : ℂ ↦ mellin (fun x : ℝ ↦ (W x : ℂ)) s) := by
  intro s
  have hloc : LocallyIntegrableOn (ofRealWeight W) (Set.Ioi 0) :=
    (Complex.ofRealCLM.continuous.comp hW.continuous).locallyIntegrable.locallyIntegrableOn _
  have htop : ofRealWeight W =O[atTop] (fun t : ℝ ↦ t ^ (-(s.re + 1))) :=
    Asymptotics.IsBigO.of_bound 0
      (Filter.Eventually.mono (eventually_gt_atTop (1 : ℝ)) fun t ht ↦ by
        simp [ofRealWeight, Function.notMem_support.mp (fun hm ↦ not_le_of_gt ht (hsupp hm).2)])
  have hbot : ofRealWeight W =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(s.re - 1))) :=
    Asymptotics.IsBigO.of_bound 0
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ by
        simp [ofRealWeight, Function.notMem_support.mp (fun hm ↦ not_le_of_gt ht.2 (hsupp hm).1)])
  exact mellin_differentiableAt_of_isBigO_rpow hloc htop (lt_add_one _) hbot (sub_one_lt _)

/-- Evaluation of the Mellin transform of a real weight `W` supported in `[1 / 2, 1]` at `s = 1`
as the integral `∫ x : ℝ, W x`. -/
theorem mellin_ofReal_one {W : ℝ → ℝ} (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) :
    mellin (fun x : ℝ ↦ (W x : ℂ)) 1 = ((∫ x : ℝ, W x : ℝ) : ℂ) := by
  rw [mellin]
  have heq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • (W t : ℂ))
      (fun t : ℝ ↦ (W t : ℂ)) (Set.Ioi 0) := fun t _ ↦ by simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  · exact integral_ofReal
  · intro t ht
    rw [Set.mem_Ioi, not_lt] at ht
    have hnot : t ∉ Function.support W := fun hm ↦ by have := (hsupp hm).1; linarith
    rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]

private lemma mellinL1Norm_eulerHomogOp_iterate_le_on_Icc {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) (a : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, a ≤ σ →
      mellinL1Norm (eulerHomogOp^[k] (ofRealWeight W)) σ ≤ B := by
  set g : ℝ → ℂ := eulerHomogOp^[k] (ofRealWeight W)
  have hg_cont : Continuous g :=
    (contDiff_eulerHomogOp_iterate (Complex.ofRealCLM.contDiff.comp hW) k).continuous
  have hg_zero : EqOn g 0 (Set.Icc (1 / 2) 1)ᶜ :=
    eqOn_zero_compl_Icc_eulerHomogOp_iterate hsupp k
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  set K : ℝ := ((1 / 2 : ℝ) ^ (a - 1) + 1) * max M 0
  refine ⟨K, by positivity, fun σ hσ ↦ ?_⟩
  rw [mellinL1Norm_def]
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * ‖g t‖) (Set.Ioi 0) := by
    simpa [IntegrableOn] using (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
      hg_cont.aestronglyMeasurable (s := σ)).1 (mellinConvergent_eulerHomogOp_iterate hW hsupp k σ)
  have hsplit :
      (∫ t : ℝ in Set.Ioi 0, t ^ (σ - 1) * ‖g t‖) =
        (∫ t : ℝ in Set.Ioc 0 1, t ^ (σ - 1) * ‖g t‖) +
          (∫ t : ℝ in Set.Ioi 1, t ^ (σ - 1) * ‖g t‖) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_lhs.mono_set Set.Ioc_subset_Ioi_self)
        (hint_lhs.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h_tail : (∫ t : ℝ in Set.Ioi 1, t ^ (σ - 1) * ‖g t‖) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [Set.mem_Ioi] at ht
      have hnot : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hmem ↦ by rw [Set.mem_Icc] at hmem; linarith
      simp [hg_zero hnot]
  have hdom : IntegrableOn (fun _ : ℝ ↦ K) (Set.Ioc 0 1) :=
    integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)
  have hle_ioc :
      (∫ t : ℝ in Set.Ioc 0 1, t ^ (σ - 1) * ‖g t‖) ≤ ∫ _ : ℝ in Set.Ioc 0 1, K := by
    refine setIntegral_mono_on (hint_lhs.mono_set Set.Ioc_subset_Ioi_self) hdom
      measurableSet_Ioc fun t _ ↦ ?_
    by_cases ht1 : t ∈ Set.Icc (1 / 2 : ℝ) 1
    · have ht1' := Set.mem_Icc.mp ht1
      have ht_pos : (0 : ℝ) < t := by linarith [ht1'.1]
      have hpow_le : t ^ (σ - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) + 1 := by
        rcases le_total 0 (σ - 1) with h0 | h0
        · have h1 : t ^ (σ - 1) ≤ 1 := Real.rpow_le_one ht_pos.le ht1'.2 h0
          linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (a - 1)]
        · have h1 : t ^ (σ - 1) ≤ (1 / 2 : ℝ) ^ (σ - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) ht1'.1 h0
          have h2 : (1 / 2 : ℝ) ^ (σ - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
              (by linarith)
          linarith
      exact mul_le_mul hpow_le ((hM t ht1).trans (le_max_left M 0)) (norm_nonneg _) (by positivity)
    · rw [hg_zero ht1, Pi.zero_apply, norm_zero, mul_zero]; positivity
  have hint_K : (∫ _ : ℝ in Set.Ioc 0 1, K) = K := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  linarith

/-- Rapid vertical decay `(1 + |t|) ^ k * ‖mellin W (σ + t * I)‖ ≤ C` uniformly on half-planes
`a ≤ σ` for every smooth real weight `W` supported in `[1 / 2, 1]` and every order `k : ℕ`. -/
theorem exists_norm_mellin_vertical_le {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) (a : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, a ≤ σ → ∀ t : ℝ,
      (1 + |t|) ^ k *
        ‖mellin (fun x : ℝ ↦ (W x : ℂ)) ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  obtain ⟨B₀, _, hbd₀⟩ := mellinL1Norm_eulerHomogOp_iterate_le_on_Icc hW hsupp a 0
  obtain ⟨B_k, _, hbd_k⟩ := mellinL1Norm_eulerHomogOp_iterate_le_on_Icc hW hsupp a k
  refine ⟨2 ^ k * (B₀ + B_k) + 1, by positivity, fun σ hσ t ↦ ?_⟩
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have him : |t| ≤ ‖z‖ := by
    have hzim : z.im = t := by simp [z]
    rw [← hzim]; exact Complex.abs_im_le_norm z
  have h1t : (1 + |t|) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
    have h1 : 1 + |t| ≤ 2 * max 1 ‖z‖ := by
      have hmax1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
      have hmax2 : |t| ≤ max 1 ‖z‖ := him.trans (le_max_right 1 ‖z‖)
      linarith
    have h2 : (max 1 ‖z‖) ^ k ≤ 1 + ‖z‖ ^ k := by
      rcases le_total 1 ‖z‖ with hz1 | hz1
      · rw [max_eq_right hz1]; linarith
      · rw [max_eq_left hz1, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
    calc (1 + |t|) ^ k ≤ (2 * max 1 ‖z‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = 2 ^ k * (max 1 ‖z‖) ^ k := mul_pow 2 (max 1 ‖z‖) k
      _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h0_le : ‖mellin (ofRealWeight W) z‖ ≤ B₀ := by
    have h := norm_mellin_le_mellinL1Norm (ofRealWeight W) z
    have hzre : z.re = σ := by simp [z]
    rw [hzre] at h; exact h.trans (hbd₀ σ hσ)
  have hk_le : ‖z‖ ^ k * ‖mellin (ofRealWeight W) z‖ ≤ B_k := by
    have hdiff : ∀ j < k, DifferentiableOn ℝ (eulerHomogOp^[j] (ofRealWeight W)) (Set.Ioi 0) :=
      fun j _ ↦ (contDiff_eulerHomogOp_iterate (Complex.ofRealCLM.contDiff.comp hW)
        j).differentiable (by simp) |>.differentiableOn
    have hconv : ∀ j ≤ k, MellinConvergent (eulerHomogOp^[j] (ofRealWeight W)) σ :=
      fun j _ ↦ mellinConvergent_eulerHomogOp_iterate hW hsupp j σ
    exact (norm_pow_mul_norm_mellin_vertical_le hdiff hconv t).trans (hbd_k σ hσ)
  calc (1 + |t|) ^ k * ‖mellin (ofRealWeight W) z‖
      ≤ 2 ^ k * (1 + ‖z‖ ^ k) * ‖mellin (ofRealWeight W) z‖ :=
        mul_le_mul_of_nonneg_right h1t (norm_nonneg _)
    _ = 2 ^ k * (‖mellin (ofRealWeight W) z‖ + ‖z‖ ^ k * ‖mellin (ofRealWeight W) z‖) := by ring
    _ ≤ 2 ^ k * (B₀ + B_k) := by gcongr
    _ ≤ 2 ^ k * (B₀ + B_k) + 1 := by linarith

private lemma mellinInv_mellin_ofReal {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1)
    (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin (ofRealWeight W)) x = (W x : ℂ) := by
  have hdiff0 : DifferentiableOn ℝ (ofRealWeight W) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp hW).differentiable (by simp) |>.differentiableOn
  have hdiff1 : DifferentiableOn ℝ (eulerHomogOp (ofRealWeight W)) (Set.Ioi 0) :=
    (contDiff_eulerHomogOp_iterate (Complex.ofRealCLM.contDiff.comp hW) 1).differentiable
      (by simp) |>.differentiableOn
  exact mellinInv_mellin_eq_of_eulerHomogOp_two hdiff0 hdiff1
    (mellinConvergent_eulerHomogOp_iterate hW hsupp 0 σ)
    (mellinConvergent_eulerHomogOp_iterate hW hsupp 1 σ)
    (mellinConvergent_eulerHomogOp_iterate hW hsupp 2 σ) hx

/-- Mellin inversion representation of `DirichletCharacter.smoothedDivisorSum` along the
vertical line `Re s = 2` for `0 < N` and any smooth real weight `W` supported in `[1 / 2, 1]`. -/
theorem smoothedDivisorSum_eq_mellinInv_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) {N : ℝ} (hN : 0 < N) :
    smoothedDivisorSum χ W N =
      mellinInv 2
        (fun s : ℂ ↦ riemannZeta s * χ.LFunction s *
          mellin (fun x : ℝ ↦ (W x : ℂ)) s) (1 / N) := by
  set Φ : ℂ → ℂ := fun s ↦ mellin (ofRealWeight W) s
  set g : ℕ → ℝ → ℂ := fun n t ↦
    if 1 ≤ n then
      (∑ d ∈ n.divisors, χ d) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
        ((1 / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) * Φ ((2 : ℂ) + (t : ℂ) * I)
    else 0
  have hΦ_diff : Differentiable ℂ Φ := differentiable_mellin_ofReal hW hsupp
  obtain ⟨C₂, _, hΦ₂⟩ := exists_norm_mellin_vertical_le hW hsupp 2 2
  have hΦ_int : Integrable (fun t : ℝ ↦ Φ ((2 : ℂ) + (t : ℂ) * I)) := by
    refine (integrable_inv_one_add_sq.const_mul C₂).mono'
      (hΦ_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (hΦ₂ 2 le_rfl t)
  have h_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := fun n ↦ by
    by_cases hn1 : 1 ≤ n
    · have hcont : Continuous (g n) := by
        simp only [g, hn1, ↓reduceIte]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN0 : ((1 / N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) := by fun_prop
        exact (((continuous_const.mul (hline.neg.const_cpow (Or.inl hn0))).mul
          (hline.neg.const_cpow (Or.inl hN0))).mul (hΦ_diff.continuous.comp hline))
      exact hcont.aestronglyMeasurable
    · simp only [g, hn1, ↓reduceIte]; exact aestronglyMeasurable_zero
  have h_lintegral : (∑' n : ℕ, ∫⁻ t : ℝ, ‖g n t‖ₑ ∂volume) ≠ ⊤ := by
    let cN : ℝ := (1 / N : ℝ) ^ (-2 : ℝ) * ∫ t : ℝ, ‖Φ ((2 : ℂ) + (t : ℂ) * I)‖
    have h_summ : Summable (fun n : ℕ ↦
        (if 1 ≤ n then ‖∑ d ∈ n.divisors, χ d‖ * (n : ℝ) ^ (-2 : ℝ) else 0) * cN) :=
      (summable_divisor_char_div_sq χ).mul_right cN
    have h_le : ∀ n : ℕ, ∫⁻ t : ℝ, ‖g n t‖ₑ ∂volume ≤
        ENNReal.ofReal
          ((if 1 ≤ n then ‖∑ d ∈ n.divisors, χ d‖ * (n : ℝ) ^ (-2 : ℝ) else 0) * cN) := by
      intro n
      by_cases hn1 : 1 ≤ n
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have h1N_pos : (0 : ℝ) < 1 / N := by positivity
        let a_n : ℝ := ‖∑ d ∈ n.divisors, χ d‖ * (n : ℝ) ^ (-2 : ℝ) * (1 / N : ℝ) ^ (-2 : ℝ)
        have ha_n_nn : 0 ≤ a_n := by positivity
        have h_eq_norm : (fun t : ℝ ↦ ‖g n t‖ₑ) =
            fun t : ℝ ↦ ENNReal.ofReal a_n * ‖Φ ((2 : ℂ) + (t : ℂ) * I)‖ₑ := by
          ext t
          simp only [g, hn1, ↓reduceIte, ← ofReal_norm, norm_mul]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos h1N_pos]
          simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero]
          rw [← ENNReal.ofReal_mul ha_n_nn]
        rw [h_eq_norm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_norm_eq_lintegral_eNorm hΦ_int, ← ENNReal.ofReal_mul ha_n_nn]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [hn1, ↓reduceIte, a_n, cN]; ring
      · simp [g, hn1]
    exact ne_top_of_le_ne_top h_summ.tsum_ofReal_ne_top (tsum_le_tsum h_le)
  have h_tsum_int : (∫ t : ℝ, ∑' n : ℕ, g n t) = ∑' n : ℕ, ∫ t : ℝ, g n t :=
    integral_tsum h_meas h_lintegral
  have h_term_eq : ∀ n : ℕ,
      (1 / (2 * Real.pi)) • (∫ t : ℝ, g n t) =
        if 1 ≤ n then (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) else 0 := by
    intro n
    by_cases hn1 : 1 ≤ n
    · simp only [g, hn1, ↓reduceIte]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1N_nn : (0 : ℝ) ≤ 1 / N := by positivity
      have hnN_pos : (0 : ℝ) < (n : ℝ) / N := by positivity
      have h_int_rew : (∫ t : ℝ, (∑ d ∈ n.divisors, χ d) *
          (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          ((1 / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) * Φ ((2 : ℂ) + (t : ℂ) * I)) =
          (∑ d ∈ n.divisors, χ d) * ∫ t : ℝ,
            (((n : ℝ) / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) •
              Φ ((2 : ℂ) + (t : ℂ) * I) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hcp : (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            ((1 / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) =
            (((n : ℝ) / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) := by
          rw [← Complex.ofReal_natCast, ← Complex.mul_cpow_ofReal_nonneg hn_nn h1N_nn,
            ← Complex.ofReal_mul, mul_one_div]
        simp only [smul_eq_mul]; rw [mul_assoc (∑ d ∈ n.divisors, χ d), hcp, ← mul_assoc]
      rw [h_int_rew, Complex.real_smul,
        show (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((∑ d ∈ n.divisors, χ d) * ∫ t : ℝ,
            (((n : ℝ) / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) •
              Φ ((2 : ℂ) + (t : ℂ) * I))) =
          (∑ d ∈ n.divisors, χ d) *
            ((1 / (2 * Real.pi)) • ∫ t : ℝ,
              (((n : ℝ) / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) •
                Φ ((2 : ℂ) + (t : ℂ) * I)) by rw [Complex.real_smul]; ring]
      change (∑ d ∈ n.divisors, χ d) * mellinInv 2 Φ ((n : ℝ) / N) = _
      rw [mellinInv_mellin_ofReal hW hsupp 2 hnN_pos]
    · simp [g, hn1]
  have h_summ_int : Summable (fun n : ℕ ↦ ∫ t : ℝ, g n t) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦
        if 1 ≤ n then ‖(2 * Real.pi : ℂ) *
          ((∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ))‖ else 0) ?_ ?_
    · refine summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊N⌋₊) fun n hn ↦ ?_
      split_ifs with hn1
      · have hlt : ⌊N⌋₊ < n := by
          rw [Finset.mem_Icc, not_and_or] at hn
          rcases hn with h | h
          · exact absurd hn1 h
          · exact not_le.mp h
        have h1lt : 1 < (n : ℝ) / N := (one_lt_div hN).mpr ((Nat.floor_lt hN.le).mp hlt)
        simp [Function.notMem_support.mp (fun hm ↦ not_le_of_gt h1lt (hsupp hm).2)]
      · rfl
    · filter_upwards with n
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h_eq := h_term_eq n
      rw [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat] at h_eq
      split_ifs with hn1
      · rw [ite_eq_left hn1] at h_eq
        have h_int_eq : (∫ t : ℝ, g n t) =
            (2 * Real.pi : ℂ) * ((∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ)) := by
          calc (∫ t : ℝ, g n t)
              = (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, g n t) := by
                  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
            _ = (2 * Real.pi : ℂ) * ((∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ)) := by
                  rw [h_eq]
        rw [h_int_eq]
      · simp [g, hn1]
  rw [smoothedDivisorSum_def]
  have h_sum_rew : (∑' n : ℕ, if 1 ≤ n then
        (∑ d ∈ n.divisors, χ d) * (W ((n : ℝ) / N) : ℂ) else 0) =
      ∑' n : ℕ, (1 / (2 * Real.pi)) • (∫ t : ℝ, g n t) :=
    tsum_congr fun n ↦ (h_term_eq n).symm
  rw [h_sum_rew, h_summ_int.tsum_const_smul (1 / (2 * Real.pi)), ← h_tsum_int, mellinInv]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have h_inner : (∑' n : ℕ, if 1 ≤ n then
      (∑ d ∈ n.divisors, χ d) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) else 0) =
      riemannZeta ((2 : ℂ) + (t : ℂ) * I) * χ.LFunction ((2 : ℂ) + (t : ℂ) * I) :=
    (riemannZeta_mul_LFunction_eq_tsum χ (by simp : (1 : ℝ) < ((2 : ℂ) + (t : ℂ) * I).re)).symm
  have h_g_eq : (fun n : ℕ ↦ g n t) = fun n : ℕ ↦
      (if 1 ≤ n then (∑ d ∈ n.divisors, χ d) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) else 0) *
        (((1 / N : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) * Φ ((2 : ℂ) + (t : ℂ) * I)) := by
    ext n; dsimp only [g]; split_ifs <;> ring
  rw [h_g_eq, tsum_mul_right, h_inner, smul_eq_mul]
  simp only [Complex.ofReal_ofNat]
  rw [mul_left_comm (riemannZeta _ * χ.LFunction _)]
  rfl

end DirichletCharacter
