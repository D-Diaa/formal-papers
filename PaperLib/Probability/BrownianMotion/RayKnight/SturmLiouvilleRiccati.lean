module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Sturm–Liouville Riccati Potentials and Bounded Zero-Drift Itô Expectations

This module provides two analytical pillars for the Laplace-functional proof of the continuous-time
First Ray–Knight Theorem:

1. **Volterra Sturm–Liouville and Riccati ODE solver
   (`ProbabilityTheory.exists_sturmLiouville_riccati`)**:
   for every `a > 0` and compactly supported `C¹` nonnegative potential `ψ : ℝ → ℝ` supported in
   `(0, a)`, constructs a `C²` solution `h : ℝ → ℝ` to `h'' = 2 ψ h` with `h(a) = 1`, `h'(a) = 0`,
   `1 ≤ h(y)`, and `h(y) ≤ h(0)` for `y ≥ 0`, together with its logarithmic Riccati transform
   `β = h' / (2 h)` satisfying `β' + 2 β^2 = ψ`, `β ≤ 0`, `β(a) = 0`, and
   `exp (-∫_0^a β(s) ds) = √(h(0))`.
2. **Continuous Brownian Itô process algebra and bounded zero-drift expectation**:
   proves `IsItoProcess.const_mul`, `IsItoProcess.sq`, `IsItoProcess.mul_process`,
   `IsItoProcess.timeIntegral_of_continuous`, `IsItoProcess.deterministic_of_contDiff`, and
   `IsItoProcess.integral_eq_integral_zero_of_bdd`.

## Main declarations

* `ProbabilityTheory.exists_sturmLiouville_riccati`: Volterra Sturm–Liouville and Riccati existence
  and positivity bounds for `ψ ∈ C¹_c((0, a))`, `ψ ≥ 0`.
* `ProbabilityTheory.IsItoProcess.const_mul`,
  `ProbabilityTheory.IsItoProcess.sq`, `ProbabilityTheory.IsItoProcess.mul_process`,
  `ProbabilityTheory.IsItoProcess.timeIntegral_of_continuous`,
  `ProbabilityTheory.IsItoProcess.deterministic_of_contDiff`,
  `ProbabilityTheory.IsItoProcess.integral_eq_integral_zero_of_bdd`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Volterra Sturm–Liouville and Riccati ODE Construction -/

section SturmLiouvilleRiccati

private lemma continuous_sum_range {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    ∀ N : ℕ, Continuous (fun x ↦ ∑ k ∈ Finset.range N, f k x)
  | 0 => by simpa using continuous_const
  | N + 1 => by
    have hN := continuous_sum_range hf N
    have heq : (fun x ↦ ∑ k ∈ Finset.range (N + 1), f k x) =
        fun x ↦ (∑ k ∈ Finset.range N, f k x) + f N x :=
      funext fun _ ↦ Finset.sum_range_succ _ _
    rw [heq]; exact hN.add (hf N)

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    (a b : ℝ) :
    ∀ N : ℕ, (∫ x in a..b, ∑ k ∈ Finset.range N, f k x) =
      ∑ k ∈ Finset.range N, ∫ x in a..b, f k x
  | 0 => by simp
  | N + 1 => by
    have hN := intervalIntegral_sum_range hf a b N
    have heq : (fun x ↦ ∑ k ∈ Finset.range (N + 1), f k x) =
        fun x ↦ (∑ k ∈ Finset.range N, f k x) + f N x :=
      funext fun _ ↦ Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, ← hN]
    have hcontN := continuous_sum_range hf N
    have hcongr : (∫ x in a..b, ∑ k ∈ Finset.range (N + 1), f k x) =
        ∫ x in a..b, ((∑ k ∈ Finset.range N, f k x) + f N x) :=
      intervalIntegral.integral_congr fun x _ ↦ Finset.sum_range_succ _ _
    rw [hcongr]
    exact intervalIntegral.integral_add (hcontN.intervalIntegrable a b)
      ((hf N).intervalIntegrable a b)

private def volterraIter (q : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun z ↦ ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * volterraIter q k s)

private lemma continuous_volterraIter {q : ℝ → ℝ} (hq : Continuous q) :
    ∀ k : ℕ, Continuous (volterraIter q k)
  | 0 => continuous_const
  | k + 1 => by
    have hk := continuous_volterraIter hq k
    have hf₁ : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, q s * volterraIter q k s) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (hq.mul hk).intervalIntegrable a b) 0
    exact intervalIntegral.continuous_primitive (fun a b ↦ hf₁.intervalIntegrable a b) 0

private lemma volterraIter_eq_zero_of_nonpos {q : ℝ → ℝ}
    (hq0 : ∀ s ≤ 0, q s = 0) (k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    volterraIter q (k + 1) z = 0 := by
  dsimp [volterraIter]
  have h_in : ∀ u ∈ uIcc (0 : ℝ) z, (∫ s in (0 : ℝ)..u, q s * volterraIter q k s) = 0 := by
    intro u hu
    rw [uIcc_of_ge hz] at hu
    have h_s : ∀ s ∈ uIcc (0 : ℝ) u, q s * volterraIter q k s = 0 := by
      intro s hs
      rw [uIcc_of_ge hu.2] at hs
      rw [hq0 s hs.2, zero_mul]
    rw [intervalIntegral.integral_congr h_s, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr h_in, intervalIntegral.integral_zero]

private lemma volterraIter_nonneg {q : ℝ → ℝ} (hq : Continuous q)
    (hq_nn : ∀ s, 0 ≤ q s) (hq0 : ∀ s ≤ 0, q s = 0) :
    ∀ (k : ℕ) (z : ℝ), 0 ≤ volterraIter q k z
  | 0, _ => zero_le_one
  | k + 1, z => by
    rcases le_or_gt z 0 with hz | hz
    · rw [volterraIter_eq_zero_of_nonpos hq0 k hz]
    · dsimp [volterraIter]
      have hk := volterraIter_nonneg hq hq_nn hq0 k
      refine intervalIntegral.integral_nonneg hz.le fun u hu ↦ ?_
      exact intervalIntegral.integral_nonneg hu.1 fun s _ ↦ mul_nonneg (hq_nn s) (hk s)

private lemma volterraIter_le {q : ℝ → ℝ} (hq : Continuous q)
    (hq_nn : ∀ s, 0 ≤ q s) (hq0 : ∀ s ≤ 0, q s = 0) {K : ℝ} (hK : 0 ≤ K)
    (hq_le : ∀ s, q s ≤ K) :
    ∀ (k : ℕ) (z : ℝ),
      volterraIter q k z ≤ (K * max z 0 ^ 2) ^ k / (k.factorial : ℝ)
  | 0, _ => by dsimp [volterraIter]; simp
  | k + 1, z => by
    rcases le_or_gt z 0 with hz | hz
    · rw [volterraIter_eq_zero_of_nonpos hq0 k hz]
      positivity
    · have hmax : max z 0 = z := max_eq_left hz.le
      rw [hmax]
      have hk := volterraIter_le hq hq_nn hq0 hK hq_le k
      have hck_cont := continuous_volterraIter hq k
      have hinner_le : ∀ u ∈ Icc (0 : ℝ) z,
          (∫ s in (0 : ℝ)..u, q s * volterraIter q k s) ≤
            (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k + 1) := by
        intro u hu
        have h_pt : ∀ s ∈ Icc (0 : ℝ) u, q s * volterraIter q k s ≤
            (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k) := by
          intro s hs
          have hs_max : max s 0 = s := max_eq_left hs.1
          have h1 : q s * volterraIter q k s ≤ K * ((K * s ^ 2) ^ k / (k.factorial : ℝ)) := by
            have hks := hk s
            rw [hs_max] at hks
            exact mul_le_mul (hq_le s) hks (volterraIter_nonneg hq hq_nn hq0 k s) hK
          have h2 : s ^ (2 * k) ≤ u ^ (2 * k) := pow_le_pow_left₀ hs.1 hs.2 (2 * k)
          calc q s * volterraIter q k s
              ≤ (K ^ (k + 1) / (k.factorial : ℝ)) * s ^ (2 * k) := by
                refine h1.trans_eq ?_
                rw [mul_pow, ← pow_mul]
                ring
            _ ≤ (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        calc ∫ s in (0 : ℝ)..u, q s * volterraIter q k s
            ≤ ∫ _ in (0 : ℝ)..u, (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k) :=
              intervalIntegral.integral_mono_on hu.1
                ((hq.mul hck_cont).intervalIntegrable 0 u)
                (intervalIntegrable_const) h_pt
          _ = (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k + 1) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              ring
      have hf₁ : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, q s * volterraIter q k s) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (hq.mul hck_cont).intervalIntegrable a b) 0
      dsimp [volterraIter]
      calc ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * volterraIter q k s)
          ≤ ∫ u in (0 : ℝ)..z, (K ^ (k + 1) / (k.factorial : ℝ)) * u ^ (2 * k + 1) :=
            intervalIntegral.integral_mono_on hz.le (hf₁.intervalIntegrable 0 z)
              ((continuous_const.mul (continuous_pow (2 * k + 1))).intervalIntegrable 0 z)
              hinner_le
        _ = (K ^ (k + 1) / (k.factorial : ℝ)) * (z ^ (2 * k + 2) / (2 * (k : ℝ) + 2)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
            simp only [zero_pow (by omega : 2 * k + 1 + 1 ≠ 0), sub_zero]
            push_cast
            ring
        _ ≤ (K ^ (k + 1) / (k.factorial : ℝ)) * (z ^ (2 * k + 2) / ((k : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            linarith
        _ = (K * z ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
            have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            rw [Nat.factorial_succ]
            push_cast
            rw [mul_pow, ← pow_mul]
            field_simp [hfac_ne, hk1_ne]
            ring

/-- **Volterra Sturm–Liouville and Riccati existence**: for `0 < a` and `ψ : ℝ → ℝ` of class `C¹`
with `0 ≤ ψ` and `supp(ψ) ⊆ (0, a)`, constructs `C²` functions `h, β : ℝ → ℝ` solving
`h'' = 2 ψ h` (`h(a) = 1`, `h'(a) = 0`, `1 ≤ h`, `h(y) ≤ h(0)` for `y ≥ 0`) and
`β' + 2 β^2 = ψ` (`β ≤ 0`, `β(a) = 0`, `exp (-∫_0^a β) = √(h(0))`). -/
theorem exists_sturmLiouville_riccati {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ_supp : ∀ y, y ∉ Ioo 0 a → ψ y = 0) :
    ∃ (h β : ℝ → ℝ),
      ContDiff ℝ 2 h ∧
      ContDiff ℝ 2 β ∧
      (∀ y, deriv (deriv h) y = 2 * ψ y * h y) ∧
      h a = 1 ∧
      deriv h a = 0 ∧
      (∀ y, 1 ≤ h y) ∧
      (∀ y, 0 ≤ y → h y ≤ h 0) ∧
      (∀ y, deriv β y + 2 * (β y) ^ 2 = ψ y) ∧
      (∀ y, β y ≤ 0) ∧
      β a = 0 ∧
      (∀ y, ∫ s in (0 : ℝ)..y, β s = (1 / 2) * (Real.log (h y) - Real.log (h 0))) ∧
      Real.exp (-∫ s in (0 : ℝ)..a, β s) = Real.sqrt (h 0) := by
  obtain ⟨yₘ, _, hyₘ⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha.le) hψ_cd.continuous.continuousOn
  let M : ℝ := max (ψ yₘ) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hψ_bdd : ∀ y, ψ y ≤ M := fun y ↦ by
    by_cases hy : y ∈ Ioo 0 a
    · exact (hyₘ ⟨hy.1.le, hy.2.le⟩).trans (le_max_left _ _)
    · rw [hψ_supp y hy]; exact hM_nn
  let q : ℝ → ℝ := fun s ↦ 2 * ψ (a - s)
  have hq_cd : ContDiff ℝ 1 q :=
    contDiff_const.mul (hψ_cd.comp (contDiff_const.sub contDiff_id))
  have hq_cont : Continuous q := hq_cd.continuous
  have hq_nn : ∀ s, 0 ≤ q s := fun s ↦ mul_nonneg zero_le_two (hψ_nn _)
  have hq_le : ∀ s, q s ≤ 2 * M := fun s ↦ mul_le_mul_of_nonneg_left (hψ_bdd _) zero_le_two
  have hq0 : ∀ s ≤ 0, q s = 0 := fun s hs ↦ by
    dsimp [q]
    rw [hψ_supp (a - s) fun hmem ↦ by linarith [hmem.2], mul_zero]
  let G : ℝ → ℝ := fun z ↦ ∑' k, volterraIter q k z
  have h_unif (R : ℝ) (hR : 0 ≤ R) :
      TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, volterraIter q k z) G atTop
        (Icc (-R) R) := by
    refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (2 * M * R ^ 2))
      fun k z hz ↦ ?_
    rw [Real.norm_of_nonneg (volterraIter_nonneg hq_cont hq_nn hq0 k z)]
    refine (volterraIter_le hq_cont hq_nn hq0 (by positivity) hq_le k z).trans ?_
    have hmax_le : max z 0 ≤ R := max_le hz.2 hR
    have hsq_le : max z 0 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    gcongr
  have h_sum (z : ℝ) : Summable (fun k ↦ volterraIter q k z) := by
    refine Summable.of_nonneg_of_le (fun k ↦ volterraIter_nonneg hq_cont hq_nn hq0 k z)
      (fun k ↦ volterraIter_le hq_cont hq_nn hq0 (by positivity) hq_le k z)
      (Real.summable_pow_div_factorial _)
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    let R : ℝ := |z| + 1
    have hR : 0 ≤ R := by positivity
    have hcont_on : ContinuousOn G (Icc (-R) R) :=
      (h_unif R hR).continuousOn
        (.of_forall fun N ↦ (continuous_sum_range (continuous_volterraIter hq_cont) N).continuousOn)
    exact hcont_on.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le z])
      (by dsimp [R]; linarith [le_abs_self z]))
  have hG_ge_one (z : ℝ) : 1 ≤ G z := by
    dsimp [G]
    rw [(h_sum z).tsum_eq_zero_add]
    have hnn : 0 ≤ ∑' k, volterraIter q (k + 1) z :=
      tsum_nonneg fun k ↦ volterraIter_nonneg hq_cont hq_nn hq0 (k + 1) z
    have h0 : volterraIter q 0 z = 1 := rfl
    rw [h0]
    exact le_add_of_nonneg_right hnn
  have hG_volterra (z : ℝ) :
      G z = 1 + ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * G s) := by
    let S (N : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range N, volterraIter q k x
    have hS_cont (N : ℕ) : Continuous (S N) :=
      continuous_sum_range (continuous_volterraIter hq_cont) N
    have hS_step (N : ℕ) :
        S (N + 1) z = 1 + ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * S N s) := by
      have h1 : S (N + 1) z = volterraIter q 0 z +
          ∑ k ∈ Finset.range N, volterraIter q (k + 1) z := by
        dsimp [S]
        rw [Finset.sum_range_succ']
        ring
      rw [h1]
      have hv0 : volterraIter q 0 z = 1 := rfl
      rw [hv0]
      congr 1
      have hinner_sum (u : ℝ) :
          (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..u, q s * volterraIter q k s) =
            ∫ s in (0 : ℝ)..u, q s * S N s := by
        rw [← intervalIntegral_sum_range (f := fun k s ↦ q s * volterraIter q k s)
          (fun k ↦ hq_cont.mul (continuous_volterraIter hq_cont k)) 0 u N]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [S]; rw [Finset.mul_sum]
      have hprim_cont (k : ℕ) :
          Continuous (fun u ↦ ∫ s in (0 : ℝ)..u, q s * volterraIter q k s) :=
        intervalIntegral.continuous_primitive
          (fun c d ↦ (hq_cont.mul (continuous_volterraIter hq_cont k)).intervalIntegrable c d) 0
      dsimp [volterraIter]
      rw [← intervalIntegral_sum_range hprim_cont 0 z N]
      exact intervalIntegral.integral_congr fun u _ ↦ hinner_sum u
    let R : ℝ := |z| + 1
    have hR : 0 ≤ R := by positivity
    have hsub_R : uIcc (0 : ℝ) z ⊆ Icc (-R) R := by
      intro x hx
      rw [mem_uIcc] at hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        exact ⟨by dsimp [R]; linarith [neg_abs_le z], by dsimp [R]; linarith [le_abs_self z]⟩
    have h_inner_unif : TendstoUniformlyOn
        (fun N u ↦ ∫ s in (0 : ℝ)..u, q s * S N s)
        (fun u ↦ ∫ s in (0 : ℝ)..u, q s * G s) atTop (uIcc 0 z) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let δ : ℝ := ε / ((2 * M + 1) * (R + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (h_unif R hR)) δ hδ] with N hN u hu
      rw [Real.dist_eq]
      have hsub_int : (∫ s in (0 : ℝ)..u, q s * G s) - (∫ s in (0 : ℝ)..u, q s * S N s) =
          ∫ s in (0 : ℝ)..u, (q s * G s - q s * S N s) :=
        (intervalIntegral.integral_sub (f := fun s ↦ q s * G s) (g := fun s ↦ q s * S N s)
          ((hq_cont.mul hG_cont).intervalIntegrable 0 u)
          ((hq_cont.mul (hS_cont N)).intervalIntegrable 0 u)).symm
      rw [hsub_int]
      have hu_sub : uIoc 0 u ⊆ Icc (-R) R :=
        uIoc_subset_uIcc.trans ((uIcc_subset_uIcc left_mem_uIcc hu).trans hsub_R)
      have hbound : ∀ s ∈ uIoc 0 u, ‖q s * G s - q s * S N s‖ ≤ (2 * M) * δ := by
        intro s hs
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hq_nn s)]
        have hd : ‖G s - S N s‖ < δ := by simpa [Real.dist_eq] using hN s (hu_sub hs)
        exact mul_le_mul (hq_le s) hd.le (norm_nonneg _) (by positivity)
      have hu_abs : |u - 0| ≤ R := by
        have hu' := hsub_R hu
        rw [sub_zero, abs_le]; exact hu'
      calc |∫ s in (0 : ℝ)..u, (q s * G s - q s * S N s)|
          ≤ ((2 * M) * δ) * |u - 0| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ ≤ ((2 * M) * δ) * R := mul_le_mul_of_nonneg_left hu_abs (by positivity)
        _ < ((2 * M + 1) * δ) * (R + 1) := by
            have h1 : (2 * M) * δ < (2 * M + 1) * δ := by nlinarith
            have h2 : R < R + 1 := by linarith
            nlinarith
        _ = ε := by
            dsimp [δ]
            field_simp [show (2 * M + 1) * (R + 1) ≠ 0 by positivity]
    have h_outer_lim : Tendsto
        (fun N ↦ 1 + ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * S N s)) atTop
        (𝓝 (1 + ∫ u in (0 : ℝ)..z, (∫ s in (0 : ℝ)..u, q s * G s))) := by
      refine tendsto_const_nhds.add ?_
      refine h_inner_unif.tendsto_intervalIntegral_of_continuousOn (.of_forall fun N ↦ ?_)
      exact (intervalIntegral.continuous_primitive
        (fun c d ↦ (hq_cont.mul (hS_cont N)).intervalIntegrable c d) 0).continuousOn
    have hS_lim : Tendsto (fun N ↦ S (N + 1) z) atTop (𝓝 (G z)) :=
      (tendsto_add_atTop_iff_nat 1).mpr ((h_sum z).hasSum.tendsto_sum_nat)
    exact tendsto_nhds_unique hS_lim (h_outer_lim.congr fun N ↦ (hS_step N).symm)
  let G₁ : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, q s * G s
  have hG₁_cont : Continuous G₁ :=
    intervalIntegral.continuous_primitive (fun c d ↦ (hq_cont.mul hG_cont).intervalIntegrable c d) 0
  have hG₁_deriv (z : ℝ) : HasDerivAt G₁ (q z * G z) z :=
    intervalIntegral.integral_hasDerivAt_right ((hq_cont.mul hG_cont).intervalIntegrable 0 z)
      (hq_cont.mul hG_cont).stronglyMeasurable.stronglyMeasurableAtFilter
      (hq_cont.mul hG_cont).continuousAt
  have hG_deriv (z : ℝ) : HasDerivAt G (G₁ z) z := by
    have heq : G = fun u ↦ 1 + ∫ r in (0 : ℝ)..u, G₁ r := funext hG_volterra
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hG₁_cont.intervalIntegrable 0 z)
      hG₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hG₁_cont.continuousAt).const_add 1
  have hG_diff : Differentiable ℝ G := fun z ↦ (hG_deriv z).differentiableAt
  have hG₁_diff : Differentiable ℝ G₁ := fun z ↦ (hG₁_deriv z).differentiableAt
  have hderiv_G : deriv G = G₁ := funext fun z ↦ (hG_deriv z).deriv
  have hderiv_G₁ : deriv G₁ = fun z ↦ q z * G z := funext fun z ↦ (hG₁_deriv z).deriv
  have hG_cd1 : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.mpr ⟨hG_diff, hderiv_G ▸ hG₁_cont⟩
  have hG₁_cd2 : ContDiff ℝ (1 + 1) G₁ :=
    contDiff_succ_iff_deriv.mpr ⟨hG₁_diff, by simp, hderiv_G₁ ▸ (hq_cd.mul hG_cd1)⟩
  have hG_cd3 : ContDiff ℝ (2 + 1) G :=
    contDiff_succ_iff_deriv.mpr ⟨hG_diff, by simp, hderiv_G ▸ hG₁_cd2⟩
  have hG₁_nn (z : ℝ) : 0 ≤ G₁ z := by
    dsimp [G₁]
    rcases le_or_gt 0 z with hz | hz
    · exact intervalIntegral.integral_nonneg hz fun s _ ↦
        mul_nonneg (hq_nn s) (zero_le_one.trans (hG_ge_one s))
    · have h0_on : ∀ s ∈ uIcc (0 : ℝ) z, q s * G s = 0 := by
        intro s hs; rw [uIcc_of_ge hz.le] at hs; rw [hq0 s hs.2, zero_mul]
      rw [intervalIntegral.integral_congr h0_on, intervalIntegral.integral_zero]
  have hG_mono : Monotone G :=
    monotone_of_deriv_nonneg hG_diff fun z ↦ by rw [hderiv_G]; exact hG₁_nn z
  let h : ℝ → ℝ := fun y ↦ G (a - y)
  have hh_cd3 : ContDiff ℝ 3 h := hG_cd3.comp (contDiff_const.sub contDiff_id)
  have hh_cd2 : ContDiff ℝ 2 h := hh_cd3.of_le (by norm_num)
  have hh_deriv_at (y : ℝ) : HasDerivAt h (-G₁ (a - y)) y := by
    have hc := (hG_deriv (a - y)).comp y ((hasDerivAt_const y a).sub (hasDerivAt_id y))
    exact hc.congr_deriv (by ring)
  have hh_deriv_eq : deriv h = fun y ↦ -G₁ (a - y) := funext fun y ↦ (hh_deriv_at y).deriv
  have hh_deriv2_at (y : ℝ) : HasDerivAt (deriv h) (2 * ψ y * h y) y := by
    rw [hh_deriv_eq]
    have h1 := ((hG₁_deriv (a - y)).comp y ((hasDerivAt_const y a).sub (hasDerivAt_id y))).neg
    exact h1.congr_deriv (by dsimp [q, h]; rw [sub_sub_cancel]; ring)
  have hh_ge_one (y : ℝ) : 1 ≤ h y := hG_ge_one (a - y)
  have hh_pos (y : ℝ) : 0 < h y := lt_of_lt_of_le zero_lt_one (hh_ge_one y)
  have hh_ne (y : ℝ) : 2 * h y ≠ 0 := by linarith [hh_ge_one y]
  let β : ℝ → ℝ := fun y ↦ deriv h y / (2 * h y)
  have hdh_cd2 : ContDiff ℝ 2 (deriv h) := (contDiff_succ_iff_deriv.mp hh_cd3).2.2
  have hβ_cd2 : ContDiff ℝ 2 β :=
    hdh_cd2.div (contDiff_const.mul hh_cd2) hh_ne
  have hβ_deriv_at (y : ℝ) : HasDerivAt β (ψ y - 2 * (β y) ^ 2) y := by
    have hd := (hh_deriv2_at y).div ((hh_deriv_at y).const_mul 2) (hh_ne y)
    refine hd.congr_deriv ?_
    have hdh : deriv h y = -G₁ (a - y) := congrFun hh_deriv_eq y
    dsimp [β]
    rw [hdh]
    have hh0 : h y ≠ 0 := (hh_pos y).ne'
    field_simp [hh0]
  have hlog_deriv (s : ℝ) : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * Real.log (h u)) (β s) s := by
    have hl := ((hh_deriv_at s).log (hh_pos s).ne').const_mul (1 / 2 : ℝ)
    refine hl.congr_deriv ?_
    dsimp [β]
    rw [congrFun hh_deriv_eq s]
    ring
  have hβ_int (y : ℝ) :
      ∫ s in (0 : ℝ)..y, β s = (1 / 2) * (Real.log (h y) - Real.log (h 0)) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hlog_deriv s)
      (hβ_cd2.continuous.intervalIntegrable 0 y)
    linarith
  have ha_eq : h a = 1 := by
    dsimp [h]; rw [sub_self, hG_volterra 0, intervalIntegral.integral_same, add_zero]
  refine ⟨h, β, hh_cd2, hβ_cd2, fun y ↦ (hh_deriv2_at y).deriv, ha_eq, ?_, hh_ge_one,
    fun y hy ↦ hG_mono (by linarith), fun y ↦ by rw [(hβ_deriv_at y).deriv]; ring,
    fun y ↦ div_nonpos_of_nonpos_of_nonneg (by rw [hh_deriv_eq]; linarith [hG₁_nn (a - y)])
      (by linarith [hh_pos y]), ?_, hβ_int, ?_⟩
  · rw [hh_deriv_eq]; dsimp [G₁]; rw [sub_self, intervalIntegral.integral_same, neg_zero]
  · dsimp [β]; rw [hh_deriv_eq]; dsimp [G₁]
    rw [sub_self, intervalIntegral.integral_same, neg_zero, zero_div]
  · rw [hβ_int a, ha_eq, Real.log_one, zero_sub, mul_neg, neg_neg,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hh_pos 0)]
    congr 1; ring

end SturmLiouvilleRiccati

/-! ### 2. Continuous Itô Process Algebra and Bounded Zero-Drift Expectations -/

section ItoAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Scalar multiplication of a continuous Brownian Itô process by a real constant `c`. -/
theorem IsItoProcess.const_mul {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hF : ContDiff ℝ 2 (fun z : ℝ ↦ c * z) := contDiff_const.mul contDiff_id
  have hd1 : deriv (fun z : ℝ ↦ c * z) = fun _ ↦ c := by
    ext z; exact ((hasDerivAt_id z).const_mul c).deriv.trans (mul_one c)
  have hd2 : deriv (deriv (fun z : ℝ ↦ c * z)) = fun _ ↦ 0 := by rw [hd1]; ext; simp
  have hcomp := hX.comp_contDiff hF
  convert hcomp using 1
  · ext t ω; rw [hd2, hd1]; ring
  · ext t ω; rw [hd1]

/-- Difference of two continuous Brownian Itô processes driven by `(ℱ, W, P)`. -/
theorem IsItoProcess.sub_process {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω - X₂ t ω)
      (fun t ω ↦ μ₁ t ω - μ₂ t ω) (fun t ω ↦ σ₁ t ω - σ₂ t ω) := by
  have hadd := h₁.add (h₂.const_mul (-1))
  convert hadd using 1 <;> (ext t ω; dsimp; ring)

/-- Square of a continuous Brownian Itô process (`d(X²) = (2 X μ + σ²) dt + 2 X σ dW`). -/
theorem IsItoProcess.sq {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ (X t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * σ t ω) := by
  have hF : ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2) :=
    by simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ 2 * z := by
    ext z; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun z : ℝ ↦ z ^ 2)) = fun _ : ℝ ↦ 2 := by rw [hd1]; ext; simp
  have hcomp := hX.comp_contDiff hF
  convert hcomp using 1
  · ext t ω; rw [hd2, hd1]; ring
  · ext t ω; rw [hd1]

/-- **Itô product rule (`IsItoProcess.mul_process`)**: for two continuous Itô processes `X₁, X₂`
driven by `(ℱ, W, P)`, `X₁ * X₂` is a continuous Itô process with drift `X₁ μ₂ + X₂ μ₁ + σ₁ σ₂`
and diffusion `X₁ σ₂ + X₂ σ₁`. -/
theorem IsItoProcess.mul_process {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hpol := (((h₁.add h₂).sq).sub_process ((h₁.sub_process h₂).sq)).const_mul (1 / 4 : ℝ)
  convert hpol using 1 <;> (ext t ω; dsimp; ring)

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    (∫ s in Ioc 0 t, g s ∂nnvolume) = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun x : ℝ ↦ g x.toNNReal)
  have hpush : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) t) = Ioc 0 t := by
      ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
    have hsub : Ioc (0 : ℝ) t ⊆ Ici 0 := fun _ hx ↦ hx.1.le
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]
  rw [hpush, ← intervalIntegral.integral_of_le t.coe_nonneg] at hmap
  have hcongr : (∫ s in Ioc 0 t, g s ∂nnvolume) =
      ∫ s in Ioc 0 t, g (s : ℝ).toNNReal ∂nnvolume :=
    integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [Real.toNNReal_coe])
  exact hcongr.trans hmap.symm

/-- Every strongly adapted process `f` with everywhere continuous paths generates a zero-diffusion
continuous Itô process `t ↦ ∫ s in Ioc 0 t, f s ω ∂nnvolume` with drift `f`. -/
theorem IsItoProcess.timeIntegral_of_continuous
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ≥0 → Ω → ℝ} (hf_adap : StronglyAdapted ℱ f)
    (hf_cont : ∀ ω, Continuous (fun t ↦ f t ω)) :
    IsItoProcess ℱ W P (fun t ω ↦ ∫ s in Ioc 0 t, f s ω ∂nnvolume) f 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_pred : IsStronglyPredictable ℱ f := hf_adap.isStronglyPredictable_of_continuous hf_cont
  have hf_prog : IsStronglyProgressive ℱ f := hf_pred.isStronglyProgressive
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Ioc 0 t, f s ω ∂nnvolume
  have hA_cont (ω : Ω) : Continuous (fun t ↦ A t ω) := by
    have heq : (fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal ω :=
      funext fun t ↦ setIntegral_Ioc_nnvolume_eq_intervalIntegral t
    rw [heq]
    have hcont_r : Continuous (fun r : ℝ ↦ f r.toNNReal ω) :=
      (hf_cont ω).comp continuous_real_toNNReal
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hcont_r.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hA_adap : StronglyAdapted ℱ A := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hg : Measurable (fun p : Ω × ℝ≥0 ↦ f (min p.2 t) p.1) :=
      (hf_prog t).measurable.comp (((measurable_snd.min measurable_const).subtype_mk
        (h := fun p : Ω × ℝ≥0 ↦ min_le_right p.2 t)).prodMk measurable_fst)
    convert hg.stronglyMeasurable.integral_prod_right' (ν := nnvolume.restrict (Ioc 0 t)) using 1
    ext ω
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      congrArg (fun u ↦ f u ω) (min_eq_left hs.2).symm
  have hf_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ f s ω) (Ioc 0 T) nnvolume := fun ω T ↦ by
    obtain ⟨sₘ, _, hsₘ⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) (hf_cont ω).abs.continuousOn
    have hfin : nnvolume (Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
    exact Integrable.mono' (integrableOn_const (hs := hfin) (C := |f sₘ ω|))
      (hf_cont ω).measurable.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hsₘ ⟨zero_le, hs.2⟩)
  refine ⟨hW, hcW, hA_adap.isStronglyPredictable_of_continuous hA_cont, .of_forall hA_cont,
    hf_pred, .of_forall hf_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hcW] with ω h0 t
  change A t ω = A 0 ω + (∫ s in Ioc 0 t, f s ω ∂nnvolume) + hW.localItoIntegral 0 t ω
  have hA0 : A 0 ω = 0 := by
    dsimp [A]; rw [Ioc_self, Measure.restrict_empty, integral_zero_measure]
  rw [hA0, h0 t]
  simp [A]

/-- Any deterministic `C¹` function `γ : ℝ → ℝ` defines a zero-diffusion continuous Itô process
`t ↦ γ (t : ℝ)` with drift `t ↦ deriv γ (t : ℝ)`. -/
theorem IsItoProcess.deterministic_of_contDiff
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    IsItoProcess ℱ W P (fun t _ ↦ γ (t : ℝ)) (fun t _ ↦ deriv γ (t : ℝ)) 0 := by
  have hc0 : IsItoProcess ℱ W P (fun _ _ ↦ γ 0) 0 0 :=
    IsItoProcess.const hW hcW stronglyMeasurable_const
  have hint : IsItoProcess ℱ W P
      (fun t _ ↦ ∫ s in Ioc 0 t, deriv γ (s : ℝ) ∂nnvolume) (fun s _ ↦ deriv γ (s : ℝ)) 0 :=
    IsItoProcess.timeIntegral_of_continuous hW hcW (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ (hγ.continuous_deriv le_rfl).comp NNReal.continuous_coe)
  have hsum := hc0.add hint
  have hX_eq : ((fun (_ : ℝ≥0) (_ : Ω) ↦ γ 0) +
      fun (t : ℝ≥0) (_ : Ω) ↦ ∫ s in Ioc 0 t, deriv γ (s : ℝ) ∂nnvolume) =
      fun (t : ℝ≥0) (_ : Ω) ↦ γ (t : ℝ) := by
    ext t _
    simp only [Pi.add_apply]
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (g := fun s : ℝ≥0 ↦ deriv γ (s : ℝ)) t]
    have hcongr : ∀ r ∈ uIcc (0 : ℝ) (t : ℝ), deriv γ (r.toNNReal : ℝ) = deriv γ r := by
      intro r hr; rw [uIcc_of_le t.coe_nonneg] at hr; rw [Real.coe_toNNReal r hr.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hγ.differentiable one_ne_zero r).hasDerivAt)
        ((hγ.continuous_deriv le_rfl).intervalIntegrable 0 t)]
    ring
  have hμ_eq : ((0 : ℝ≥0 → Ω → ℝ) + fun (t : ℝ≥0) (_ : Ω) ↦ deriv γ (t : ℝ)) =
      fun (t : ℝ≥0) (_ : Ω) ↦ deriv γ (t : ℝ) := by ext; simp
  have hσ_eq : ((0 : ℝ≥0 → Ω → ℝ) + (0 : ℝ≥0 → Ω → ℝ)) = 0 := by ext; simp
  rwa [hX_eq, hμ_eq, hσ_eq] at hsum

/-- **Constant-expectation theorem for bounded zero-drift Itô processes**: if `X` is a zero-drift
continuous Brownian Itô process satisfying a uniform pointwise bound `|X t ω| ≤ K`, then
`∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P` for every `t : ℝ≥0`. -/
theorem IsItoProcess.integral_eq_integral_zero_of_bdd {X σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X 0 σ) {K : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ K) (t : ℝ≥0) :
    Integrable (X t) P ∧ ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hXt_int (s : ℝ≥0) : Integrable (X s) P :=
    Integrable.of_bound ((hX.stronglyAdapted_X s).mono (ℱ.le s)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd s ω)
  refine ⟨hXt_int t, ?_⟩
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ :=
    hX.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable (P := P)
  let Y (n : ℕ) (ω : Ω) : ℝ := MeasureTheory.stoppedProcess X (τ n) t ω
  have hY_aem (n : ℕ) : AEStronglyMeasurable (Y n) P :=
    (((hX.stoppedProcess (hτ_loc.isStoppingTime n)).stronglyAdapted_X t).mono
      (ℱ.le t)).aestronglyMeasurable
  have hY_bdd (n : ℕ) : ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ K := .of_forall fun ω ↦ by
    dsimp [Y]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
    · rw [stoppedProcess_eq_of_le hle]; exact hX_bdd t ω
    · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hX_bdd (τ n ω).untopA ω
  have hY_eq (n : ℕ) : ∫ ω, Y n ω ∂P = ∫ ω, X 0 ω ∂P := by
    let σ_n : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then σ s ω else 0
    have hstop_ito := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      hX.ae_continuous_W hX.locallyBrownianIntegrable_diff (hτ_loc.isStoppingTime n) (hτ_bi n)
    have hae : Y n =ᵐ[P] fun ω ↦ X 0 ω + hW.itoIntegral σ_n t ω := by
      filter_upwards [hX.eq_indist, hstop_ito] with ω hω hito
      dsimp [Y]
      have h1 : MeasureTheory.stoppedProcess X (τ n) t ω =
          X 0 ω + MeasureTheory.stoppedProcess (hW.localItoIntegral σ) (τ n) t ω := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
        · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle, hω t]
          simp
        · have hge := (lt_of_not_ge hle).le
          rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge, hω (τ n ω).untopA]
          simp
      rw [h1, hito t]
    rw [integral_congr_ae hae,
      integral_add (hXt_int 0)
        ((hW.memLp_itoIntegral hX.ae_continuous_W (hτ_bi n) t).integrable one_le_two),
      hW.integral_itoIntegral_eq_zero hX.ae_continuous_W (hτ_bi n) t, add_zero]
  have hY_pt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [hτ_loc.tendsto_top] with ω htop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp htop).1 (t : WithTop ℝ≥0) (WithTop.coe_lt_top t)] with n hn
    exact (stoppedProcess_eq_of_le hn.le).symm
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ K) hY_aem
    (integrable_const K) hY_bdd hY_pt
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hY_eq n).symm)

end ItoAlgebra

end ProbabilityTheory

end
end
