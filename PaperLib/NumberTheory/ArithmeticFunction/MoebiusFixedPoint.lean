module

public import PaperLib.NumberTheory.ArithmeticFunction.PrimorialArithmetic
public import PaperLib.NumberTheory.ArithmeticFunction.SquarefreeDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed-Point Verification Engine for Möbius and von Mangoldt Sums

This module provides continuous-variable unit-interval reductions, interval integrability of
$y \mapsto |E_1(y)| / y$, and the pure natural-number fixed-point state machine (`steadyLoop` and
`lowLoop`) together with its soundness theorems for certifying finite-cutoff bounds on $m(X)$,
$\check{m}_1^{(1)}(X, 1)$, $E_1(y)$, and $E_2(c, y)$ up to $N_0 = 100{,}000$. All results hold
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ArithmeticFunction.CertAccState`: 12-register natural-number fixed-point accumulator
  state at scale $S = 10^{12}$.
- `PaperLib.ArithmeticFunction.CertAccInv`: real-valued enclosure invariant linking `CertAccState`
  to the exact partial sums of $\mu(k)/k$, $\mu(k)\log(k)/k$, $\Lambda(k)/k$, and
  $\Lambda(k)\log(k)/k$.
- `PaperLib.ArithmeticFunction.lowLoop`, `PaperLib.ArithmeticFunction.steadyLoop`: pure
  natural-number kernel-evaluable verification loops for the low range $[1, 999]$ and the
  steady-state range $[1000, 100{,}000]$.

## Main results

- `PaperLib.ArithmeticFunction.intervalIntegrable_abs_vonMangoldtErrorOne_div`: interval
  integrability of $y \mapsto |E_1(y)| / y$ on any positive compact interval $[a, b]$.
- `PaperLib.ArithmeticFunction.checkMoebiusSum_unit_interval`: endpoint monotonicity of
  $\check{m}_1^{(1)}(X, 1)$ on each unit interval $[n, n + 1]$.
- `PaperLib.ArithmeticFunction.lowLoop_sound`, `PaperLib.ArithmeticFunction.steadyLoop_sound`:
  soundness of the fixed-point verification loops with checkpoint transfer across chunk boundaries.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators Interval Topology

namespace PaperLib.ArithmeticFunction

/-! ### 1. Continuous-Variable Unit-Interval Reductions and Integrability -/

private noncomputable def mPosReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, if μ k = 1 then (1 : ℝ) / (k : ℝ) else 0

private noncomputable def mNegReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, if μ k = -1 then (1 : ℝ) / (k : ℝ) else 0

private noncomputable def mlogPosReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, if μ k = 1 then Real.log (k : ℝ) / (k : ℝ) else 0

private noncomputable def mlogNegReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, if μ k = -1 then Real.log (k : ℝ) / (k : ℝ) else 0

private noncomputable def lamLogReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, Λ k * Real.log (k : ℝ) / (k : ℝ)

private theorem moebius_cases (k : ℕ) : μ k = 0 ∨ μ k = 1 ∨ μ k = -1 := by
  by_cases hsq : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors k) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq)

/-- The unweighted Möbius reciprocal sum depends only on $\lfloor X \rfloor_+$. -/
theorem moebiusReciprocalSum_eq_floor (X : ℝ) :
    moebiusReciprocalSum X = moebiusReciprocalSum (⌊X⌋₊ : ℝ) := by
  simp [moebiusReciprocalSum_eq_sum, Nat.floor_natCast]

private theorem moebiusReciprocalSum_nat_eq_sub (N : ℕ) :
    moebiusReciprocalSum (N : ℝ) = mPosReal N - mNegReal N := by
  rw [moebiusReciprocalSum_eq_sum, Nat.floor_natCast]
  simp only [mPosReal, mNegReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases moebius_cases k with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]; ring

private theorem filter_coprime_one (N : ℕ) :
    (Finset.Icc 1 N).filter (Nat.Coprime · 1) = Finset.Icc 1 N :=
  Finset.filter_true_of_mem fun _ _ ↦ Nat.coprime_one_right _

private theorem checkMoebiusSum_eq_affine {n : ℕ} (hn : 1 ≤ n) {X : ℝ}
    (h1 : (n : ℝ) ≤ X) (h2 : X < ((n + 1 : ℕ) : ℝ)) :
    ArithmeticFunction.checkMoebiusSum 1 1 X 1 =
      (mPosReal n - mNegReal n) * Real.log X - (mlogPosReal n - mlogNegReal n) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) h1
  have hfl : ⌊X⌋₊ = n := (Nat.floor_eq_iff hXpos.le).mpr ⟨h1, by simpa using h2⟩
  rw [ArithmeticFunction.checkMoebiusSum_apply, hfl, filter_coprime_one]
  simp only [Real.rpow_one, pow_one, mPosReal, mNegReal, mlogPosReal, mlogNegReal,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  rw [Real.log_div hXpos.ne' hkPos.ne']
  rcases moebius_cases k with h | h | h <;> simp [h] <;> ring

private theorem checkMoebiusSum_succ_eq_affine {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.checkMoebiusSum 1 1 ((n + 1 : ℕ) : ℝ) 1 =
      (mPosReal n - mNegReal n) * Real.log ((n + 1 : ℕ) : ℝ) - (mlogPosReal n - mlogNegReal n) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [ArithmeticFunction.checkMoebiusSum_apply, Nat.floor_natCast, filter_coprime_one]
  simp only [Real.rpow_one, pow_one]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [div_self hpos.ne', Real.log_one, mul_zero, zero_add, mPosReal, mNegReal,
    mlogPosReal, mlogNegReal, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  rw [Real.log_div hpos.ne' hkPos.ne']
  rcases moebius_cases k with h | h | h <;> simp [h] <;> ring

/-- On every unit interval $[n, n + 1]$ ($n \ge 1$), $\check{m}_1^{(1)}(X, 1)$ is bounded between
its values at the integer endpoints $n$ and $n + 1$. -/
theorem checkMoebiusSum_unit_interval {n : ℕ} (hn : 1 ≤ n) {X : ℝ}
    (h1 : (n : ℝ) ≤ X) (h2 : X ≤ ((n + 1 : ℕ) : ℝ)) :
    min (ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1)
        (ArithmeticFunction.checkMoebiusSum 1 1 ((n + 1 : ℕ) : ℝ) 1) ≤
      ArithmeticFunction.checkMoebiusSum 1 1 X 1 ∧
    ArithmeticFunction.checkMoebiusSum 1 1 X 1 ≤
      max (ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1)
        (ArithmeticFunction.checkMoebiusSum 1 1 ((n + 1 : ℕ) : ℝ) 1) := by
  by_cases hEq : X = ((n + 1 : ℕ) : ℝ)
  · rw [hEq]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have hX := checkMoebiusSum_eq_affine hn h1 (lt_of_le_of_ne h2 hEq)
    have hL := checkMoebiusSum_eq_affine hn (le_refl (n : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)
    have hR := checkMoebiusSum_succ_eq_affine hn
    have hlog1 : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log (by positivity) h1
    have hlog2 : Real.log X ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le (by positivity) h1) h2
    rw [hX, hL, hR]
    by_cases hsign : 0 ≤ mPosReal n - mNegReal n
    · have hle1 := mul_le_mul_of_nonneg_left hlog1 hsign
      have hle2 := mul_le_mul_of_nonneg_left hlog2 hsign
      exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
    · have hneg : mPosReal n - mNegReal n ≤ 0 := le_of_not_ge hsign
      have hle1 := mul_le_mul_of_nonpos_left hlog2 hneg
      have hle2 := mul_le_mul_of_nonpos_left hlog1 hneg
      exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

private theorem vonMangoldtErrorOne_eq_on_Ico (n : ℕ) {y : ℝ}
    (h1 : (n : ℝ) ≤ y) (h2 : y < ((n + 1 : ℕ) : ℝ)) :
    vonMangoldtErrorOne y =
      vonMangoldtReciprocalSum (n : ℝ) - Real.log y + Real.eulerMascheroniConstant := by
  have hfl : ⌊y⌋₊ = n :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) h1)).mpr ⟨h1, by simpa using h2⟩
  simp only [vonMangoldtErrorOne_eq, vonMangoldtReciprocalSum_eq_sum, hfl, Nat.floor_natCast]

private theorem vonMangoldtErrorTwo_eq_smooth {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (h1 : (n : ℝ) ≤ y) (h2 : y < ((n + 1 : ℕ) : ℝ)) :
    vonMangoldtErrorTwo c y =
      vonMangoldtReciprocalSum (n : ℝ) * Real.log y - lamLogReal n -
        (Real.log y ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log y + c) := by
  have hyPos : 0 < y := lt_of_lt_of_le (by positivity) h1
  have hfl : ⌊y⌋₊ = n := (Nat.floor_eq_iff hyPos.le).mpr ⟨h1, by simpa using h2⟩
  rw [vonMangoldtErrorTwo_eq, vonMangoldtLogSum_eq_sum, hfl]
  have hsum : ∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ) * Real.log (y / (k : ℝ)) =
      vonMangoldtReciprocalSum (n : ℝ) * Real.log y - lamLogReal n := by
    rw [vonMangoldtReciprocalSum_eq_sum, Nat.floor_natCast, lamLogReal,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    rw [Real.log_div hyPos.ne' hkPos.ne']; ring
  rw [hsum]

private theorem abs_vonMangoldtErrorTwo_unit_interval {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {y M : ℝ}
    (h1 : (n : ℝ) ≤ y) (h2 : y < ((n + 1 : ℕ) : ℝ))
    (hM : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      |vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant| ≤ M) :
    |vonMangoldtErrorTwo c y| ≤ |vonMangoldtErrorTwo c (n : ℝ)| + M / (n : ℝ) := by
  let g : ℝ → ℝ := fun t ↦
    vonMangoldtReciprocalSum (n : ℝ) * Real.log t - lamLogReal n -
      (Real.log t ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log t + c)
  have hgy : g y = vonMangoldtErrorTwo c y := (vonMangoldtErrorTwo_eq_smooth hn h1 h2).symm
  have hgn : g (n : ℝ) = vonMangoldtErrorTwo c (n : ℝ) :=
    (vonMangoldtErrorTwo_eq_smooth hn (le_refl (n : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)).symm
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivWithinAt g
      ((vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant) / t)
      (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := fun t ht ↦ by
    have htPos : 0 < t := lt_of_lt_of_le hnPos ht.1
    have hlog := Real.hasDerivAt_log htPos.ne'
    have h1' := (hlog.const_mul (vonMangoldtReciprocalSum (n : ℝ))).sub_const (lamLogReal n)
    have h2' := (((hlog.pow 2).div_const 2).sub
      (hlog.const_mul Real.eulerMascheroniConstant)).add_const c
    have hd : HasDerivAt g
        ((vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant) / t) t := by
      convert h1'.sub h2' using 1; field_simp [htPos.ne']; ring
    exact hd.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant) / t‖ ≤
        M / (n : ℝ) := fun t ht ↦ by
    have htPos : 0 < t := lt_of_lt_of_le hnPos ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htPos]
    exact le_trans (div_le_div_of_nonneg_right (hM t ht) htPos.le)
      (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) (hM t ht)) hnPos ht.1)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ n)) ⟨h1, h2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hgy, hgn] at hmvt
  have hyn : |y - (n : ℝ)| ≤ 1 := by
    have h2' : y < (n : ℝ) + 1 := by simpa using h2
    rw [abs_of_nonneg (by linarith)]; linarith
  have hMn : 0 ≤ M / (n : ℝ) := div_nonneg (le_trans (abs_nonneg _)
    (hM (n : ℝ) (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ n)))) hnPos.le
  have hstep : |vonMangoldtErrorTwo c y - vonMangoldtErrorTwo c (n : ℝ)| ≤ M / (n : ℝ) :=
    le_trans hmvt (by nlinarith)
  have htri := abs_sub_abs_le_abs_sub (vonMangoldtErrorTwo c y) (vonMangoldtErrorTwo c (n : ℝ))
  linarith

private theorem intervalIntegrable_unit_sub (n : ℕ) {u v : ℝ}
    (hu0 : 0 < u) (huv : u ≤ v) (hnu : (n : ℝ) ≤ u) (hvn : v ≤ ((n + 1 : ℕ) : ℝ)) :
    IntervalIntegrable (fun y : ℝ ↦ |vonMangoldtErrorOne y| / y) volume u v := by
  let g : ℝ → ℝ := fun y ↦
    |vonMangoldtReciprocalSum (n : ℝ) - Real.log y + Real.eulerMascheroniConstant| / y
  have hyPos : ∀ y ∈ Set.Icc u v, 0 < y := fun _ hy ↦ lt_of_lt_of_le hu0 hy.1
  have hcont : ContinuousOn g (Set.Icc u v) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun y hy ↦ (hyPos y hy).ne')
    exact ((ContinuousOn.sub continuousOn_const
      (Real.continuousOn_log.mono (fun y hy ↦ (hyPos y hy).ne'))).add
      continuousOn_const).abs
  refine (hcont.intervalIntegrable_of_Icc huv).congr_ae ?_
  have hae : ∀ᵐ y ∂(volume.restrict (Set.uIoc u v)), y ≠ v := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton : volume ({v} : Set ℝ) = 0)]
      with y hy _
    exact hy
  filter_upwards [hae, ae_restrict_mem measurableSet_uIoc] with y hne hy
  rw [Set.uIoc_of_le huv] at hy
  simp only [g, vonMangoldtErrorOne_eq_on_Ico n (le_trans hnu hy.1.le)
    (lt_of_lt_of_le (lt_of_le_of_ne hy.2 hne) hvn)]

/-- Interval integrability of $y \mapsto |E_1(y)| / y$ on every positive compact interval
$[a, b]$. -/
theorem intervalIntegrable_abs_vonMangoldtErrorOne_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ |vonMangoldtErrorOne y| / y) volume a b := by
  have aux : ∀ k : ℕ, ∀ {a b : ℝ}, 0 < a → a ≤ b → ⌊b⌋₊ - ⌊a⌋₊ ≤ k →
      IntervalIntegrable (fun y : ℝ ↦ |vonMangoldtErrorOne y| / y) volume a b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hab hk
      have hfl : ⌊a⌋₊ = ⌊b⌋₊ := by have := Nat.floor_mono hab; omega
      refine intervalIntegrable_unit_sub ⌊a⌋₊ ha hab (Nat.floor_le ha.le) ?_
      rw [hfl]; simpa using (Nat.lt_floor_add_one b).le
    | succ k ih =>
      intro a b ha hab hk
      by_cases hfl : ⌊b⌋₊ ≤ ⌊a⌋₊
      · exact ih ha hab (by omega)
      · set m : ℕ := ⌊a⌋₊ + 1
        have ham : a ≤ (m : ℝ) := by simpa [m] using (Nat.lt_floor_add_one a).le
        have hmb : (m : ℝ) ≤ b :=
          le_trans (Nat.cast_le.mpr (by omega : m ≤ ⌊b⌋₊)) (Nat.floor_le (le_trans ha.le hab))
        exact (intervalIntegrable_unit_sub ⌊a⌋₊ ha ham (Nat.floor_le ha.le) (le_refl _)).trans
          (ih (lt_of_lt_of_le ha ham) hmb (by rw [Nat.floor_natCast]; omega))
  exact aux (⌊b⌋₊ - ⌊a⌋₊) ha hab (le_refl _)

private theorem integral_unit_vonMangoldtErrorOne_le {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      |vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant| ≤ M) :
    ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |vonMangoldtErrorOne y| / y ≤
      M * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1Pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let g : ℝ → ℝ := fun y ↦
    |vonMangoldtReciprocalSum (n : ℝ) - Real.log y + Real.eulerMascheroniConstant| / y
  have heq : ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), |vonMangoldtErrorOne y| / y =
      ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), g y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton :
      volume ({((n + 1 : ℕ) : ℝ)} : Set ℝ) = 0)] with y hne hy
    rw [Set.uIoc_of_le hle] at hy
    simp only [g, vonMangoldtErrorOne_eq_on_Ico n hy.1.le (lt_of_le_of_ne hy.2 hne)]
  rw [heq]
  have hyPos : ∀ y ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < y :=
    fun _ hy ↦ lt_of_lt_of_le hnPos hy.1
  have hgInt : IntervalIntegrable g volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    (ContinuousOn.div (((ContinuousOn.sub continuousOn_const
      (Real.continuousOn_log.mono (fun y hy ↦ (hyPos y hy).ne'))).add continuousOn_const).abs)
      continuousOn_id (fun y hy ↦ (hyPos y hy).ne')).intervalIntegrable_of_Icc hle
  have hrInt : IntervalIntegrable (fun y : ℝ ↦ M * y⁻¹) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    (ContinuousOn.mul continuousOn_const
      (continuousOn_inv₀.mono (fun y hy ↦ (hyPos y hy).ne'))).intervalIntegrable_of_Icc hle
  calc ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), g y
      ≤ ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), M * y⁻¹ :=
        intervalIntegral.integral_mono_on hle hgInt hrInt fun y hy ↦ by
          dsimp only [g]; rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hM y hy) (inv_nonneg.mpr (hyPos y hy).le)
    _ = M * ∫ y in (n : ℝ)..((n + 1 : ℕ) : ℝ), y⁻¹ := intervalIntegral.integral_const_mul _ _
    _ = M * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by rw [integral_inv_of_pos hnPos hn1Pos]

/-! ### 2. Pure-`Nat` Accumulator State, Invariant, and Step Soundness -/

/-- Twelve-register natural-number fixed-point state at scale $S = 10^{12}$ tracking
`(n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog)`. -/
@[ext]
structure CertAccState where
  /-- Current integer index $n \ge 1$. -/
  n : ℕ
  /-- Scaled lower bound for $S \log n$. -/
  L : ℕ
  /-- Upper slack on $S \log n - L$. -/
  Lerr : ℕ
  /-- Scaled lower bound for the positive Möbius reciprocal partial sum up to $n - 1$. -/
  mPos : ℕ
  /-- Scaled lower bound for the negative Möbius reciprocal partial sum up to $n - 1$. -/
  mNeg : ℕ
  /-- Scaled lower bound for the positive $\mu(k)\log(k)/k$ partial sum up to $n - 1$. -/
  mlogPos : ℕ
  /-- Scaled lower bound for the negative $\mu(k)\log(k)/k$ partial sum up to $n - 1$. -/
  mlogNeg : ℕ
  /-- Accumulated upper slack for the logarithmic Möbius partial sums. -/
  errMlog : ℕ
  /-- Scaled lower bound for $S \cdot S_\Lambda(n - 1)$. -/
  SL : ℕ
  /-- Accumulated upper slack on $S \cdot S_\Lambda(n - 1) - \mathrm{SL}$. -/
  errSL : ℕ
  /-- Scaled lower bound for $S \sum_{k < n} \Lambda(k)\log(k)/k$. -/
  Llog : ℕ
  /-- Accumulated upper slack on $S \sum_{k < n} \Lambda(k)\log(k)/k - \mathrm{Llog}$. -/
  errLlog : ℕ

/-- Real-valued enclosure invariant linking a `CertAccState` to the exact partial sums. -/
def CertAccInv (st : CertAccState) : Prop :=
  1 ≤ st.n ∧
  (2 ≤ st.n → 1 ≤ st.L) ∧
  (st.L : ℝ) ≤ (primorialScale : ℝ) * Real.log (st.n : ℝ) ∧
  (primorialScale : ℝ) * Real.log (st.n : ℝ) ≤ (st.L : ℝ) + (st.Lerr : ℝ) ∧
  (st.mPos : ℝ) ≤ (primorialScale : ℝ) * mPosReal (st.n - 1) ∧
  (primorialScale : ℝ) * mPosReal (st.n - 1) ≤ (st.mPos : ℝ) + ((st.n - 1 : ℕ) : ℝ) ∧
  (st.mNeg : ℝ) ≤ (primorialScale : ℝ) * mNegReal (st.n - 1) ∧
  (primorialScale : ℝ) * mNegReal (st.n - 1) ≤ (st.mNeg : ℝ) + ((st.n - 1 : ℕ) : ℝ) ∧
  (st.mlogPos : ℝ) ≤ (primorialScale : ℝ) * mlogPosReal (st.n - 1) ∧
  (primorialScale : ℝ) * mlogPosReal (st.n - 1) ≤ (st.mlogPos : ℝ) + (st.errMlog : ℝ) ∧
  (st.mlogNeg : ℝ) ≤ (primorialScale : ℝ) * mlogNegReal (st.n - 1) ∧
  (primorialScale : ℝ) * mlogNegReal (st.n - 1) ≤ (st.mlogNeg : ℝ) + (st.errMlog : ℝ) ∧
  (st.SL : ℝ) ≤ (primorialScale : ℝ) * vonMangoldtReciprocalSum ((st.n - 1 : ℕ) : ℝ) ∧
  (primorialScale : ℝ) * vonMangoldtReciprocalSum ((st.n - 1 : ℕ) : ℝ) ≤
    (st.SL : ℝ) + (st.errSL : ℝ) ∧
  (st.Llog : ℝ) ≤ (primorialScale : ℝ) * lamLogReal (st.n - 1) ∧
  (primorialScale : ℝ) * lamLogReal (st.n - 1) ≤ (st.Llog : ℝ) + (st.errLlog : ℝ)

/-- Maximum of two natural numbers using kernel `Nat.ble`. -/
@[expose] def certMaxNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

/-- Fixed-point lower bound on $S \Lambda(n)$ given $g = \gcd(n, P_{313})$ and
$L \approx S \log n$. -/
@[expose] def certLamLp (n g L : ℕ) : ℕ :=
  match Nat.ble n 1 with
  | true => 0
  | false =>
    match Nat.beq g 1 with
    | true => L
    | false =>
      match Nat.ble g 313 with
      | false => 0
      | true =>
        let lp := (primeLogData g).1
        match Bool.and (Nat.ble 1 lp) (isPrimePowDiv 17 n g) with
        | true => lp
        | false => 0

/-- Fixed-point upper slack on $S \Lambda(n) - \mathrm{certLamLp}(n, g, L)$. -/
@[expose] def certLamEp (g Lerr : ℕ) : ℕ :=
  match Nat.beq g 1 with
  | true => Lerr
  | false => (primeLogData g).2

/-- Single-step accumulator update from index $n$ to $n + 1$. -/
@[expose] def certStepAcc (st : CertAccState) (dL dE : ℕ) : CertAccState :=
  let n := st.n
  let L := st.L
  let Lerr := st.Lerr
  let g := Nat.gcd n primorial313
  let mu := muFastCode n g
  let mPos' := match Nat.beq mu 1 with
    | true => Nat.add st.mPos (Nat.div primorialScale n) | false => st.mPos
  let mlogPos' := match Nat.beq mu 1 with
    | true => Nat.add st.mlogPos (Nat.div L n) | false => st.mlogPos
  let mNeg' := match Nat.beq mu 2 with
    | true => Nat.add st.mNeg (Nat.div primorialScale n) | false => st.mNeg
  let mlogNeg' := match Nat.beq mu 2 with
    | true => Nat.add st.mlogNeg (Nat.div L n) | false => st.mlogNeg
  let errMlog' := match Nat.beq mu 0 with
    | true => st.errMlog | false => Nat.add st.errMlog (Nat.add (Nat.div Lerr n) 2)
  let lp := certLamLp n g L
  let ep := certLamEp g Lerr
  let sn := Nat.mul primorialScale n
  let SL' := match Nat.beq lp 0 with
    | true => st.SL | false => Nat.add st.SL (Nat.div lp n)
  let errSL' := match Nat.beq lp 0 with
    | true => st.errSL | false => Nat.add st.errSL (Nat.add (Nat.div ep n) 2)
  let Llog' := match Nat.beq lp 0 with
    | true => st.Llog | false => Nat.add st.Llog (Nat.div (Nat.mul lp L) sn)
  let errLlog' := match Nat.beq lp 0 with
    | true => st.errLlog
    | false =>
      Nat.add st.errLlog
        (Nat.add (Nat.div (Nat.add (Nat.mul lp Lerr)
          (Nat.add (Nat.mul ep L) (Nat.mul ep Lerr))) sn) 2)
  ⟨Nat.add n 1, Nat.add L dL, Nat.add Lerr dE,
    mPos', mNeg', mlogPos', mlogNeg', errMlog', SL', errSL', Llog', errLlog'⟩

/-- Boolean equality test on `CertAccState` for chunk boundary checkpoints. -/
@[expose] def certEqState (s t : CertAccState) : Bool :=
  Nat.beq s.n t.n && Nat.beq s.L t.L && Nat.beq s.Lerr t.Lerr &&
  Nat.beq s.mPos t.mPos && Nat.beq s.mNeg t.mNeg &&
  Nat.beq s.mlogPos t.mlogPos && Nat.beq s.mlogNeg t.mlogNeg &&
  Nat.beq s.errMlog t.errMlog && Nat.beq s.SL t.SL &&
  Nat.beq s.errSL t.errSL && Nat.beq s.Llog t.Llog && Nat.beq s.errLlog t.errLlog

/-- Fixed-point upper bound on $S |E_1(y)|$ over $y \in [n, n + 1]$. -/
@[expose] def certE1IntBound (L Lnext LerrNext SL errSL : ℕ) : ℕ :=
  certMaxNat (Nat.sub (Nat.add (Nat.add SL errSL) 577220000000) L)
    (Nat.sub (Nat.add Lnext LerrNext) (Nat.add SL 577210000000))

/-- Fixed-point upper bound on $S |E_2(c, n)|$ using Euler–Mascheroni enclosure $[g_{\mathrm{lo}},
g_{\mathrm{hi}}] / S$. -/
@[expose] def certE2PointBound (L Lerr SL errSL Llog errLlog gLo gHi : ℕ) : ℕ :=
  let Lu := Nat.add L Lerr
  let posLo := Nat.add (Nat.div (Nat.mul SL L) primorialScale)
    (Nat.div (Nat.mul gLo L) primorialScale)
  let posHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add SL errSL) Lu) primorialScale)
    (Nat.div (Nat.mul gHi Lu) primorialScale)) 2
  let negLo := Nat.add (Nat.add Llog (Nat.div (Nat.mul L L) 2000000000000)) 187520000000
  let negHi := Nat.add (Nat.add (Nat.add Llog errLlog)
    (Nat.add (Nat.div (Nat.mul Lu Lu) 2000000000000) 1)) 187590000000
  certMaxNat (Nat.sub posHi negLo) (Nat.sub negHi posLo)

/-- Per-step steady-state checker for $n \ge 1000$ with bin bounds $(b_1, b_2)$. -/
@[expose] def checkSteady (b1 b2 n L Lerr Lnext LerrNext mPos mNeg mlogPos mlogNeg errMlog
    SL errSL Llog errLlog : ℕ) : Bool :=
  let Lu := Nat.add L Lerr
  let cmPosLo := Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg
  let cmPosHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n) Lu) primorialScale) 1)
    (Nat.add mlogNeg errMlog)
  let cmNegLo := Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos
  let cmNegHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n) Lu) primorialScale) 1)
    (Nat.add mlogPos errMlog)
  let e1M := certE1IntBound L Lnext LerrNext SL errSL
  let e2N := certE2PointBound L Lerr SL errSL Llog errLlog 577215000000 577216000000
  Bool.and (Nat.ble (Nat.add mPos n) (Nat.add mNeg 16000000000))
    (Bool.and (Nat.ble (Nat.add mNeg n) (Nat.add mPos 16000000000))
      (Bool.and (Nat.ble cmPosHi (Nat.add cmNegLo 1000800000000))
        (Bool.and (Nat.ble (Nat.add cmNegHi primorialScale) (Nat.add cmPosLo 800000000))
          (Bool.and (Nat.ble e1M b1)
            (Nat.ble (Nat.add (Nat.add e2N (Nat.div e1M n)) 1) b2)))))

/-- Pure natural-number steady-state verification loop for $n \ge 1000$ ending at `target`. -/
@[expose] def steadyLoop (dE b1 b2 : ℕ) (target : CertAccState) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog =>
    certEqState ⟨n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog⟩ target
  | k + 1, n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog =>
    let dL := Nat.div 2000000000000 (Nat.add (Nat.mul 2 n) 1)
    let st' := certStepAcc
      ⟨n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog⟩ dL dE
    match checkSteady b1 b2 n L Lerr st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg
            st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog with
    | false => false
    | true =>
      steadyLoop dE b1 b2 target k st'.n st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg
        st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog
termination_by structural k => k

/-- Per-step low-range checker for $1 \le n \le 999$, including cutoff $Y = 200$ and
bins $0$--$1$. -/
@[expose] def checkLow (n L Lerr dL dE mPos mNeg mlogPos mlogNeg errMlog
    SL errSL Llog errLlog intE1 : ℕ) : Bool :=
  let Lnext := Nat.add L dL
  let LerrNext := Nat.add Lerr dE
  let Lu := Nat.add L Lerr
  let cmPosLo := Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg
  let cmPosHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n) Lu) primorialScale) 1)
    (Nat.add mlogNeg errMlog)
  let cmNegLo := Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos
  let cmNegHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n) Lu) primorialScale) 1)
    (Nat.add mlogPos errMlog)
  match Nat.ble cmPosHi (Nat.add cmNegLo 1003030000000) with
  | false => false
  | true =>
    match Nat.ble 200 n with
    | false => true
    | true =>
      let ok2 :=
        let c2 := Bool.and (Nat.ble cmPosHi (Nat.add cmNegLo 1001500000000))
          (Nat.ble (Nat.add cmNegHi primorialScale) (Nat.add cmPosLo 1500000000))
        match Nat.ble 500 n with
        | false => c2
        | true =>
          Bool.and c2 (Bool.and
            (Bool.and (Nat.ble (Nat.add mPos n) (Nat.add mNeg 16000000000))
              (Nat.ble (Nat.add mNeg n) (Nat.add mPos 16000000000)))
            (Bool.and (Nat.ble cmPosHi (Nat.add cmNegLo 1000800000000))
              (Nat.ble (Nat.add cmNegHi primorialScale) (Nat.add cmPosLo 800000000))))
      match ok2 with
      | false => false
      | true =>
        let e1N := certE1IntBound L L Lerr SL errSL
        let e1M := certE1IntBound L Lnext LerrNext SL errSL
        let ok3 :=
          match Nat.beq n 200 with
          | false => true
          | true =>
            let e2N3 := certE2PointBound L Lerr SL errSL Llog errLlog 577210000000 577220000000
            Bool.and (Nat.ble (Nat.add (Nat.add SL errSL) e1N) 4810000000000)
              (Nat.ble (Nat.add e2N3 intE1) 810000000000)
        let e2N := certE2PointBound L Lerr SL errSL Llog errLlog 577215000000 577216000000
        let e2Int := Nat.add (Nat.add e2N (Nat.div e1M n)) 1
        let b1 := match Nat.ble 400 n with | true => 25600000000 | false => 43600000000
        let b2 := match Nat.ble 400 n with | true => 820000000 | false => 1390000000
        Bool.and ok3 (Bool.and (Nat.ble e1M b1) (Nat.ble e2Int b2))

/-- Pure natural-number low-range verification loop for $1 \le n \le 999$ ending at `target`. -/
@[expose] def lowLoop (target : CertAccState) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog, _ =>
    certEqState ⟨n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog⟩ target
  | k + 1, n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog, intE1 =>
    let dL := artanhLogStep n
    let dE := artanhLogErr n
    let st' := certStepAcc
      ⟨n, L, Lerr, mPos, mNeg, mlogPos, mlogNeg, errMlog, SL, errSL, Llog, errLlog⟩ dL dE
    let e1M := certE1IntBound L st'.L st'.Lerr st'.SL st'.errSL
    let intE1' := match Nat.ble 200 n with
      | true => intE1
      | false => Nat.add intE1 (Nat.add (Nat.div (Nat.mul (Nat.add dL dE) e1M)
          primorialScale) 1)
    match checkLow n L Lerr dL dE st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg st'.errMlog
            st'.SL st'.errSL st'.Llog st'.errLlog intE1' with
    | false => false
    | true =>
      lowLoop target k st'.n st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg st'.errMlog
        st'.SL st'.errSL st'.Llog st'.errLlog intE1'
termination_by structural k => k

/-! ### 3. Soundness Proofs for the Accumulator Step and Verification Loops -/

private theorem certEqState_eq {s t : CertAccState} (h : certEqState s t = true) : s = t := by
  cases s; cases t
  simp only [certEqState, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

private theorem nat_sub_abs_le {x : ℝ} {a b c d M : ℕ}
    (hlo : (a : ℝ) - (d : ℝ) ≤ x) (hhi : x ≤ (b : ℝ) - (c : ℝ))
    (hM : certMaxNat (Nat.sub b c) (Nat.sub d a) ≤ M) :
    |x| ≤ (M : ℝ) := by
  have h12 : Nat.sub b c ≤ M ∧ Nat.sub d a ≤ M := by
    unfold certMaxNat at hM
    cases hb : Nat.ble (Nat.sub b c) (Nat.sub d a) with
    | true => rw [hb] at hM; exact ⟨le_trans (Nat.ble_eq.mp hb) hM, hM⟩
    | false =>
      rw [hb] at hM
      have hgt : Nat.sub d a ≤ Nat.sub b c := by
        by_contra hnot
        have : Nat.ble (Nat.sub b c) (Nat.sub d a) = true := Nat.ble_eq.mpr (by omega)
        rw [this] at hb; exact Bool.noConfusion hb
      exact ⟨hM, le_trans hgt hM⟩
  have hsub_le : ∀ {p q : ℕ}, Nat.sub p q ≤ M → (p : ℝ) - (q : ℝ) ≤ (M : ℝ) := by
    intro p q hpq
    by_cases hqp : q ≤ p
    · have : ((p - q : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hpq
      rw [Nat.cast_sub hqp] at this; exact this
    · have : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) M]
  have hb1 := hsub_le h12.1; have hb2 := hsub_le h12.2
  rw [abs_le]; constructor <;> linarith

private theorem mul_nat_div_bounds {x y : ℝ} {a ae b be : ℕ}
    (hx1 : (a : ℝ) ≤ (primorialScale : ℝ) * x)
    (hx2 : (primorialScale : ℝ) * x ≤ (a : ℝ) + (ae : ℝ))
    (hy1 : (b : ℝ) ≤ (primorialScale : ℝ) * y)
    (hy2 : (primorialScale : ℝ) * y ≤ (b : ℝ) + (be : ℝ)) :
    ((Nat.div (Nat.mul a b) primorialScale : ℕ) : ℝ) ≤ (primorialScale : ℝ) * (x * y) ∧
    (primorialScale : ℝ) * (x * y) ≤
      ((Nat.div (Nat.mul (Nat.add a ae) (Nat.add b be)) primorialScale : ℕ) : ℝ) + 1 := by
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by norm_num [primorialScale]
  have h1 := (nat_div_bounds_real (Nat.mul a b) primorialScale (by norm_num [primorialScale])).1
  have h2 := (nat_div_bounds_real (Nat.mul (Nat.add a ae) (Nat.add b be))
    primorialScale (by norm_num [primorialScale])).2
  have hx0 : 0 ≤ (primorialScale : ℝ) * x := le_trans (Nat.cast_nonneg a) hx1
  have hy0 : 0 ≤ (primorialScale : ℝ) * y := le_trans (Nat.cast_nonneg b) hy1
  have hprod1 : ((Nat.mul a b : ℕ) : ℝ) ≤
    ((primorialScale : ℝ) * x) * ((primorialScale : ℝ) * y) := by
    change ((a * b : ℕ) : ℝ) ≤ _; push_cast; exact mul_le_mul hx1 hy1 (Nat.cast_nonneg b) hx0
  have hprod2 : ((primorialScale : ℝ) * x) * ((primorialScale : ℝ) * y) ≤
      ((Nat.mul (Nat.add a ae) (Nat.add b be) : ℕ) : ℝ) := by
    change _ ≤ (((a + ae) * (b +
      be) : ℕ) : ℝ); push_cast; exact mul_le_mul hx2 hy2 hy0 (by positivity)
  have hEq : ((primorialScale : ℝ) * x) * ((primorialScale : ℝ) * y) / (primorialScale : ℝ) =
      (primorialScale : ℝ) * (x * y) := by field_simp [hSpos.ne']
  exact ⟨le_trans h1 (by rw [← hEq]; exact div_le_div_of_nonneg_right hprod1 hSpos.le),
    le_trans (by rw [← hEq]; exact div_le_div_of_nonneg_right hprod2 hSpos.le) h2⟩

private theorem sq_half_nat_div_bounds {y : ℝ} {b be : ℕ}
    (hy1 : (b : ℝ) ≤ (primorialScale : ℝ) * y)
    (hy2 : (primorialScale : ℝ) * y ≤ (b : ℝ) + (be : ℝ)) :
    ((Nat.div (Nat.mul b b) 2000000000000 : ℕ) : ℝ) ≤ (primorialScale : ℝ) * (y ^ 2 / 2) ∧
    (primorialScale : ℝ) * (y ^ 2 / 2) ≤
      ((Nat.div (Nat.mul (Nat.add b be) (Nat.add b be)) 2000000000000 : ℕ) : ℝ) + 1 := by
  have hS : (primorialScale : ℝ) = 1000000000000 := primorialScale_cast
  have h2S : (0 : ℝ) < (2000000000000 : ℕ) := by norm_num
  have hp1 : ((Nat.mul b b : ℕ) : ℝ) ≤ ((primorialScale : ℝ) * y) ^ 2 := by
    change ((b * b : ℕ) : ℝ) ≤ _; push_cast; nlinarith
  have hp2 : ((primorialScale : ℝ) * y) ^ 2 ≤
      ((Nat.mul (Nat.add b be) (Nat.add b be) : ℕ) : ℝ) := by
    change _ ≤ (((b + be) * (b + be) : ℕ) : ℝ); push_cast; nlinarith
  have hEq : ((primorialScale : ℝ) * y) ^ 2 / ((2000000000000 : ℕ) : ℝ) =
      (primorialScale : ℝ) * (y ^ 2 / 2) := by rw [hS]; norm_num; ring
  exact ⟨le_trans (nat_div_bounds_real (Nat.mul b b) 2000000000000 (by omega)).1
      (by rw [← hEq]; exact div_le_div_of_nonneg_right hp1 h2S.le),
    le_trans (by rw [← hEq]; exact div_le_div_of_nonneg_right hp2 h2S.le)
      (nat_div_bounds_real (Nat.mul (Nat.add b be) (Nat.add b be)) 2000000000000 (by omega)).2⟩

private theorem accStep_sound {st : CertAccState} (hinv : CertAccInv st) (hn : st.n ≤ 100000)
    {dL dE : ℕ}
    (hdL1 : (dL : ℝ) ≤ (primorialScale : ℝ) * Real.log (((st.n + 1 : ℕ) : ℝ) / (st.n : ℝ)))
    (hdL2 : (primorialScale : ℝ) * Real.log (((st.n + 1 : ℕ) : ℝ) / (st.n : ℝ)) ≤
      (dL : ℝ) + (dE : ℝ))
    (hdLpos : st.n = 1 → 1 ≤ dL) :
    CertAccInv (certStepAcc st dL dE) := by
  rcases hinv with ⟨hn1, hLpos, hL1, hL2, hmP1, hmP2, hmN1, hmN2,
    hmlP1, hmlP2, hmlN1, hmlN2, hSL1, hSL2, hLl1, hLl2⟩
  set n := st.n
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by norm_num [primorialScale]
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hNotMem : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  have hlogAdd : Real.log ((n + 1 : ℕ) : ℝ) =
      Real.log (n : ℝ) + Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Real.log_div (by positivity) (by positivity)]; ring
  have hmu := muFastCode_sound hn1 hn
  set g := Nat.gcd n primorial313
  set mu := muFastCode n g
  have hmu1 : (Nat.beq mu 1 = true) ↔ μ n = 1 := by
    rw [Nat.beq_eq]; constructor
    · intro h; rw [← hmu, h]; rfl
    · intro h
      have h' : (match mu with | 1 => (1 : ℤ) | 2 => -1 | _ => 0) = 1 := hmu.trans h
      rcases hm : mu with _ | _ | _ | _ <;> simp [hm] at h' ⊢
  have hmu2 : (Nat.beq mu 2 = true) ↔ μ n = -1 := by
    rw [Nat.beq_eq]; constructor
    · intro h; rw [← hmu, h]; rfl
    · intro h
      have h' : (match mu with | 1 => (1 : ℤ) | 2 => -1 | _ => 0) = -1 := hmu.trans h
      rcases hm : mu with _ | _ | _ | _ <;> simp [hm] at h' ⊢
  have hdivS := nat_div_bounds_real primorialScale n (by omega)
  have hdivL := nat_div_bounds_real st.L n (by omega)
  have hdivLe := nat_div_bounds_real st.Lerr n (by omega)
  have hlogn_div_lo :
      ((Nat.div st.L n : ℕ) : ℝ) ≤ (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
    rw [show (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) =
        ((primorialScale : ℝ) * Real.log (n : ℝ)) / (n : ℝ) by ring]
    exact le_trans hdivL.1 (div_le_div_of_nonneg_right hL1 hnPos.le)
  have hlogn_div_hi : (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤
      ((Nat.div st.L n : ℕ) : ℝ) + ((Nat.div st.Lerr n : ℕ) : ℝ) + 2 := by
    rw [show (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) =
        ((primorialScale : ℝ) * Real.log (n : ℝ)) / (n : ℝ) by ring]
    have h1 := div_le_div_of_nonneg_right hL2 hnPos.le
    rw [add_div] at h1; linarith [hdivL.2, hdivLe.2]
  have hcastN : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have herrLe : (st.errMlog : ℝ) ≤
      ((match Nat.beq mu 0 with
        | true => st.errMlog
        | false => Nat.add st.errMlog (Nat.add (Nat.div st.Lerr n) 2) : ℕ) : ℝ) := by
    cases Nat.beq mu 0 with
    | true => exact le_refl _
    | false => exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  set lp := certLamLp n g st.L
  set ep := certLamEp g st.Lerr
  have hlamSound :
      (lp = 0 → Λ n = 0) ∧
      (lp ≠ 0 → (lp : ℝ) ≤ (primorialScale : ℝ) * Λ n ∧
        (primorialScale : ℝ) * Λ n ≤ (lp : ℝ) + (ep : ℝ)) := by
    have hvM := vonMangoldt_eq_log_lamFast hn1 hn
    by_cases hnEq1 : n = 1
    · have hble : Nat.ble n 1 = true := Nat.ble_eq.mpr (by omega)
      have hlp0 : lp = 0 := by simp [lp, certLamLp, hble]
      exact ⟨fun _ ↦ by rw [hnEq1, ArithmeticFunction.vonMangoldt_apply_one], fun h ↦ absurd hlp0 h⟩
    · have hble : Nat.ble n 1 = false := by
        cases hb : Nat.ble n 1 with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
      have hLge1 : 1 ≤ st.L := hLpos (by omega)
      have hlf_eq := lamFast_of_one_lt (n := n) (by omega)
      dsimp only at hlf_eq
      by_cases hg1 : g = 1
      · have hg1T : Nat.beq g 1 = true := Nat.beq_eq.mpr hg1
        have hlpEq : lp = st.L := by simp [lp, certLamLp, hble, hg1T]
        have hepEq : ep = st.Lerr := by simp [ep, certLamEp, hg1T]
        have hlf : lamFast n = n := by simpa [g, hg1] using hlf_eq
        rw [hlf] at hvM
        exact ⟨fun h ↦ by omega, fun _ ↦ by rw [hlpEq, hepEq, hvM]; exact ⟨hL1, hL2⟩⟩
      · have hg1F : Nat.beq g 1 = false := by
          cases hb : Nat.beq g 1 with | false => rfl | true => exact absurd (Nat.beq_eq.mp hb) hg1
        by_cases hle313 : g ≤ 313
        · have hleT : Nat.ble g 313 = true := Nat.ble_eq.mpr hle313
          by_cases hcond :
              Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) = true
          · have hlpEq : lp = (primeLogData g).1 := by simp [lp, certLamLp, hble, hg1F, hleT, hcond]
            have hepEq : ep = (primeLogData g).2 := by simp [ep, certLamEp, hg1F]
            have hlf : lamFast n = g := by simpa [g, hg1, hle313, hcond] using hlf_eq
            rw [hlf] at hvM
            have hpos1 : Nat.ble 1 (primeLogData g).1 = true := (Bool.and_eq_true _ _ |>.mp hcond).1
            have hgPos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
            have hpb := primeLogData_bounds hgPos hle313 hpos1
            exact ⟨fun h ↦ by have := Nat.ble_eq.mp hpos1; omega,
              fun _ ↦ by rw [hlpEq, hepEq, hvM]; exact hpb⟩
          · have hcondF :
                Bool.and (Nat.ble 1 (primeLogData g).1) (isPrimePowDiv 17 n g) = false :=
              Bool.eq_false_iff.mpr hcond
            have hlp0 : lp = 0 := by simp [lp, certLamLp, hble, hg1F, hleT, hcondF]
            have hlf : lamFast n = 1 := by simpa [g, hg1, hle313, hcond] using hlf_eq
            rw [hlf, Nat.cast_one, Real.log_one] at hvM
            exact ⟨fun _ ↦ hvM, fun h ↦ absurd hlp0 h⟩
        · have hleF : Nat.ble g 313 = false := by
            cases hb : Nat.ble g 313 with
            | false => rfl | true => exact absurd (Nat.ble_eq.mp hb) hle313
          have hlp0 : lp = 0 := by simp [lp, certLamLp, hble, hg1F, hleF]
          have hlf : lamFast n = 1 := by simpa [g, hg1, hle313] using hlf_eq
          rw [hlf, Nat.cast_one, Real.log_one] at hvM
          exact ⟨fun _ ↦ hvM, fun h ↦ absurd hlp0 h⟩
  have hSub : Nat.add n 1 - 1 = n := by change n + 1 - 1 = n; omega
  have hSL1' : (st.SL : ℝ) ≤ (primorialScale : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), Λ k / (k : ℝ) := by
    simpa only [vonMangoldtReciprocalSum_eq_sum, Nat.floor_natCast] using hSL1
  have hSL2' : (primorialScale : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), Λ k / (k : ℝ) ≤
      (st.SL : ℝ) + (st.errSL : ℝ) := by
    simpa only [vonMangoldtReciprocalSum_eq_sum, Nat.floor_natCast] using hSL2
  have hsnCast : ((Nat.mul primorialScale n : ℕ) : ℝ) = (primorialScale : ℝ) * (n : ℝ) := by
    change ((primorialScale * n : ℕ) : ℝ) = _; push_cast; rfl
  rw [mPosReal] at hmP1 hmP2
  rw [mNegReal] at hmN1 hmN2
  rw [mlogPosReal] at hmlP1 hmlP2
  rw [mlogNegReal] at hmlN1 hmlN2
  rw [lamLogReal] at hLl1 hLl2
  have hstep_m : ∀ (b : Bool) (P : Prop) [Decidable P] (a inc : ℕ) (S0 x : ℝ),
      (b = true ↔ P) → (a : ℝ) ≤ S0 → S0 ≤ (a : ℝ) + ((n - 1 : ℕ) : ℝ) →
      (inc : ℝ) ≤ x → x ≤ (inc : ℝ) + 1 →
      (((match b with | true => Nat.add a inc | false => a : ℕ) : ℝ) ≤
        (if P then x else 0) + S0) ∧
      ((if P then x else 0) + S0 ≤
        ((match b with | true => Nat.add a inc | false => a : ℕ) : ℝ) + (n : ℝ)) := by
    intro b P _ a inc S0 x hiff h1 h2 hx1 hx2
    cases b with
    | true =>
      simp only [hiff.mp rfl, ↓reduceIte]; change ((a + inc : ℕ) : ℝ) ≤ _ ∧
        _ ≤ ((a + inc : ℕ) : ℝ) + _
      rw [Nat.cast_add]; exact ⟨by linarith, by linarith⟩
    | false =>
      have hnp : ¬P := fun h ↦ Bool.false_ne_true (hiff.mpr h)
      simp only [hnp, ↓reduceIte, zero_add]; exact ⟨h1, by linarith⟩
  have hstep_mlog : ∀ (c0 : ℕ) (P : Prop) [Decidable P] (a : ℕ) (S0 : ℝ),
      c0 ≠ 0 → (Nat.beq mu c0 = true ↔ P) →
      (a : ℝ) ≤ S0 → S0 ≤ (a : ℝ) + (st.errMlog : ℝ) →
      (((match Nat.beq mu c0 with | true => Nat.add a (Nat.div st.L n) | false => a : ℕ) : ℝ) ≤
        (if P then (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) else 0) + S0) ∧
      ((if P then (primorialScale : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) else 0) + S0 ≤
        ((match Nat.beq mu c0 with | true => Nat.add a (Nat.div st.L n) | false => a : ℕ) : ℝ) +
          ((match Nat.beq mu 0 with
            | true => st.errMlog | false => Nat.add st.errMlog (Nat.add (Nat.div st.Lerr n) 2)
            : ℕ) : ℝ)) := by
    intro c0 P _ a S0 hc0 hiff h1 h2
    cases hb : Nat.beq mu c0 with
    | true =>
      have hne0 : Nat.beq mu 0 = false := by
        have hEq : mu = c0 := Nat.beq_eq.mp hb
        cases h0 : Nat.beq mu 0 with
        | false => rfl
        | true => exact absurd (hEq.symm.trans (Nat.beq_eq.mp h0)) hc0
      simp only [hiff.mp hb, hne0, ↓reduceIte]
      change ((a + Nat.div st.L n : ℕ) : ℝ) ≤ _ ∧
        _ ≤ ((a + Nat.div st.L n : ℕ) : ℝ) + ((st.errMlog + (Nat.div st.Lerr n + 2) : ℕ) : ℝ)
      push_cast; exact ⟨by linarith [hlogn_div_lo], by linarith [hlogn_div_hi]⟩
    | false =>
      have hnp : ¬P := fun h ↦ by rw [hiff.mpr h] at hb; exact Bool.noConfusion hb
      simp only [hnp, ↓reduceIte, zero_add]; exact ⟨h1, by linarith [herrLe]⟩
  have hSdiv : ((Nat.div primorialScale n : ℕ) : ℝ) ≤ (primorialScale : ℝ) * (1 / (n : ℝ)) ∧
      (primorialScale : ℝ) * (1 / (n : ℝ)) ≤ ((Nat.div primorialScale n : ℕ) : ℝ) + 1 := by
    simpa only [mul_one_div] using hdivS
  have hmP := hstep_m (Nat.beq mu 1) (μ n = 1) st.mPos (Nat.div primorialScale n) _ _
    hmu1 hmP1 hmP2 hSdiv.1 hSdiv.2
  have hmN := hstep_m (Nat.beq mu 2) (μ n = -1) st.mNeg (Nat.div primorialScale n) _ _
    hmu2 hmN1 hmN2 hSdiv.1 hSdiv.2
  have hmlP := hstep_mlog 1 (μ n = 1) st.mlogPos _ (by decide) hmu1 hmlP1 hmlP2
  have hmlN := hstep_mlog 2 (μ n = -1) st.mlogNeg _ (by decide) hmu2 hmlN1 hmlN2
  refine ⟨by change 1 ≤ n + 1; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; change 1 ≤ st.L + dL
    by_cases h1 : n = 1
    · have := hdLpos h1; omega
    · have := hLpos (by omega); omega
  · change ((st.L + dL : ℕ) : ℝ) ≤ (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
    rw [hlogAdd, mul_add, Nat.cast_add st.L]; linarith
  · change (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
      ((st.L + dL : ℕ) : ℝ) + ((st.Lerr + dE : ℕ) : ℝ)
    rw [hlogAdd, mul_add, Nat.cast_add st.L, Nat.cast_add st.Lerr]; linarith
  · dsimp only [certStepAcc]; rw [hSub, mPosReal, hIcc, Finset.sum_insert hNotMem, mul_add, mul_ite,
    mul_zero]; exact hmP.1
  · dsimp only [certStepAcc]; rw [hSub, mPosReal, hIcc, Finset.sum_insert hNotMem, mul_add, mul_ite,
    mul_zero]; exact hmP.2
  · dsimp only [certStepAcc]; rw [hSub, mNegReal, hIcc, Finset.sum_insert hNotMem, mul_add, mul_ite,
    mul_zero]; exact hmN.1
  · dsimp only [certStepAcc]; rw [hSub, mNegReal, hIcc, Finset.sum_insert hNotMem, mul_add, mul_ite,
    mul_zero]; exact hmN.2
  · dsimp only [certStepAcc]; rw [hSub, mlogPosReal, hIcc, Finset.sum_insert hNotMem, mul_add,
    mul_ite, mul_zero]; exact hmlP.1
  · dsimp only [certStepAcc]; rw [hSub, mlogPosReal, hIcc, Finset.sum_insert hNotMem, mul_add,
    mul_ite, mul_zero]; exact hmlP.2
  · dsimp only [certStepAcc]; rw [hSub, mlogNegReal, hIcc, Finset.sum_insert hNotMem, mul_add,
    mul_ite, mul_zero]; exact hmlN.1
  · dsimp only [certStepAcc]; rw [hSub, mlogNegReal, hIcc, Finset.sum_insert hNotMem, mul_add,
    mul_ite, mul_zero]; exact hmlN.2
  · dsimp only [certStepAcc]
    rw [hSub, vonMangoldtReciprocalSum_eq_sum, Nat.floor_natCast, hIcc, Finset.sum_insert hNotMem]
    cases hb : Nat.beq lp 0 with
    | true => simp only [hlamSound.1 (Nat.beq_eq.mp hb), zero_div, zero_add]; exact hSL1'
    | false =>
      have hne : lp ≠ 0 := fun h ↦ by rw [Nat.beq_eq.mpr h] at hb; exact Bool.noConfusion hb
      change ((st.SL + Nat.div lp n : ℕ) : ℝ) ≤ _; rw [Nat.cast_add, mul_add]
      have hterm : ((Nat.div lp n : ℕ) : ℝ) ≤ (primorialScale : ℝ) * (Λ n / (n : ℝ)) := by
        rw [show (primorialScale : ℝ) * (Λ n / (n : ℝ)) = ((primorialScale : ℝ) * Λ n) / (n : ℝ)
          by ring]
        exact le_trans (nat_div_bounds_real lp n (by omega)).1
          (div_le_div_of_nonneg_right (hlamSound.2 hne).1 hnPos.le)
      linarith
  · dsimp only [certStepAcc]
    rw [hSub, vonMangoldtReciprocalSum_eq_sum, Nat.floor_natCast, hIcc, Finset.sum_insert hNotMem]
    cases hb : Nat.beq lp 0 with
    | true => simp only [hlamSound.1 (Nat.beq_eq.mp hb), zero_div, zero_add]; exact hSL2'
    | false =>
      have hne : lp ≠ 0 := fun h ↦ by rw [Nat.beq_eq.mpr h] at hb; exact Bool.noConfusion hb
      change _ ≤ ((st.SL + Nat.div lp n : ℕ) : ℝ) + ((st.errSL + (Nat.div ep n + 2) : ℕ) : ℝ)
      rw [mul_add]; push_cast
      have h1 := div_le_div_of_nonneg_right (hlamSound.2 hne).2 hnPos.le
      rw [add_div] at h1
      have hEq : (primorialScale : ℝ) * (Λ n / (n : ℝ)) =
        ((primorialScale : ℝ) * Λ n) / (n : ℝ) := by
        ring
      linarith [(nat_div_bounds_real lp n (by omega)).2, (nat_div_bounds_real ep n (by omega)).2]
  · dsimp only [certStepAcc]; rw [hSub, lamLogReal, hIcc, Finset.sum_insert hNotMem]
    cases hb : Nat.beq lp 0 with
    | true => simp only [hlamSound.1 (Nat.beq_eq.mp hb), zero_mul, zero_div, zero_add]; exact hLl1
    | false =>
      have hne : lp ≠ 0 := fun h ↦ by rw [Nat.beq_eq.mpr h] at hb; exact Bool.noConfusion hb
      have hlp := (hlamSound.2 hne).1
      have hsnPos : 0 < Nat.mul primorialScale n :=
        Nat.mul_pos (by norm_num [primorialScale]) (by omega)
      change ((st.Llog + Nat.div (Nat.mul lp st.L) (Nat.mul primorialScale n) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add, mul_add]
      have hprod : ((Nat.mul lp st.L : ℕ) : ℝ) ≤
          ((primorialScale : ℝ) * Λ n) * ((primorialScale : ℝ) * Real.log (n : ℝ)) := by
        change ((lp * st.L : ℕ) : ℝ) ≤ _; push_cast
        exact mul_le_mul hlp hL1 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hlp)
      have hEq : ((primorialScale : ℝ) * Λ n) * ((primorialScale : ℝ) * Real.log (n : ℝ)) /
          ((Nat.mul primorialScale n : ℕ) : ℝ) =
          (primorialScale : ℝ) * (Λ n * Real.log (n : ℝ) / (n : ℝ)) := by
        rw [hsnCast]; field_simp [hSpos.ne', hnPos.ne']
      have hterm := le_trans
        (nat_div_bounds_real (Nat.mul lp st.L) (Nat.mul primorialScale n) hsnPos).1
        (hEq ▸ div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _))
      linarith
  · dsimp only [certStepAcc]; rw [hSub, lamLogReal, hIcc, Finset.sum_insert hNotMem]
    cases hb : Nat.beq lp 0 with
    | true => simp only [hlamSound.1 (Nat.beq_eq.mp hb), zero_mul, zero_div, zero_add]; exact hLl2
    | false =>
      have hne : lp ≠ 0 := fun h ↦ by rw [Nat.beq_eq.mpr h] at hb; exact Bool.noConfusion hb
      have hsnPos : 0 < Nat.mul primorialScale n :=
        Nat.mul_pos (by norm_num [primorialScale]) (by omega)
      set sn := Nat.mul primorialScale n
      set numErr := Nat.add (Nat.mul lp st.Lerr) (Nat.add (Nat.mul ep st.L) (Nat.mul ep st.Lerr))
      change _ ≤ ((st.Llog + Nat.div (Nat.mul lp st.L) sn : ℕ) : ℝ) +
        ((st.errLlog + (Nat.div numErr sn + 2) : ℕ) : ℝ)
      rw [mul_add]; push_cast
      have hprod : ((primorialScale : ℝ) * Λ n) * ((primorialScale : ℝ) * Real.log (n : ℝ)) ≤
          ((Nat.mul lp st.L : ℕ) : ℝ) + (numErr : ℝ) := by
        have h1 := mul_le_mul (hlamSound.2 hne).2 hL2 (le_trans (Nat.cast_nonneg _) hL1)
          (by positivity)
        have h2 : ((lp : ℝ) + (ep : ℝ)) * ((st.L : ℝ) + (st.Lerr : ℝ)) =
            ((Nat.mul lp st.L : ℕ) : ℝ) + (numErr : ℝ) := by
          change _ = ((lp * st.L : ℕ) : ℝ) +
            ((lp * st.Lerr + (ep * st.L + ep * st.Lerr) : ℕ) : ℝ); push_cast; ring
        linarith
      have hEq : ((primorialScale : ℝ) * Λ n) * ((primorialScale : ℝ) * Real.log (n : ℝ)) /
          (sn : ℝ) = (primorialScale : ℝ) * (Λ n * Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [sn]; rw [hsnCast]; field_simp [hSpos.ne', hnPos.ne']
      have h1 := div_le_div_of_nonneg_right hprod (Nat.cast_nonneg sn)
      rw [hEq, add_div] at h1
      linarith [(nat_div_bounds_real (Nat.mul lp st.L) sn hsnPos).2,
        (nat_div_bounds_real numErr sn hsnPos).2]

private theorem check_m_abs_sound {n mPos mNeg B : ℕ}
    (hP1 : (mPos : ℝ) ≤ (primorialScale : ℝ) * mPosReal n)
    (hP2 : (primorialScale : ℝ) * mPosReal n ≤ (mPos : ℝ) + (n : ℝ))
    (hN1 : (mNeg : ℝ) ≤ (primorialScale : ℝ) * mNegReal n)
    (hN2 : (primorialScale : ℝ) * mNegReal n ≤ (mNeg : ℝ) + (n : ℝ))
    (h1 : Nat.ble (Nat.add mPos n) (Nat.add mNeg B) = true)
    (h2 : Nat.ble (Nat.add mNeg n) (Nat.add mPos B) = true) :
    |moebiusReciprocalSum (n : ℝ)| ≤ (B : ℝ) / (primorialScale : ℝ) := by
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by norm_num [primorialScale]
  have h1' : (mPos : ℝ) + (n : ℝ) ≤ (mNeg : ℝ) + (B : ℝ) := by exact_mod_cast Nat.ble_eq.mp h1
  have h2' : (mNeg : ℝ) + (n : ℝ) ≤ (mPos : ℝ) + (B : ℝ) := by exact_mod_cast Nat.ble_eq.mp h2
  rw [moebiusReciprocalSum_nat_eq_sub, abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hSpos]; linarith
  · rw [le_div_iff₀ hSpos]; linarith

private theorem check_cm_bounds {n L Lerr mPos mNeg mlogPos mlogNeg errMlog : ℕ} (hn : 1 ≤ n)
    (hL1 : (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ))
    (hL2 : (primorialScale : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) + (Lerr : ℝ))
    (hP1 : (mPos : ℝ) ≤ (primorialScale : ℝ) * mPosReal n)
    (hP2 : (primorialScale : ℝ) * mPosReal n ≤ (mPos : ℝ) + (n : ℝ))
    (hN1 : (mNeg : ℝ) ≤ (primorialScale : ℝ) * mNegReal n)
    (hN2 : (primorialScale : ℝ) * mNegReal n ≤ (mNeg : ℝ) + (n : ℝ))
    (hmlP1 : (mlogPos : ℝ) ≤ (primorialScale : ℝ) * mlogPosReal n)
    (hmlP2 : (primorialScale : ℝ) * mlogPosReal n ≤ (mlogPos : ℝ) + (errMlog : ℝ))
    (hmlN1 : (mlogNeg : ℝ) ≤ (primorialScale : ℝ) * mlogNegReal n)
    (hmlN2 : (primorialScale : ℝ) * mlogNegReal n ≤ (mlogNeg : ℝ) + (errMlog : ℝ)) :
    let Lu := Nat.add L Lerr
    let cmPosLo := Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg
    let cmPosHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n) Lu) primorialScale) 1)
      (Nat.add mlogNeg errMlog)
    let cmNegLo := Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos
    let cmNegHi := Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n) Lu) primorialScale) 1)
      (Nat.add mlogPos errMlog)
    (cmPosLo : ℝ) - (cmNegHi : ℝ) ≤
      (primorialScale : ℝ) * ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1 ∧
    (primorialScale : ℝ) * ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1 ≤
      (cmPosHi : ℝ) - (cmNegLo : ℝ) := by
  have hcm := checkMoebiusSum_eq_affine hn (le_refl (n : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)
  have hmPL := mul_nat_div_bounds hP1 hP2 hL1 hL2
  have hmNL := mul_nat_div_bounds hN1 hN2 hL1 hL2
  rw [hcm]
  have hEq : (primorialScale : ℝ) *
      ((mPosReal n - mNegReal n) * Real.log (n : ℝ) - (mlogPosReal n - mlogNegReal n)) =
      ((primorialScale : ℝ) * (mPosReal n * Real.log (n : ℝ)) +
        (primorialScale : ℝ) * mlogNegReal n) -
      ((primorialScale : ℝ) * (mNegReal n * Real.log (n : ℝ)) +
        (primorialScale : ℝ) * mlogPosReal n) := by ring
  rw [hEq]
  constructor
  · change (((Nat.div (Nat.mul mPos L) primorialScale + mlogNeg : ℕ) : ℝ) -
      (((Nat.div (Nat.mul (Nat.add mNeg n) (Nat.add L Lerr)) primorialScale + 1) +
        (mlogPos + errMlog) : ℕ) : ℝ)) ≤ _
    push_cast; linarith [hmPL.1, hmlN1, hmNL.2, hmlP2]
  · change _ ≤ ((((Nat.div (Nat.mul (Nat.add mPos n) (Nat.add L Lerr)) primorialScale + 1) +
        (mlogNeg + errMlog) : ℕ) : ℝ) -
      ((Nat.div (Nat.mul mNeg L) primorialScale + mlogPos : ℕ) : ℝ))
    push_cast; linarith [hmPL.2, hmlN2, hmNL.1, hmlP1]

private theorem check_e1_int_bound {n L Lnext LerrNext SL errSL : ℕ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hL1 : (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ))
    (hLn2 : (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (Lnext : ℝ) + (LerrNext : ℝ))
    (hSL1 : (SL : ℝ) ≤ (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ))
    (hSL2 : (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ) ≤ (SL : ℝ) + (errSL : ℝ))
    (hn : 1 ≤ n) :
    ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      |vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant| ≤
        (certE1IntBound L Lnext LerrNext SL errSL : ℝ) / (primorialScale : ℝ) := by
  intro t ht
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by rw [hS]; norm_num
  have hlog1 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ht.1) hSpos.le
  have hlog2 := mul_le_mul_of_nonneg_left
    (Real.log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2) hSpos.le
  have hγLo : (577210000000 : ℝ) ≤ (primorialScale : ℝ) * Real.eulerMascheroniConstant := by
    rw [hS]; linarith
  have hγHi : (primorialScale : ℝ) * Real.eulerMascheroniConstant ≤ 577220000000 := by
    rw [hS]; linarith
  have hhi : (primorialScale : ℝ) *
      (vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant) ≤
      ((Nat.add (Nat.add SL errSL) 577220000000 : ℕ) : ℝ) - (L : ℝ) := by
    change _ ≤ (((SL + errSL) + 577220000000 : ℕ) : ℝ) - (L : ℝ)
    push_cast; rw [mul_add, mul_sub]; linarith
  have hlo : ((Nat.add SL 577210000000 : ℕ) : ℝ) - ((Nat.add Lnext LerrNext : ℕ) : ℝ) ≤
      (primorialScale : ℝ) *
        (vonMangoldtReciprocalSum (n : ℝ) - Real.log t + Real.eulerMascheroniConstant) := by
    change ((SL + 577210000000 : ℕ) : ℝ) - ((Lnext + LerrNext : ℕ) : ℝ) ≤ _
    push_cast; rw [mul_add, mul_sub]; linarith
  have habs := nat_sub_abs_le hlo hhi (le_refl (certE1IntBound L Lnext LerrNext SL errSL))
  rw [abs_mul, abs_of_pos hSpos] at habs; exact (le_div_iff₀' hSpos).mpr habs

private theorem check_e2_point_bound {c : ℝ} {n L Lerr SL errSL Llog errLlog gLo gHi : ℕ}
    (hn : 1 ≤ n)
    (hg_lo : (gLo : ℝ) ≤ (primorialScale : ℝ) * Real.eulerMascheroniConstant)
    (hg_hi : (primorialScale : ℝ) * Real.eulerMascheroniConstant ≤ (gHi : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (hL1 : (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ))
    (hL2 : (primorialScale : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) + (Lerr : ℝ))
    (hSL1 : (SL : ℝ) ≤ (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ))
    (hSL2 : (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ) ≤ (SL : ℝ) + (errSL : ℝ))
    (hLl1 : (Llog : ℝ) ≤ (primorialScale : ℝ) * lamLogReal n)
    (hLl2 : (primorialScale : ℝ) * lamLogReal n ≤ (Llog : ℝ) + (errLlog : ℝ)) :
    |vonMangoldtErrorTwo c (n : ℝ)| ≤
      (certE2PointBound L Lerr SL errSL Llog errLlog gLo gHi : ℝ) / (primorialScale : ℝ) := by
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by rw [hS]; norm_num
  have hE2 := vonMangoldtErrorTwo_eq_smooth (c := c) hn (le_refl (n : ℝ))
    (by exact_mod_cast Nat.lt_succ_self n)
  have hSLL := mul_nat_div_bounds hSL1 hSL2 hL1 hL2
  have hgLe : gLo ≤ gHi := Nat.cast_le.mp (le_trans hg_lo hg_hi)
  have hgL := mul_nat_div_bounds (a := gLo) (ae := gHi - gLo) hg_lo
    (by rw [← Nat.cast_add, Nat.add_sub_cancel' hgLe]; exact hg_hi) hL1 hL2
  have hgL_hi : (primorialScale : ℝ) * (Real.eulerMascheroniConstant * Real.log (n : ℝ)) ≤
      ((Nat.div (Nat.mul gHi (Nat.add L Lerr)) primorialScale : ℕ) : ℝ) + 1 := by
    simpa [Nat.add_eq, Nat.add_sub_cancel' hgLe] using hgL.2
  have hsq := sq_half_nat_div_bounds hL1 hL2
  have hc1 : (187520000000 : ℝ) ≤ (primorialScale : ℝ) * c := by rw [hS]; linarith
  have hc2 : (primorialScale : ℝ) * c ≤ (187590000000 : ℝ) := by rw [hS]; linarith
  have hEq : (primorialScale : ℝ) * vonMangoldtErrorTwo c (n : ℝ) =
      ((primorialScale : ℝ) * (vonMangoldtReciprocalSum (n : ℝ) * Real.log (n : ℝ)) +
        (primorialScale : ℝ) * (Real.eulerMascheroniConstant * Real.log (n : ℝ))) -
      ((primorialScale : ℝ) * lamLogReal n +
        (primorialScale : ℝ) * (Real.log (n : ℝ) ^ 2 / 2) + (primorialScale : ℝ) * c) := by
    rw [hE2]; ring
  set Lu := Nat.add L Lerr
  have hlo : ((Nat.add (Nat.div (Nat.mul SL L) primorialScale)
        (Nat.div (Nat.mul gLo L) primorialScale) : ℕ) : ℝ) -
      ((Nat.add (Nat.add (Nat.add Llog errLlog)
        (Nat.add (Nat.div (Nat.mul Lu Lu) 2000000000000) 1)) 187590000000 : ℕ) : ℝ) ≤
      (primorialScale : ℝ) * vonMangoldtErrorTwo c (n : ℝ) := by
    rw [hEq]
    change ((Nat.div (Nat.mul SL L) primorialScale +
        Nat.div (Nat.mul gLo L) primorialScale : ℕ) : ℝ) -
      ((((Llog + errLlog) + (Nat.div (Nat.mul Lu Lu) 2000000000000 + 1)) +
        187590000000 : ℕ) : ℝ) ≤ _
    push_cast; linarith [hSLL.1, hgL.1, hLl2, hsq.2, hc2]
  have hhi : (primorialScale : ℝ) * vonMangoldtErrorTwo c (n : ℝ) ≤
      ((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add SL errSL) Lu) primorialScale)
        (Nat.div (Nat.mul gHi Lu) primorialScale)) 2 : ℕ) : ℝ) -
      ((Nat.add (Nat.add Llog (Nat.div (Nat.mul L L) 2000000000000)) 187520000000 : ℕ) : ℝ) := by
    rw [hEq]
    change _ ≤ (((Nat.div (Nat.mul (Nat.add SL errSL) Lu) primorialScale +
        Nat.div (Nat.mul gHi Lu) primorialScale) + 2 : ℕ) : ℝ) -
      (((Llog + Nat.div (Nat.mul L L) 2000000000000) + 187520000000 : ℕ) : ℝ)
    push_cast; linarith [hSLL.2, hgL_hi, hLl1, hsq.1, hc1]
  have habs := nat_sub_abs_le hlo hhi
    (le_refl (certE2PointBound L Lerr SL errSL Llog errLlog gLo gHi))
  rw [abs_mul, abs_of_pos hSpos] at habs; exact (le_div_iff₀' hSpos).mpr habs

private theorem check_e2_unit_from_nat {c : ℝ}
    {n L Lerr Lnext LerrNext SL errSL Llog errLlog b2 : ℕ}
    (hn1 : 1 ≤ n)
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (hL1 : (L : ℝ) ≤ (primorialScale : ℝ) * Real.log (n : ℝ))
    (hL2 : (primorialScale : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) + (Lerr : ℝ))
    (hLn2 : (primorialScale : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (Lnext : ℝ) + (LerrNext : ℝ))
    (hSL1 : (SL : ℝ) ≤ (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ))
    (hSL2 : (primorialScale : ℝ) * vonMangoldtReciprocalSum (n : ℝ) ≤ (SL : ℝ) + (errSL : ℝ))
    (hLl1 : (Llog : ℝ) ≤ (primorialScale : ℝ) * lamLogReal n)
    (hLl2 : (primorialScale : ℝ) * lamLogReal n ≤ (Llog : ℝ) + (errLlog : ℝ))
    (hchk : Nat.ble (Nat.add (Nat.add
      (certE2PointBound L Lerr SL errSL Llog errLlog 577215000000 577216000000)
      (Nat.div (certE1IntBound L Lnext LerrNext SL errSL) n)) 1) b2 = true)
    {y : ℝ} (hy1 : (n : ℝ) ≤ y) (hy2 : y < ((n + 1 : ℕ) : ℝ)) :
    |vonMangoldtErrorTwo c y| ≤ (b2 : ℝ) / (primorialScale : ℝ) := by
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by rw [hS]; norm_num
  have hγ2 := eulerMascheroniConstant_tight_bounds
  have hg2_lo : ((577215000000 : ℕ) : ℝ) ≤
      (primorialScale : ℝ) * Real.eulerMascheroniConstant := by rw [hS]; norm_num; linarith [hγ2.1]
  have hg2_hi : (primorialScale : ℝ) * Real.eulerMascheroniConstant ≤
      ((577216000000 : ℕ) : ℝ) := by rw [hS]; norm_num; linarith [hγ2.2]
  have he1_all := check_e1_int_bound hγ_lo hγ_hi hL1 hLn2 hSL1 hSL2 hn1
  have he2_n := check_e2_point_bound (c := c) hn1 hg2_lo hg2_hi hc_lo hc_hi
    hL1 hL2 hSL1 hSL2 hLl1 hLl2
  have htri := abs_vonMangoldtErrorTwo_unit_interval (c := c) hn1 hy1 hy2 he1_all
  set e1M := certE1IntBound L Lnext LerrNext SL errSL
  have hdivS : (e1M : ℝ) / (primorialScale : ℝ) / (n : ℝ) ≤
      (((Nat.div e1M n : ℕ) : ℝ) + 1) / (primorialScale : ℝ) := by
    rw [div_div, mul_comm (primorialScale : ℝ) (n : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right (nat_div_bounds_real e1M n (by omega)).2 hSpos.le
  have hle : ((certE2PointBound L Lerr SL errSL Llog errLlog 577215000000 577216000000 : ℝ) +
      ((Nat.div e1M n : ℕ) : ℝ) + 1) ≤ (b2 : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (Nat.ble_eq.mp hchk)
    change ((certE2PointBound L Lerr SL errSL Llog errLlog 577215000000 577216000000 +
      Nat.div e1M n + 1 : ℕ) : ℝ) ≤ (b2 : ℝ) at this
    push_cast at this; linarith
  have hsum := add_le_add he2_n hdivS
  rw [← add_div] at hsum
  exact le_trans htri (le_trans hsum (div_le_div_of_nonneg_right (by linarith) hSpos.le))

private theorem check_cm_abs_from_nat {n L Lerr mPos mNeg mlogPos mlogNeg errMlog B1 B : ℕ}
    (hB1 : (B1 : ℝ) = (primorialScale : ℝ) + (B : ℝ))
    (hcmB :
      ((Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg : ℕ) : ℝ) -
        ((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n) (Nat.add L Lerr)) primorialScale) 1)
          (Nat.add mlogPos errMlog) : ℕ) : ℝ) ≤
        (primorialScale : ℝ) * ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1 ∧
      (primorialScale : ℝ) * ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1 ≤
        ((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n) (Nat.add L Lerr)) primorialScale) 1)
          (Nat.add mlogNeg errMlog) : ℕ) : ℝ) -
        ((Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos : ℕ) : ℝ))
    (hc1 : Nat.ble
      (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n) (Nat.add L Lerr)) primorialScale) 1)
        (Nat.add mlogNeg errMlog))
      (Nat.add (Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos) B1) = true)
    (hc2 : Nat.ble
      (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n) (Nat.add L Lerr))
        primorialScale) 1) (Nat.add mlogPos errMlog)) primorialScale)
      (Nat.add (Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg) B) = true) :
    |ArithmeticFunction.checkMoebiusSum 1 1 (n : ℝ) 1 - 1| ≤
      (B : ℝ) / (primorialScale : ℝ) := by
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by norm_num [primorialScale]
  have h1' : (((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mPos n)
      (Nat.add L Lerr)) primorialScale) 1) (Nat.add mlogNeg errMlog) : ℕ) : ℝ)) ≤
      (((Nat.add (Nat.div (Nat.mul mNeg L) primorialScale) mlogPos : ℕ) : ℝ)) + (B1 : ℝ) := by
    exact_mod_cast Nat.ble_eq.mp hc1
  have h2' : (((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add mNeg n)
      (Nat.add L Lerr)) primorialScale) 1) (Nat.add mlogPos errMlog) : ℕ) : ℝ)) +
      (primorialScale : ℝ) ≤
      (((Nat.add (Nat.div (Nat.mul mPos L) primorialScale) mlogNeg : ℕ) : ℝ)) + (B : ℝ) := by
    exact_mod_cast Nat.ble_eq.mp hc2
  rw [abs_le]
  exact ⟨by rw [← neg_div, div_le_iff₀ hSpos]; linarith [hcmB.1],
    by rw [le_div_iff₀ hSpos]; linarith [hcmB.2]⟩

private theorem checkSteady_sound {b1 b2 : ℕ} {st st' : CertAccState} {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (hinv : CertAccInv st) (hinv' : CertAccInv st') (hnEq : st'.n = st.n + 1)
    (hchk : checkSteady b1 b2 st.n st.L st.Lerr st'.L st'.Lerr st'.mPos st'.mNeg
      st'.mlogPos st'.mlogNeg st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog = true) :
    |moebiusReciprocalSum (st.n : ℝ)| ≤ 16 / 1000 ∧
    |ArithmeticFunction.checkMoebiusSum 1 1 (st.n : ℝ) 1 - 1| ≤ 8 / 10000 ∧
    (∀ y : ℝ, (st.n : ℝ) ≤ y → y < ((st.n + 1 : ℕ) : ℝ) →
      |vonMangoldtErrorOne y| ≤ (b1 : ℝ) / (primorialScale : ℝ) ∧
      |vonMangoldtErrorTwo c y| ≤ (b2 : ℝ) / (primorialScale : ℝ)) := by
  rcases hinv with ⟨hn1, _, hL1, hL2, _⟩
  rcases hinv' with ⟨_, _, _, hLn2, hmP1, hmP2, hmN1, hmN2,
    hmlP1, hmlP2, hmlN1, hmlN2, hSL1, hSL2, hLl1, hLl2⟩
  have hSub : st'.n - 1 = st.n := by omega
  rw [hnEq] at hLn2
  rw [hSub] at hmP1 hmP2 hmN1 hmN2 hmlP1 hmlP2 hmlN1 hmlN2 hSL1 hSL2 hLl1 hLl2
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by rw [hS]; norm_num
  dsimp only [checkSteady] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hm1_ok, hm2_ok, hc1_ok, hc2_ok, he1_ok, he2_ok⟩
  refine ⟨?_, ?_, fun y hy1 hy2 ↦ ⟨?_, ?_⟩⟩
  · have := check_m_abs_sound hmP1 hmP2 hmN1 hmN2 hm1_ok hm2_ok; rw [hS] at this; linarith
  · have hcmB := check_cm_bounds hn1 hL1 hL2 hmP1 hmP2 hmN1 hmN2 hmlP1 hmlP2 hmlN1 hmlN2
    have := check_cm_abs_from_nat (B1 := 1000800000000) (B := 800000000)
      (by norm_num [primorialScale]) hcmB hc1_ok hc2_ok
    rw [hS] at this; linarith
  · rw [vonMangoldtErrorOne_eq_on_Ico st.n hy1 hy2]
    have he1_all := check_e1_int_bound hγ_lo hγ_hi hL1 hLn2 hSL1 hSL2 hn1
    have he1_le : (certE1IntBound st.L st'.L st'.Lerr st'.SL st'.errSL : ℝ) ≤ (b1 : ℝ) :=
      Nat.cast_le.mpr (Nat.ble_eq.mp he1_ok)
    exact le_trans (he1_all y ⟨hy1, hy2.le⟩) (div_le_div_of_nonneg_right he1_le hSpos.le)
  · exact check_e2_unit_from_nat hn1 hγ_lo hγ_hi hc_lo hc_hi
      hL1 hL2 hLn2 hSL1 hSL2 hLl1 hLl2 he2_ok hy1 hy2

private theorem steadyLoop_zero (dE b1 b2 : ℕ) (target st : CertAccState) :
    steadyLoop dE b1 b2 target 0 st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog = certEqState st target := rfl

private theorem steadyLoop_succ (dE b1 b2 : ℕ) (target : CertAccState) (k : ℕ) (st : CertAccState) :
    steadyLoop dE b1 b2 target (k + 1) st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog =
    (let st' := certStepAcc st (Nat.div 2000000000000 (Nat.add (Nat.mul 2 st.n) 1)) dE
     match checkSteady b1 b2 st.n st.L st.Lerr st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos
             st'.mlogNeg st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog with
     | false => false
     | true =>
       steadyLoop dE b1 b2 target k st'.n st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg
         st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog) := rfl

/-- Soundness of the steady-state verification loop `steadyLoop` with checkpoint transfer. -/
theorem steadyLoop_sound {dE b1 b2 : ℕ} {target : CertAccState} {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (k : ℕ) (st : CertAccState)
    (h1000 : 1000 ≤ st.n) (hbound : st.n + k ≤ 100001)
    (hdE : ∀ m, st.n ≤ m → m < st.n + k → artanhLogErr m ≤ dE)
    (hinv : CertAccInv st)
    (hchk : steadyLoop dE b1 b2 target k st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog = true) :
    CertAccInv target ∧
    (∀ m, st.n ≤ m → m < st.n + k →
      |moebiusReciprocalSum (m : ℝ)| ≤ 16 / 1000 ∧
      |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 8 / 10000 ∧
      (∀ y : ℝ, (m : ℝ) ≤ y → y < ((m + 1 : ℕ) : ℝ) →
        |vonMangoldtErrorOne y| ≤ (b1 : ℝ) / (primorialScale : ℝ) ∧
        |vonMangoldtErrorTwo c y| ≤ (b2 : ℝ) / (primorialScale : ℝ))) := by
  induction k generalizing st with
  | zero =>
    rw [steadyLoop_zero] at hchk
    exact ⟨certEqState_eq hchk ▸ hinv, fun m h1 h2 ↦ by omega⟩
  | succ k ih =>
    rw [steadyLoop_succ] at hchk; dsimp only at hchk
    set dL := Nat.div 2000000000000 (Nat.add (Nat.mul 2 st.n) 1)
    set st' := certStepAcc st dL dE
    have hlogB := artanhLogStep_bounds (by omega : 1 ≤ st.n)
    have hstepEq : artanhLogStep st.n = dL := artanhLogStep_of_ge_1000 h1000
    have hdE_le : (artanhLogErr st.n : ℝ) ≤ (dE : ℝ) :=
      Nat.cast_le.mpr (hdE st.n (le_refl _) (by omega))
    have hinv' : CertAccInv st' :=
      accStep_sound hinv (by omega) (hstepEq ▸ hlogB.1) (by rw [← hstepEq]; linarith [hlogB.2])
        (fun h ↦ by omega)
    cases hcs : checkSteady b1 b2 st.n st.L st.Lerr st'.L st'.Lerr st'.mPos st'.mNeg
        st'.mlogPos st'.mlogNeg st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog with
    | false => rw [hcs] at hchk; exact absurd hchk Bool.false_ne_true
    | true =>
      rw [hcs] at hchk
      have hcur := checkSteady_sound hγ_lo hγ_hi hc_lo hc_hi hinv hinv' rfl hcs
      have hih := ih st' (by change 1000 ≤ st.n + 1; omega) (by change st.n + 1 + k ≤ 100001; omega)
        (fun m hm1 hm2 ↦ hdE m (by change st.n + 1 ≤ m at hm1; omega)
          (by change m < st.n + 1 + k at hm2; omega)) hinv' hchk
      refine ⟨hih.1, fun m hm1 hm2 ↦ ?_⟩
      by_cases hmn : m = st.n
      · subst hmn; exact hcur
      · exact hih.2 m (by change st.n + 1 ≤ m; omega) (by change m < st.n + 1 + k; omega)

private theorem checkLow_sound {st st' : CertAccState} {dL dE intE1 : ℕ} {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (hinv : CertAccInv st) (hinv' : CertAccInv st')
    (hnEq : st'.n = st.n + 1) (hLEq : st'.L = Nat.add st.L dL)
    (hLeEq : st'.Lerr = Nat.add st.Lerr dE)
    (hint200 : st.n = 200 → (primorialScale : ℝ) *
      ∫ y in (1 : ℝ)..(200 : ℝ), |vonMangoldtErrorOne y| / y ≤ (intE1 : ℝ))
    (hchk : checkLow st.n st.L st.Lerr dL dE st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg
      st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog intE1 = true) :
    ArithmeticFunction.checkMoebiusSum 1 1 (st.n : ℝ) 1 ≤ 100303 / 100000 ∧
    (st.n = 200 →
      vonMangoldtReciprocalSum 200 + |vonMangoldtErrorOne 200| ≤ 481 / 100 ∧
      |vonMangoldtErrorTwo c 200| +
        ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y ≤ 81 / 100) ∧
    (200 ≤ st.n → |ArithmeticFunction.checkMoebiusSum 1 1 (st.n : ℝ) 1 - 1| ≤ 15 / 10000) ∧
    (500 ≤ st.n → |moebiusReciprocalSum (st.n : ℝ)| ≤ 16 / 1000 ∧
      |ArithmeticFunction.checkMoebiusSum 1 1 (st.n : ℝ) 1 - 1| ≤ 8 / 10000) ∧
    (200 ≤ st.n → ∀ y : ℝ, (st.n : ℝ) ≤ y → y < ((st.n + 1 : ℕ) : ℝ) →
      |vonMangoldtErrorOne y| ≤
        (if st.n < 400 then (436 / 10000 : ℝ) else 256 / 10000) ∧
      |vonMangoldtErrorTwo c y| ≤
        (if st.n < 400 then (139 / 100000 : ℝ) else 82 / 100000)) := by
  rcases hinv with ⟨hn1, _, hL1, hL2, _⟩
  rcases hinv' with ⟨_, _, _, hLn2, hmP1, hmP2, hmN1, hmN2,
    hmlP1, hmlP2, hmlN1, hmlN2, hSL1, hSL2, hLl1, hLl2⟩
  have hSub : st'.n - 1 = st.n := by omega
  rw [hnEq] at hLn2
  rw [hSub] at hmP1 hmP2 hmN1 hmN2 hmlP1 hmlP2 hmlN1 hmlN2 hSL1 hSL2 hLl1 hLl2
  have hS : (primorialScale : ℝ) = 1000000000000 := by norm_num [primorialScale]
  have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by rw [hS]; norm_num
  have hcmB := check_cm_bounds hn1 hL1 hL2 hmP1 hmP2 hmN1 hmN2 hmlP1 hmlP2 hmlN1 hmlN2
  dsimp only [checkLow] at hchk; rw [← hLEq, ← hLeEq] at hchk
  split at hchk; · exact absurd hchk Bool.false_ne_true
  rename_i hok1
  have hcm100303 : ArithmeticFunction.checkMoebiusSum 1 1 (st.n : ℝ) 1 ≤ 100303 / 100000 := by
    have h1' : (((Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add st'.mPos st.n)
        (Nat.add st.L st.Lerr)) primorialScale) 1)
        (Nat.add st'.mlogNeg st'.errMlog) : ℕ) : ℝ)) ≤
        (((Nat.add (Nat.div (Nat.mul st'.mNeg st.L) primorialScale) st'.mlogPos : ℕ) : ℝ)) +
          1003030000000 := by exact_mod_cast Nat.ble_eq.mp hok1
    rw [hS] at hcmB; linarith [hcmB.2]
  refine ⟨hcm100303, ?_, ?_, ?_, ?_⟩
  · intro h200
    simp only [Nat.ble_eq.mpr (by omega : 200 ≤ st.n)] at hchk
    split at hchk; · exact absurd hchk Bool.false_ne_true
    simp only [Nat.beq_eq.mpr h200, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨h3a, h3b⟩, _⟩
    have h200Cast : (st.n : ℝ) = (200 : ℝ) := by rw [h200]; norm_num
    have hg3_lo : ((577210000000 : ℕ) : ℝ) ≤
        (primorialScale : ℝ) * Real.eulerMascheroniConstant := by rw [hS]; norm_num; linarith
    have hg3_hi : (primorialScale : ℝ) * Real.eulerMascheroniConstant ≤
        ((577220000000 : ℕ) : ℝ) := by rw [hS]; norm_num; linarith
    have he2_200 := check_e2_point_bound (c := c) hn1 hg3_lo hg3_hi hc_lo hc_hi
      hL1 hL2 hSL1 hSL2 hLl1 hLl2
    have he1N : |vonMangoldtErrorOne (200 : ℝ)| ≤
        (certE1IntBound st.L st.L st.Lerr st'.SL st'.errSL : ℝ) / (primorialScale : ℝ) := by
      rw [h200Cast] at hSL1 hSL2 hL1 hL2; push_cast at hg3_lo hg3_hi
      have hE1_200 : vonMangoldtErrorOne (200 : ℝ) =
          vonMangoldtReciprocalSum (200 : ℝ) - Real.log (200 : ℝ) +
            Real.eulerMascheroniConstant := by
        simpa using vonMangoldtErrorOne_eq_on_Ico 200 (y := (200 : ℝ)) (by norm_num) (by norm_num)
      have hlo : ((Nat.add st'.SL 577210000000 : ℕ) : ℝ) - ((Nat.add st.L st.Lerr : ℕ) : ℝ) ≤
          (primorialScale : ℝ) * vonMangoldtErrorOne (200 : ℝ) := by
        rw [hE1_200]; change ((st'.SL + 577210000000 : ℕ) : ℝ) - ((st.L + st.Lerr : ℕ) : ℝ) ≤ _
        push_cast; rw [mul_add, mul_sub]; linarith
      have hhi : (primorialScale : ℝ) * vonMangoldtErrorOne (200 : ℝ) ≤
          ((Nat.add (Nat.add st'.SL st'.errSL) 577220000000 : ℕ) : ℝ) - (st.L : ℝ) := by
        rw [hE1_200]; change _ ≤ (((st'.SL + st'.errSL) + 577220000000 : ℕ) : ℝ) - (st.L : ℝ)
        push_cast; rw [mul_add, mul_sub]; linarith
      have habs := nat_sub_abs_le hlo hhi (le_refl _)
      rw [abs_mul, abs_of_pos hSpos] at habs; exact (le_div_iff₀' hSpos).mpr habs
    have h3aR : ((st'.SL + st'.errSL +
        certE1IntBound st.L st.L st.Lerr st'.SL st'.errSL : ℕ) : ℝ) ≤ 4810000000000 := by
      exact_mod_cast Nat.ble_eq.mp h3a
    have h3bR : ((certE2PointBound st.L st.Lerr st'.SL st'.errSL st'.Llog st'.errLlog
        577210000000 577220000000 + intE1 : ℕ) : ℝ) ≤ 810000000000 := by
      exact_mod_cast Nat.ble_eq.mp h3b
    have hint' := hint200 h200
    rw [h200Cast] at hSL2 he2_200; rw [hS] at hSL2 he1N he2_200 hint'
    push_cast at h3aR h3bR; exact ⟨by linarith, by linarith⟩
  · intro hge200
    simp only [Nat.ble_eq.mpr hge200] at hchk
    split at hchk; · exact absurd hchk Bool.false_ne_true
    rename_i hok2
    have hc2 : Bool.and
        (Nat.ble (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add st'.mPos st.n)
          (Nat.add st.L st.Lerr)) primorialScale) 1) (Nat.add st'.mlogNeg st'.errMlog))
          (Nat.add (Nat.add (Nat.div (Nat.mul st'.mNeg st.L) primorialScale) st'.mlogPos)
            1001500000000))
        (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.add st'.mNeg st.n)
          (Nat.add st.L st.Lerr)) primorialScale) 1) (Nat.add st'.mlogPos st'.errMlog))
          primorialScale)
          (Nat.add (Nat.add (Nat.div (Nat.mul st'.mPos st.L) primorialScale) st'.mlogNeg)
            1500000000)) = true := by
      cases hb5 : Nat.ble 500 st.n with
      | false => rw [hb5] at hok2; exact hok2
      | true => rw [hb5] at hok2; exact (Bool.and_eq_true _ _ |>.mp hok2).1
    rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨h1, h2⟩
    have := check_cm_abs_from_nat (B1 := 1001500000000) (B := 1500000000)
      (by norm_num [primorialScale]) hcmB h1 h2
    rw [hS] at this; linarith
  · intro hge500
    simp only [Nat.ble_eq.mpr (by omega : 200 ≤ st.n)] at hchk
    split at hchk; · exact absurd hchk Bool.false_ne_true
    rename_i hok2
    simp only [Nat.ble_eq.mpr hge500, Bool.and_eq_true] at hok2
    rcases hok2 with ⟨_, ⟨hm1_ok, hm2_ok⟩, ⟨hc1_ok, hc2_ok⟩⟩
    exact ⟨by have :=
      check_m_abs_sound hmP1 hmP2 hmN1 hmN2 hm1_ok hm2_ok; rw [hS] at this; linarith,
      by have := check_cm_abs_from_nat (B1 := 1000800000000) (B := 800000000)
           (by norm_num [primorialScale]) hcmB hc1_ok hc2_ok
         rw [hS] at this; linarith⟩
  · intro hge200 y hy1 hy2
    simp only [Nat.ble_eq.mpr hge200] at hchk
    split at hchk; · exact absurd hchk Bool.false_ne_true
    simp only [Bool.and_eq_true] at hchk; rcases hchk with ⟨_, he1_ok, he2_ok⟩
    have he1_all := check_e1_int_bound hγ_lo hγ_hi hL1 hLn2 hSL1 hSL2 hn1
    have hbin : ∀ {b1 b2 : ℕ},
        Nat.ble (certE1IntBound st.L st'.L st'.Lerr st'.SL st'.errSL) b1 = true →
        Nat.ble (Nat.add (Nat.add (certE2PointBound st.L st.Lerr st'.SL st'.errSL st'.Llog
          st'.errLlog 577215000000 577216000000)
          (Nat.div (certE1IntBound st.L st'.L st'.Lerr st'.SL st'.errSL) st.n)) 1) b2 = true →
        |vonMangoldtErrorOne y| ≤ (b1 : ℝ) / (primorialScale : ℝ) ∧
        |vonMangoldtErrorTwo c y| ≤ (b2 : ℝ) / (primorialScale : ℝ) := fun h1 h2 ↦
      ⟨by rw [vonMangoldtErrorOne_eq_on_Ico st.n hy1 hy2]
          exact le_trans (he1_all y ⟨hy1, hy2.le⟩)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ble_eq.mp h1)) hSpos.le),
        check_e2_unit_from_nat hn1 hγ_lo hγ_hi hc_lo hc_hi
          hL1 hL2 hLn2 hSL1 hSL2 hLl1 hLl2 h2 hy1 hy2⟩
    by_cases h400 : st.n < 400
    · have hble400 : Nat.ble 400 st.n = false := by
        cases hb : Nat.ble 400 st.n with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
      simp only [hble400] at he1_ok he2_ok; simp only [h400, ↓reduceIte]
      have hb := hbin he1_ok he2_ok; rw [hS] at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · simp only [Nat.ble_eq.mpr (by omega : 400 ≤ st.n)] at he1_ok he2_ok
      simp only [h400, ↓reduceIte]
      have hb := hbin he1_ok he2_ok; rw [hS] at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem lowLoop_zero (target st : CertAccState) (intE1 : ℕ) :
    lowLoop target 0 st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog intE1 = certEqState st target := rfl

private theorem lowLoop_succ (target : CertAccState) (k : ℕ) (st : CertAccState) (intE1 : ℕ) :
    lowLoop target (k + 1) st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog intE1 =
    (let dL := artanhLogStep st.n; let dE := artanhLogErr st.n
     let st' := certStepAcc st dL dE
     let e1M := certE1IntBound st.L st'.L st'.Lerr st'.SL st'.errSL
     let intE1' := match Nat.ble 200 st.n with
       | true => intE1
       | false => Nat.add intE1 (Nat.add (Nat.div (Nat.mul (Nat.add dL dE) e1M) primorialScale) 1)
     match checkLow st.n st.L st.Lerr dL dE st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg st'.errMlog
             st'.SL st'.errSL st'.Llog st'.errLlog intE1' with
     | false => false
     | true =>
       lowLoop target k st'.n st'.L st'.Lerr st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg st'.errMlog
         st'.SL st'.errSL st'.Llog st'.errLlog intE1') := rfl

/-- Soundness of the low-range verification loop `lowLoop` on $[1, 999]$ with checkpoint
transfer. -/
theorem lowLoop_sound {target : CertAccState} {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ))
    (k : ℕ) (st : CertAccState) (intE1 : ℕ)
    (hsum : st.n + k = 1000) (hinv : CertAccInv st)
    (hint : st.n ≤ 200 → (primorialScale : ℝ) *
      ∫ y in (1 : ℝ)..(st.n : ℝ), |vonMangoldtErrorOne y| / y ≤ (intE1 : ℝ))
    (hchk : lowLoop target k st.n st.L st.Lerr st.mPos st.mNeg st.mlogPos st.mlogNeg
      st.errMlog st.SL st.errSL st.Llog st.errLlog intE1 = true) :
    CertAccInv target ∧
    (st.n ≤ 200 →
      vonMangoldtReciprocalSum 200 + |vonMangoldtErrorOne 200| ≤ 481 / 100 ∧
      |vonMangoldtErrorTwo c 200| +
        ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y ≤ 81 / 100) ∧
    (∀ m, st.n ≤ m → m < 1000 →
      ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 ≤ 100303 / 100000 ∧
      (200 ≤ m → |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 15 / 10000) ∧
      (500 ≤ m → |moebiusReciprocalSum (m : ℝ)| ≤ 16 / 1000 ∧
        |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 8 / 10000) ∧
      (200 ≤ m → ∀ y : ℝ, (m : ℝ) ≤ y → y < ((m + 1 : ℕ) : ℝ) →
        |vonMangoldtErrorOne y| ≤ (if m < 400 then (436 / 10000 : ℝ) else 256 / 10000) ∧
        |vonMangoldtErrorTwo c y| ≤ (if m < 400 then (139 / 100000 : ℝ) else 82 / 100000))) := by
  induction k generalizing st intE1 with
  | zero =>
    rw [lowLoop_zero] at hchk
    exact ⟨certEqState_eq hchk ▸ hinv, fun h ↦ by omega, fun m h1 h2 ↦ by omega⟩
  | succ k ih =>
    rw [lowLoop_succ] at hchk; dsimp only at hchk
    have hn1 : 1 ≤ st.n := hinv.1; have hlogB := artanhLogStep_bounds hn1
    set dL := artanhLogStep st.n; set dE := artanhLogErr st.n; set st' := certStepAcc st dL dE
    have hinv' : CertAccInv st' := accStep_sound hinv (by omega) hlogB.1 hlogB.2
      (fun h ↦ by dsimp only [dL]; rw [h]; decide +kernel)
    set e1M := certE1IntBound st.L st'.L st'.Lerr st'.SL st'.errSL
    set intE1' := match Nat.ble 200 st.n with
      | true => intE1
      | false => Nat.add intE1 (Nat.add (Nat.div (Nat.mul (Nat.add dL dE) e1M) primorialScale) 1)
    cases hcl : checkLow st.n st.L st.Lerr dL dE st'.mPos st'.mNeg st'.mlogPos st'.mlogNeg
        st'.errMlog st'.SL st'.errSL st'.Llog st'.errLlog intE1' with
    | false => rw [hcl] at hchk; exact absurd hchk Bool.false_ne_true
    | true =>
      rw [hcl] at hchk
      have hint200 : st.n = 200 → (primorialScale : ℝ) *
          ∫ y in (1 : ℝ)..(200 : ℝ), |vonMangoldtErrorOne y| / y ≤ (intE1' : ℝ) := fun h200 ↦ by
        rw [(show intE1' = intE1 by simp [intE1', h200])]; simpa [h200] using hint (by omega)
      have hcur := checkLow_sound hγ_lo hγ_hi hc_lo hc_hi hinv hinv' rfl rfl rfl hint200 hcl
      have hint' : st'.n ≤ 200 → (primorialScale : ℝ) *
          ∫ y in (1 : ℝ)..(st'.n : ℝ), |vonMangoldtErrorOne y| / y ≤ (intE1' : ℝ) := fun hle200 ↦ by
        have hlt200 : st.n < 200 := by change st.n + 1 ≤ 200 at hle200; omega
        have hbleF : Nat.ble 200 st.n = false := by
          cases hb : Nat.ble 200 st.n with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
        have hSpos : (0 : ℝ) < (primorialScale : ℝ) := by norm_num [primorialScale]
        have hSub : st'.n - 1 = st.n := by change st.n + 1 - 1 = st.n; omega
        have he1_all := check_e1_int_bound hγ_lo hγ_hi hinv.2.2.1 hinv'.2.2.2.1
          (hSub ▸ hinv'.2.2.2.2.2.2.2.2.2.2.2.2.1) (hSub ▸ hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hn1
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (a := (1 : ℝ)) (b := (st.n : ℝ)) (c := ((st.n + 1 : ℕ) : ℝ))
          (intervalIntegrable_abs_vonMangoldtErrorOne_div (by norm_num) (by exact_mod_cast hn1))
          (intervalIntegrable_abs_vonMangoldtErrorOne_div (by positivity)
            (by exact_mod_cast Nat.le_succ st.n))).symm
        have hstepInt := integral_unit_vonMangoldtErrorOne_le hn1 he1_all
        have hdivStep := (nat_div_bounds_real (Nat.mul (Nat.add dL dE) e1M)
          primorialScale (by norm_num [primorialScale])).2
        have hstepBound : (primorialScale : ℝ) * (((e1M : ℝ) / (primorialScale : ℝ)) *
            Real.log (((st.n + 1 : ℕ) : ℝ) / (st.n : ℝ))) ≤
            ((Nat.div (Nat.mul (Nat.add dL dE) e1M) primorialScale : ℕ) : ℝ) + 1 := by
          have hEq : (primorialScale : ℝ) * (((e1M : ℝ) / (primorialScale : ℝ)) *
              Real.log (((st.n + 1 : ℕ) : ℝ) / (st.n : ℝ))) =
              ((e1M : ℝ) * ((primorialScale : ℝ) *
                Real.log (((st.n + 1 : ℕ) : ℝ) / (st.n : ℝ)))) / (primorialScale : ℝ) := by
            field_simp [hSpos.ne']
          rw [hEq]; refine le_trans (div_le_div_of_nonneg_right ?_ hSpos.le) hdivStep
          have hmul := mul_le_mul_of_nonneg_left hlogB.2 (Nat.cast_nonneg (α := ℝ) e1M)
          have hcast : ((Nat.mul (Nat.add dL dE) e1M : ℕ) : ℝ) =
              (e1M : ℝ) * ((dL : ℝ) + (dE : ℝ)) := by
            change (((dL + dE) * e1M : ℕ) : ℝ) = _; push_cast; ring
          linarith
        rw [show (st'.n : ℝ) = ((st.n + 1 : ℕ) : ℝ) from rfl, hsplit, mul_add]
        dsimp only [intE1']; rw [hbleF]
        have hcastInt : ((Nat.add intE1 (Nat.add (Nat.div (Nat.mul (Nat.add dL dE) e1M)
            primorialScale) 1) : ℕ) : ℝ) = (intE1 : ℝ) +
            ((Nat.div (Nat.mul (Nat.add dL dE) e1M) primorialScale : ℕ) : ℝ) + 1 := by
          change ((intE1 + (Nat.div (Nat.mul (Nat.add dL dE) e1M) primorialScale + 1) : ℕ) : ℝ) = _
          push_cast; ring
        rw [hcastInt]
        linarith [hint (by omega), mul_le_mul_of_nonneg_left hstepInt hSpos.le]
      have hih := ih st' intE1' (by change st.n + 1 + k = 1000; omega) hinv' hint' hchk
      refine ⟨hih.1, fun hle200 ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
      · by_cases h200 : st.n = 200
        · exact hcur.2.1 h200
        · exact hih.2.1 (by change st.n + 1 ≤ 200; omega)
      · by_cases hmn : m = st.n
        · subst hmn; exact ⟨hcur.1, hcur.2.2.1, hcur.2.2.2.1, hcur.2.2.2.2⟩
        · exact hih.2.2 m (by change st.n + 1 ≤ m; omega) hm2

/-- The initial state at $n = 1$ with all zero registers satisfies `CertAccInv`. -/
theorem certAccInv_init : CertAccInv ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨le_refl 1, fun h ↦ absurd h (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp [mPosReal, mNegReal, mlogPosReal, mlogNegReal, lamLogReal]

end PaperLib.ArithmeticFunction
