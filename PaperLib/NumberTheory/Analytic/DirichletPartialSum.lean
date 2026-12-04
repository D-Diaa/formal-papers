module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Antitonicity and Almost-Decreasing Bounds for Real Dirichlet Partial Sums

Develops real Dirichlet partial sums `AnalyticNumberTheory.dirichletPartialSum`, scaled real
Dirichlet partial sums `AnalyticNumberTheory.scaledDirichletPartialSum`, and scaled Dirichlet
series `AnalyticNumberTheory.scaledDirichletSeries`, together with Abel-summation antitonicity on
`(0, ∞)` under nonnegative partial sums and almost-decreasing / almost-increasing estimates near
`s = 1 / 2` under tail-sign hypotheses.

## Main declarations

- `AnalyticNumberTheory.dirichletPartialSum`, `AnalyticNumberTheory.dirichletPartialSum_def`,
  `AnalyticNumberTheory.dirichletPartialSum_of_lt_one`,
  `AnalyticNumberTheory.dirichletPartialSum_nonneg`: real Dirichlet partial sums and basic API.
- `AnalyticNumberTheory.antitoneOn_dirichletPartialSum_div_self`,
  `AnalyticNumberTheory.dirichletPartialSum_nonneg_of_nonneg_partialSums`,
  `AnalyticNumberTheory.dirichletPartialSum_half_add_two_mul_div_two_le`: antitonicity and
  nonnegativity of `s ↦ dirichletPartialSum f x s / s` on `(0, ∞)` under nonnegative partial sums.
- `AnalyticNumberTheory.scaledDirichletPartialSum`,
  `AnalyticNumberTheory.scaledDirichletPartialSum_def`,
  `AnalyticNumberTheory.scaledDirichletSeries`,
  `AnalyticNumberTheory.scaledDirichletSeries_def`: scaled Dirichlet sums and series near
  `1 / 2`.
- `AnalyticNumberTheory.scaledDirichletPartialSum_sub_le_of_nonneg`,
  `AnalyticNumberTheory.scaledDirichletPartialSum_sub_le_of_nonpos`,
  `AnalyticNumberTheory.scaledDirichletSeries_sub_le_of_nonneg`,
  `AnalyticNumberTheory.scaledDirichletSeries_sub_le_of_nonpos`: almost-decreasing and
  almost-increasing bounds under boundedness and tail-sign hypotheses.
- `AnalyticNumberTheory.antitoneOn_dirichletPartialSum_div_self_const_one`,
  `AnalyticNumberTheory.not_antitoneOn_dirichletPartialSum_div_self_alternating`: positive and
  negative witnesses.
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Dirichlet Partial Sums -/

/-- The real Dirichlet partial sum $\sum_{1 \le n \le x} f(n)\,n^{-s}$. -/
noncomputable def dirichletPartialSum (f : ℕ → ℝ) (x s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℝ) ^ (-s)

/-- Definitional equality for `AnalyticNumberTheory.dirichletPartialSum`. -/
theorem dirichletPartialSum_def (f : ℕ → ℝ) (x s : ℝ) :
    dirichletPartialSum f x s = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℝ) ^ (-s) :=
  rfl

/-- For `x < 1`, `AnalyticNumberTheory.dirichletPartialSum f x s` vanishes. -/
@[simp, grind =]
theorem dirichletPartialSum_of_lt_one (f : ℕ → ℝ) {x : ℝ} (hx : x < 1) (s : ℝ) :
    dirichletPartialSum f x s = 0 := by
  simp [dirichletPartialSum_def, Nat.floor_eq_zero.mpr hx]

/-- At the zero function, `AnalyticNumberTheory.dirichletPartialSum` vanishes. -/
@[simp, grind =]
theorem dirichletPartialSum_zero_left (x s : ℝ) : dirichletPartialSum 0 x s = 0 := by
  simp [dirichletPartialSum_def]

/-- At `x = 1`, `AnalyticNumberTheory.dirichletPartialSum f 1 s` equals `f 1`. -/
@[simp, grind =]
theorem dirichletPartialSum_one (f : ℕ → ℝ) (s : ℝ) : dirichletPartialSum f 1 s = f 1 := by
  simp [dirichletPartialSum_def]

/-- At `s = 0`, `AnalyticNumberTheory.dirichletPartialSum f x 0` equals $\sum_{1 \le n \le x} f(n)$.
-/
@[simp, grind =]
theorem dirichletPartialSum_zero_right (f : ℕ → ℝ) (x : ℝ) :
    dirichletPartialSum f x 0 = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
  simp [dirichletPartialSum_def]

/-- Evaluation of `AnalyticNumberTheory.dirichletPartialSum` at a natural number cutoff. -/
theorem dirichletPartialSum_natCast (f : ℕ → ℝ) (M : ℕ) (s : ℝ) :
    dirichletPartialSum f M s = ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-s) := by
  simp [dirichletPartialSum_def]

/-- Additivity of `AnalyticNumberTheory.dirichletPartialSum` in the arithmetic function. -/
theorem dirichletPartialSum_add (f g : ℕ → ℝ) (x s : ℝ) :
    dirichletPartialSum (f + g) x s =
      dirichletPartialSum f x s + dirichletPartialSum g x s := by
  simp [dirichletPartialSum_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `AnalyticNumberTheory.dirichletPartialSum`. -/
theorem dirichletPartialSum_smul (c : ℝ) (f : ℕ → ℝ) (x s : ℝ) :
    dirichletPartialSum (c • f) x s = c * dirichletPartialSum f x s := by
  simp [dirichletPartialSum_def, mul_assoc, Finset.mul_sum]

/-- Negation of the arithmetic function negates `AnalyticNumberTheory.dirichletPartialSum`. -/
theorem dirichletPartialSum_neg (f : ℕ → ℝ) (x s : ℝ) :
    dirichletPartialSum (-f) x s = -dirichletPartialSum f x s := by
  simp [dirichletPartialSum_def, Finset.sum_neg_distrib]

/-- Subtraction of arithmetic functions distributes through
`AnalyticNumberTheory.dirichletPartialSum`. -/
theorem dirichletPartialSum_sub (f g : ℕ → ℝ) (x s : ℝ) :
    dirichletPartialSum (f - g) x s =
      dirichletPartialSum f x s - dirichletPartialSum g x s := by
  simp [dirichletPartialSum_def, sub_mul, Finset.sum_sub_distrib]

/-- Nonnegativity of `AnalyticNumberTheory.dirichletPartialSum` when all coefficients up to `x`
are nonnegative. -/
theorem dirichletPartialSum_nonneg {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x → 0 ≤ f n) (s : ℝ) :
    0 ≤ dirichletPartialSum f x s := by
  rw [dirichletPartialSum_def]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hx_nonneg : 0 ≤ x := by
    by_contra hx
    have hlt : x < 1 := by linarith
    rw [Nat.floor_eq_zero.mpr hlt] at hn
    omega
  have hnx : (n : ℝ) ≤ x :=
    (Nat.cast_le (α := ℝ)).mpr hn.2 |>.trans (Nat.floor_le hx_nonneg)
  exact mul_nonneg (hf n hn.1 hnx) (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))

/-! ### Summation by Parts and Integral Representation -/

/-- Finite summation by parts on `Finset.Icc 1 M` for `1 ≤ M`. -/
private lemma sum_Icc_mul_eq_sum_Ico_by_parts (a w : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, a n * w n =
      ∑ n ∈ Finset.Ico 1 M, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) +
        (∑ k ∈ Finset.Icc 1 M, a k) * w M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Integral representation of the normalized power difference
`((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s` for `1 ≤ n` and `0 < s`. -/
private lemma rpow_sub_rpow_div_eq_integral {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s =
      ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), z ^ (-(s + 1)) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro hmem
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n), Set.mem_Icc] at hmem
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne : -(s + 1) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, hzero⟩)]
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [hexp]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]
  ring

/-- Continuity and interval integrability of `z ↦ z ^ r` on `[a, b]` when `1 ≤ a ≤ b`. -/
private lemma intervalIntegrable_rpow_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (r : ℝ) :
    IntervalIntegrable (fun z : ℝ ↦ z ^ r) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl ?_
  have hz1 : 1 ≤ z := ha.trans hz.1
  linarith

/-- Monotonicity in `s > 0` of `((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s` for `1 ≤ n`. -/
private lemma rpow_sub_rpow_div_antitone {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ ≤ s₂) :
    ((n : ℝ) ^ (-s₂) - ((n + 1 : ℕ) : ℝ) ^ (-s₂)) / s₂ ≤
      ((n : ℝ) ^ (-s₁) - ((n + 1 : ℕ) : ℝ) ^ (-s₁)) / s₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
  rw [rpow_sub_rpow_div_eq_integral hn hs₂, rpow_sub_rpow_div_eq_integral hn hs₁]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  refine intervalIntegral.integral_mono_on hle
    (intervalIntegrable_rpow_of_one_le hn1 hle _)
    (intervalIntegrable_rpow_of_one_le hn1 hle _) fun z hz ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_le (hn1.trans hz.1) (by linarith)

/-- Nonnegativity of `((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s` for `1 ≤ n` and `0 < s`. -/
private lemma rpow_sub_rpow_div_nonneg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 ≤ ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s := by
  rw [rpow_sub_rpow_div_eq_integral hn hs]
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  refine intervalIntegral.integral_nonneg hle fun z hz ↦ ?_
  exact Real.rpow_nonneg (by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n), hz.1]) _

/-- Antitonicity in `s > 0` of `(M : ℝ) ^ (-s) / s` for `1 ≤ M`. -/
private lemma rpow_neg_div_antitone {M : ℕ} (hM : 1 ≤ M) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ ≤ s₂) :
    (M : ℝ) ^ (-s₂) / s₂ ≤ (M : ℝ) ^ (-s₁) / s₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hrpow : (M : ℝ) ^ (-s₂) ≤ (M : ℝ) ^ (-s₁) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hinv : s₂⁻¹ ≤ s₁⁻¹ := (inv_le_inv₀ hs₂ hs₁).mpr hs₁₂
  simpa only [div_eq_mul_inv] using
    mul_le_mul hrpow hinv (inv_nonneg.mpr hs₂.le) (Real.rpow_nonneg (by positivity) (-s₁))

/-! ### Antitonicity of Divided Dirichlet Partial Sums -/

/-- If `f` has nonnegative partial sums up to `x`, then `s ↦ dirichletPartialSum f x s / s`
is antitone on `(0, ∞)`. -/
theorem antitoneOn_dirichletPartialSum_div_self {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x → 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n) :
    AntitoneOn (fun s : ℝ ↦ dirichletPartialSum f x s / s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [Set.mem_Ioi] at hs₁ hs₂
  dsimp only
  by_cases hM0 : ⌊x⌋₊ = 0
  · simp [dirichletPartialSum_def, hM0]
  · have hM : 1 ≤ ⌊x⌋₊ := Nat.pos_of_ne_zero hM0
    have hx_nonneg : 0 ≤ x := by
      by_contra hx
      have hlt : x < 1 := by linarith
      exact hM0 (Nat.floor_eq_zero.mpr hlt)
    have hA_nonneg : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x⌋₊ → 0 ≤ ∑ k ∈ Finset.Icc 1 n, f k := by
      intro n hn1 hnM
      exact hf n hn1 ((Nat.cast_le (α := ℝ)).mpr hnM |>.trans (Nat.floor_le hx_nonneg))
    have hdecomp : ∀ s : ℝ, 0 < s → dirichletPartialSum f x s / s =
        ∑ n ∈ Finset.Ico 1 ⌊x⌋₊,
          (∑ k ∈ Finset.Icc 1 n, f k) * (((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) / s) +
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k) * ((⌊x⌋₊ : ℝ) ^ (-s) / s) := by
      intro s _
      rw [dirichletPartialSum_def, sum_Icc_mul_eq_sum_Ico_by_parts f (fun n ↦ (n : ℝ) ^ (-s)) hM,
        add_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      · ring
    rw [hdecomp s₂ hs₂, hdecomp s₁ hs₁]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      exact mul_le_mul_of_nonneg_left (rpow_sub_rpow_div_antitone hn.1 hs₁ hs₁₂)
        (hA_nonneg n hn.1 hn.2.le)
    · exact mul_le_mul_of_nonneg_left (rpow_neg_div_antitone hM hs₁ hs₁₂)
        (hA_nonneg ⌊x⌋₊ hM le_rfl)

/-- If `f` has nonnegative partial sums up to `x`, then `0 ≤ dirichletPartialSum f x s`
for every `s > 0`. -/
theorem dirichletPartialSum_nonneg_of_nonneg_partialSums {f : ℕ → ℝ} {x s : ℝ}
    (hf : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x → 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n)
    (hs : 0 < s) :
    0 ≤ dirichletPartialSum f x s := by
  by_cases hM0 : ⌊x⌋₊ = 0
  · simp [dirichletPartialSum_def, hM0]
  · have hM : 1 ≤ ⌊x⌋₊ := Nat.pos_of_ne_zero hM0
    have hx_nonneg : 0 ≤ x := by
      by_contra hx
      exact hM0 (Nat.floor_eq_zero.mpr (by linarith))
    have hA_nonneg : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x⌋₊ → 0 ≤ ∑ k ∈ Finset.Icc 1 n, f k :=
      fun n hn1 hnM ↦ hf n hn1 ((Nat.cast_le (α := ℝ)).mpr hnM |>.trans (Nat.floor_le hx_nonneg))
    rw [dirichletPartialSum_def, sum_Icc_mul_eq_sum_Ico_by_parts f (fun n ↦ (n : ℝ) ^ (-s)) hM]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub : 0 ≤ (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) := by
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        linarith [Real.rpow_le_rpow_of_nonpos hn0 hle (by linarith : -s ≤ 0)]
      exact mul_nonneg (hA_nonneg n hn.1 hn.2.le) hsub
    · exact mul_nonneg (hA_nonneg ⌊x⌋₊ hM le_rfl) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- If `f` has nonnegative partial sums up to `x` and `0 < t`, then
`dirichletPartialSum f x (1 / 2 + 2 * t) / 2 ≤ dirichletPartialSum f x (1 / 2 + t)`. -/
theorem dirichletPartialSum_half_add_two_mul_div_two_le {f : ℕ → ℝ} {x t : ℝ}
    (hf : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x → 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n)
    (ht : 0 < t) :
    dirichletPartialSum f x (1 / 2 + 2 * t) / 2 ≤ dirichletPartialSum f x (1 / 2 + t) := by
  have h1 : (0 : ℝ) < 1 / 2 + t := by linarith
  have h2 : (0 : ℝ) < 1 / 2 + 2 * t := by linarith
  have hpos : 0 ≤ dirichletPartialSum f x (1 / 2 + t) :=
    dirichletPartialSum_nonneg_of_nonneg_partialSums hf h1
  have hanti := antitoneOn_dirichletPartialSum_div_self hf h1 h2 (by linarith)
  have hmul : dirichletPartialSum f x (1 / 2 + 2 * t) ≤
      dirichletPartialSum f x (1 / 2 + t) * ((1 / 2 + 2 * t) / (1 / 2 + t)) := by
    have hle := mul_le_mul_of_nonneg_right hanti h2.le
    calc dirichletPartialSum f x (1 / 2 + 2 * t)
        = (dirichletPartialSum f x (1 / 2 + 2 * t) / (1 / 2 + 2 * t)) * (1 / 2 + 2 * t) := by
          field_simp
      _ ≤ (dirichletPartialSum f x (1 / 2 + t) / (1 / 2 + t)) * (1 / 2 + 2 * t) := hle
      _ = dirichletPartialSum f x (1 / 2 + t) * ((1 / 2 + 2 * t) / (1 / 2 + t)) := by ring
  have hratio : (1 / 2 + 2 * t) / (1 / 2 + t) ≤ 2 := by
    rw [div_le_iff₀ h1]
    linarith
  have hbound : dirichletPartialSum f x (1 / 2 + 2 * t) ≤
      2 * dirichletPartialSum f x (1 / 2 + t) := by
    calc dirichletPartialSum f x (1 / 2 + 2 * t)
        ≤ dirichletPartialSum f x (1 / 2 + t) * ((1 / 2 + 2 * t) / (1 / 2 + t)) := hmul
      _ ≤ dirichletPartialSum f x (1 / 2 + t) * 2 :=
          mul_le_mul_of_nonneg_left hratio hpos
      _ = 2 * dirichletPartialSum f x (1 / 2 + t) := by ring
  linarith

/-! ### Scaled Dirichlet Partial Sums and Series -/

/-- The scaled Dirichlet partial sum $t^{-1} \sum_{n=1}^{M} f(n)\,n^{-(1/2 + t)}$. -/
noncomputable def scaledDirichletPartialSum (f : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  t⁻¹ * ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t))

/-- Definitional equality for `AnalyticNumberTheory.scaledDirichletPartialSum`. -/
theorem scaledDirichletPartialSum_def (f : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum f M t =
      t⁻¹ * ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t)) :=
  rfl

/-- At `M = 0`, `AnalyticNumberTheory.scaledDirichletPartialSum` vanishes. -/
@[simp, grind =]
theorem scaledDirichletPartialSum_zero_nat (f : ℕ → ℝ) (t : ℝ) :
    scaledDirichletPartialSum f 0 t = 0 := by
  simp [scaledDirichletPartialSum_def]

/-- At `t = 0`, `AnalyticNumberTheory.scaledDirichletPartialSum` vanishes by totalized
inversion. -/
@[simp, grind =]
theorem scaledDirichletPartialSum_zero_right (f : ℕ → ℝ) (M : ℕ) :
    scaledDirichletPartialSum f M 0 = 0 := by
  simp [scaledDirichletPartialSum_def]

/-- At the zero function, `AnalyticNumberTheory.scaledDirichletPartialSum` vanishes. -/
@[simp, grind =]
theorem scaledDirichletPartialSum_zero_left (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum 0 M t = 0 := by
  simp [scaledDirichletPartialSum_def]

/-- At `M = 1`, `AnalyticNumberTheory.scaledDirichletPartialSum f 1 t` equals `t⁻¹ * f 1`. -/
@[simp, grind =]
theorem scaledDirichletPartialSum_one (f : ℕ → ℝ) (t : ℝ) :
    scaledDirichletPartialSum f 1 t = t⁻¹ * f 1 := by
  simp [scaledDirichletPartialSum_def]

/-- Additivity of `AnalyticNumberTheory.scaledDirichletPartialSum` in the arithmetic function. -/
theorem scaledDirichletPartialSum_add (f g : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum (f + g) M t =
      scaledDirichletPartialSum f M t + scaledDirichletPartialSum g M t := by
  simp [scaledDirichletPartialSum_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `AnalyticNumberTheory.scaledDirichletPartialSum`. -/
theorem scaledDirichletPartialSum_smul (c : ℝ) (f : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum (c • f) M t = c * scaledDirichletPartialSum f M t := by
  simp [scaledDirichletPartialSum_def, mul_assoc, Finset.mul_sum, mul_left_comm]

/-- Negation of `f` negates `AnalyticNumberTheory.scaledDirichletPartialSum`. -/
theorem scaledDirichletPartialSum_neg (f : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum (-f) M t = -scaledDirichletPartialSum f M t := by
  simp [scaledDirichletPartialSum_def, Finset.sum_neg_distrib]

/-- Subtraction of arithmetic functions distributes through
`AnalyticNumberTheory.scaledDirichletPartialSum`. -/
theorem scaledDirichletPartialSum_sub (f g : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum (f - g) M t =
      scaledDirichletPartialSum f M t - scaledDirichletPartialSum g M t := by
  simp [scaledDirichletPartialSum_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Relation between `AnalyticNumberTheory.scaledDirichletPartialSum` and
`AnalyticNumberTheory.dirichletPartialSum`. -/
theorem scaledDirichletPartialSum_eq_dirichletPartialSum (f : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    scaledDirichletPartialSum f M t = t⁻¹ * dirichletPartialSum f M (1 / 2 + t) := by
  rw [scaledDirichletPartialSum_def, dirichletPartialSum_natCast]

/-- The scaled Dirichlet series $t^{-1} \lim_{M \to \infty} \sum_{n=1}^{M} f(n)\,n^{-(1/2 + t)}$.
-/
noncomputable def scaledDirichletSeries (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * Filter.limUnder Filter.atTop
    (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t)))

/-- Definitional equality for `AnalyticNumberTheory.scaledDirichletSeries`. -/
theorem scaledDirichletSeries_def (f : ℕ → ℝ) (t : ℝ) :
    scaledDirichletSeries f t = t⁻¹ * Filter.limUnder Filter.atTop
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t))) :=
  rfl

/-- At `t = 0`, `AnalyticNumberTheory.scaledDirichletSeries` vanishes by totalized inversion. -/
@[simp, grind =]
theorem scaledDirichletSeries_zero_right (f : ℕ → ℝ) : scaledDirichletSeries f 0 = 0 := by
  simp [scaledDirichletSeries_def]

/-- At the zero function, `AnalyticNumberTheory.scaledDirichletSeries` vanishes. -/
@[simp, grind =]
theorem scaledDirichletSeries_zero_left (t : ℝ) : scaledDirichletSeries 0 t = 0 := by
  simp [scaledDirichletSeries_def, tendsto_const_nhds.limUnder_eq]

/-- Evaluation of `AnalyticNumberTheory.scaledDirichletSeries` under explicit partial-sum
convergence. -/
theorem scaledDirichletSeries_eq_of_tendsto {f : ℕ → ℝ} {t L : ℝ}
    (hL : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t)))
      Filter.atTop (nhds L)) :
    scaledDirichletSeries f t = t⁻¹ * L := by
  rw [scaledDirichletSeries_def, hL.limUnder_eq]

/-! ### Almost-Decreasing and Almost-Increasing Bounds -/

/-- Harmonic square-root upper bound: $\sum_{k=1}^{n} k^{-1/2} \le 2\sqrt{n}$. -/
private lemma sum_Icc_one_div_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt k ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos m)
    have hsq : (2 * Real.sqrt m * Real.sqrt (m + 1 : ℕ)) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sq_sqrt (Nat.cast_nonneg (m + 1))]
      push_cast
      nlinarith
    have hprod : 2 * Real.sqrt m * Real.sqrt (m + 1 : ℕ) ≤ 2 * (m : ℝ) + 1 :=
      le_of_sq_le_sq hsq (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt (m + 1 : ℕ) ≤
        2 * Real.sqrt (m + 1 : ℕ) - 2 * Real.sqrt m := by
      rw [div_le_iff₀ hsqrt_pos, sub_mul, mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg (m + 1))]
      push_cast at hprod ⊢
      linarith
    linarith

/-- Rewrites `scaledDirichletPartialSum f M t` via summation by parts on `f n / Real.sqrt n`
for `1 ≤ M`. -/
private lemma scaledDirichletPartialSum_eq_by_parts {f : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    scaledDirichletPartialSum f M t =
      ∑ n ∈ Finset.Ico 1 M,
        (∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k) *
          (((n : ℝ) ^ (-t) - ((n + 1 : ℕ) : ℝ) ^ (-t)) / t) +
        (∑ k ∈ Finset.Icc 1 M, f k / Real.sqrt k) * ((M : ℝ) ^ (-t) / t) := by
  rw [scaledDirichletPartialSum_def]
  have hsum : ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t)) =
      ∑ n ∈ Finset.Icc 1 M, (f n / Real.sqrt n) * (n : ℝ) ^ (-t) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
    rw [show -(1 / 2 + t) = (-1 / 2 : ℝ) + (-t) by ring, Real.rpow_add hn_pos,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hsum, sum_Icc_mul_eq_sum_Ico_by_parts (fun n ↦ f n / Real.sqrt n)
    (fun n ↦ (n : ℝ) ^ (-t)) hM, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  · ring

/-- Bound on the initial block `1 ≤ n < N₀` in the almost-decreasing estimate. -/
private lemma sum_Ico_abs_mul_integral_le {f : ℕ → ℝ}
    (hf_abs : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (ht₁_lt : t₁ < 1 / 4) :
    ∑ n ∈ Finset.Ico 1 N₀,
        |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k| *
          (((n : ℝ) ^ (-t₁) - ((n + 1 : ℕ) : ℝ) ^ (-t₁)) / t₁) ≤
      8 * Real.sqrt N₀ := by
  have hterm : ∀ n ∈ Finset.Ico 1 N₀,
      |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k| *
        (((n : ℝ) ^ (-t₁) - ((n + 1 : ℕ) : ℝ) ^ (-t₁)) / t₁) ≤
      ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hA : |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k| ≤ 2 * Real.sqrt n := by
      calc |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k|
          ≤ ∑ k ∈ Finset.Icc 1 n, |f k / Real.sqrt k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg k)]
            exact div_le_div_of_nonneg_right (hf_abs k hk.1) (Real.sqrt_nonneg k)
        _ ≤ 2 * Real.sqrt n := sum_Icc_one_div_sqrt_le n
    have hw_nn := rpow_sub_rpow_div_nonneg hn.1 ht₁
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    calc |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k| *
          (((n : ℝ) ^ (-t₁) - ((n + 1 : ℕ) : ℝ) ^ (-t₁)) / t₁)
        ≤ (2 * Real.sqrt n) * (((n : ℝ) ^ (-t₁) - ((n + 1 : ℕ) : ℝ) ^ (-t₁)) / t₁) :=
          mul_le_mul_of_nonneg_right hA hw_nn
      _ = ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), (2 * Real.sqrt n) * z ^ (-(t₁ + 1)) := by
          rw [rpow_sub_rpow_div_eq_integral hn.1 ht₁, intervalIntegral.integral_const_mul]
      _ ≤ ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) := by
          refine intervalIntegral.integral_mono_on hle ?_ ?_ fun z hz ↦ ?_
          · exact (intervalIntegrable_rpow_of_one_le hn1 hle _).const_mul _
          · exact (intervalIntegrable_rpow_of_one_le hn1 hle _).const_mul _
          · have hz_pos : 0 < z := by linarith [hz.1]
            have hsqrt_le : Real.sqrt n ≤ z ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.sqrt_le_sqrt hz.1
            have hrpow_nn : 0 ≤ z ^ (-(t₁ + 1)) := Real.rpow_nonneg hz_pos.le _
            calc (2 * Real.sqrt n) * z ^ (-(t₁ + 1))
                ≤ (2 * z ^ (1 / 2 : ℝ)) * z ^ (-(t₁ + 1)) := by gcongr
              _ = 2 * (z ^ (1 / 2 : ℝ) * z ^ (-(t₁ + 1))) := by ring
              _ = 2 * z ^ (-(t₁ + 1 / 2)) := by
                  rw [← Real.rpow_add hz_pos]
                  congr 2
                  ring
  have hsum_int :
      ∑ n ∈ Finset.Ico 1 N₀, ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) =
        ∫ z in ((1 : ℕ) : ℝ)..(N₀ : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) := by
    refine intervalIntegral.sum_integral_adjacent_intervals_Ico hN₀ fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact (intervalIntegrable_rpow_of_one_le hk1 hkle _).const_mul 2
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N₀ : ℝ) := by
    intro hmem
    rw [Set.uIcc_of_le (by exact_mod_cast hN₀), Set.mem_Icc] at hmem
    linarith
  have hne : -(t₁ + 1 / 2) ≠ -1 := by linarith
  have heval : ∫ z in ((1 : ℕ) : ℝ)..(N₀ : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) =
      2 * ((N₀ : ℝ) ^ (1 / 2 - t₁) - 1) / (1 / 2 - t₁) := by
    rw [intervalIntegral.integral_const_mul, Nat.cast_one,
      integral_rpow (Or.inr ⟨hne, hzero⟩), Real.one_rpow]
    have hexp : -(t₁ + 1 / 2) + 1 = 1 / 2 - t₁ := by ring
    rw [hexp]
    ring
  have hN₀1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hnum_nn : 0 ≤ (N₀ : ℝ) ^ (1 / 2 - t₁) - 1 := by
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ (1 / 2 - t₁) :=
      Real.one_le_rpow hN₀1 (by linarith)
    linarith
  have hnum_le : (N₀ : ℝ) ^ (1 / 2 - t₁) - 1 ≤ Real.sqrt N₀ := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (N₀ : ℝ) ^ (1 / 2 - t₁) ≤ (N₀ : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN₀1 (by linarith)
    linarith
  calc ∑ n ∈ Finset.Ico 1 N₀,
        |∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k| *
          (((n : ℝ) ^ (-t₁) - ((n + 1 : ℕ) : ℝ) ^ (-t₁)) / t₁)
      ≤ ∑ n ∈ Finset.Ico 1 N₀, ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) :=
        Finset.sum_le_sum hterm
    _ = ∫ z in ((1 : ℕ) : ℝ)..(N₀ : ℝ), 2 * z ^ (-(t₁ + 1 / 2)) := hsum_int
    _ = 2 * ((N₀ : ℝ) ^ (1 / 2 - t₁) - 1) / (1 / 2 - t₁) := heval
    _ ≤ 2 * Real.sqrt N₀ / (1 / 4) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    _ = 8 * Real.sqrt N₀ := by ring

/-- **Almost-decreasing bound for scaled Dirichlet partial sums** under eventual nonnegativity:
if $|f(n)| \le 1$ for $n \ge 1$ and $\sum_{n=1}^{N} f(n)/\sqrt{n} \ge 0$ for all $N \ge N_0$,
then for $0 < t_1 < t_2 < 1/4$ and $M \ge N_0$,
`scaledDirichletPartialSum f M t₂ ≤ scaledDirichletPartialSum f M t₁ + 8 * Real.sqrt N₀`. -/
theorem scaledDirichletPartialSum_sub_le_of_nonneg {f : ℕ → ℝ} {N₀ M : ℕ} {t₁ t₂ : ℝ}
    (hf_abs : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1 / 4)
    (hM : N₀ ≤ M) (hf_nonneg : ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n / Real.sqrt n) :
    scaledDirichletPartialSum f M t₂ ≤ scaledDirichletPartialSum f M t₁ + 8 * Real.sqrt N₀ := by
  by_cases hM0 : M = 0
  · subst hM0
    simp [show (0 : ℝ) ≤ 8 * Real.sqrt N₀ by positivity]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have ht₂_pos : 0 < t₂ := lt_trans ht₁ ht₁₂
    rw [scaledDirichletPartialSum_eq_by_parts hM1 t₂,
      scaledDirichletPartialSum_eq_by_parts hM1 t₁]
    set A : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k / Real.sqrt k
    set w : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) ^ (-t) - ((n + 1 : ℕ) : ℝ) ^ (-t)) / t
    set K : ℕ := max N₀ 1
    have hK1 : 1 ≤ K := le_max_right N₀ 1
    have hKM : K ≤ M := max_le hM hM1
    have htail_le : ∑ n ∈ Finset.Ico K M, A n * w n t₂ ≤
        ∑ n ∈ Finset.Ico K M, A n * w n t₁ := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := hK1.trans hn.1
      have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn.1
      exact mul_le_mul_of_nonneg_left (rpow_sub_rpow_div_antitone hn1 ht₁ ht₁₂.le)
        (hf_nonneg n hnN₀)
    have htop_le : A M * ((M : ℝ) ^ (-t₂) / t₂) ≤ A M * ((M : ℝ) ^ (-t₁) / t₁) :=
      mul_le_mul_of_nonneg_left (rpow_neg_div_antitone hM1 ht₁ ht₁₂.le) (hf_nonneg M hM)
    have hhead_le : ∑ n ∈ Finset.Ico 1 K, A n * (w n t₂ - w n t₁) ≤ 8 * Real.sqrt N₀ := by
      by_cases hN₀1 : N₀ ≤ 1
      · have hK_eq : K = 1 := max_eq_right hN₀1
        simp [hK_eq, show (0 : ℝ) ≤ 8 * Real.sqrt N₀ by positivity]
      · have hK_eq : K = N₀ := max_eq_left (by omega)
        rw [hK_eq]
        have hstep : ∑ n ∈ Finset.Ico 1 N₀, A n * (w n t₂ - w n t₁) ≤
            ∑ n ∈ Finset.Ico 1 N₀, |A n| * w n t₁ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have hw_diff : 0 ≤ w n t₁ - w n t₂ :=
            sub_nonneg.mpr (rpow_sub_rpow_div_antitone hn.1 ht₁ ht₁₂.le)
          have hw2_nn : 0 ≤ w n t₂ := rpow_sub_rpow_div_nonneg hn.1 ht₂_pos
          calc A n * (w n t₂ - w n t₁)
              = (-A n) * (w n t₁ - w n t₂) := by ring
            _ ≤ |A n| * (w n t₁ - w n t₂) :=
                mul_le_mul_of_nonneg_right (neg_le_abs (A n)) hw_diff
            _ ≤ |A n| * w n t₁ :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg (A n))
        exact hstep.trans (sum_Ico_abs_mul_integral_le hf_abs (by omega) ht₁ (ht₁₂.trans ht₂))
    have hsplit₂ := (Finset.sum_Ico_consecutive (fun n ↦ A n * w n t₂) hK1 hKM).symm
    have hsplit₁ := (Finset.sum_Ico_consecutive (fun n ↦ A n * w n t₁) hK1 hKM).symm
    have hhead_diff : ∑ n ∈ Finset.Ico 1 K, A n * w n t₂ -
        ∑ n ∈ Finset.Ico 1 K, A n * w n t₁ =
        ∑ n ∈ Finset.Ico 1 K, A n * (w n t₂ - w n t₁) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    linarith

/-- **Almost-increasing bound for scaled Dirichlet partial sums** under eventual nonpositivity:
if $|f(n)| \le 1$ for $n \ge 1$ and $\sum_{n=1}^{N} f(n)/\sqrt{n} \le 0$ for all $N \ge N_0$,
then for $0 < t_1 < t_2 < 1/4$ and $M \ge N_0$,
`scaledDirichletPartialSum f M t₁ ≤ scaledDirichletPartialSum f M t₂ + 8 * Real.sqrt N₀`. -/
theorem scaledDirichletPartialSum_sub_le_of_nonpos {f : ℕ → ℝ} {N₀ M : ℕ} {t₁ t₂ : ℝ}
    (hf_abs : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1 / 4)
    (hM : N₀ ≤ M) (hf_nonpos : ∀ N : ℕ, N₀ ≤ N → ∑ n ∈ Finset.Icc 1 N, f n / Real.sqrt n ≤ 0) :
    scaledDirichletPartialSum f M t₁ ≤ scaledDirichletPartialSum f M t₂ + 8 * Real.sqrt N₀ := by
  have hneg := scaledDirichletPartialSum_sub_le_of_nonneg (f := -f)
    (fun n hn ↦ by simpa [Pi.neg_apply, abs_neg] using hf_abs n hn)
    ht₁ ht₁₂ ht₂ hM
    (fun N hN ↦ by
      have := hf_nonpos N hN
      simp only [Pi.neg_apply, neg_div, Finset.sum_neg_distrib, neg_nonneg]
      exact this)
  rw [scaledDirichletPartialSum_neg, scaledDirichletPartialSum_neg] at hneg
  linarith

/-- **Almost-decreasing bound for scaled Dirichlet series** under eventual nonnegativity:
passes `AnalyticNumberTheory.scaledDirichletPartialSum_sub_le_of_nonneg` to the limit
`M → ∞` under explicit convergence at `t₁` and `t₂`. -/
theorem scaledDirichletSeries_sub_le_of_nonneg {f : ℕ → ℝ} {N₀ : ℕ} {t₁ t₂ L₁ L₂ : ℝ}
    (hf_abs : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1 / 4)
    (hf_nonneg : ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n / Real.sqrt n)
    (hL₁ : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t₁)))
      Filter.atTop (nhds L₁))
    (hL₂ : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t₂)))
      Filter.atTop (nhds L₂)) :
    scaledDirichletSeries f t₂ ≤ scaledDirichletSeries f t₁ + 8 * Real.sqrt N₀ := by
  rw [scaledDirichletSeries_eq_of_tendsto hL₂, scaledDirichletSeries_eq_of_tendsto hL₁]
  have htend₁ : Filter.Tendsto (fun M : ℕ ↦ scaledDirichletPartialSum f M t₁ + 8 * Real.sqrt N₀)
      Filter.atTop (nhds (t₁⁻¹ * L₁ + 8 * Real.sqrt N₀)) :=
    (hL₁.const_mul t₁⁻¹).add_const (8 * Real.sqrt N₀)
  have htend₂ : Filter.Tendsto (fun M : ℕ ↦ scaledDirichletPartialSum f M t₂)
      Filter.atTop (nhds (t₂⁻¹ * L₂)) :=
    hL₂.const_mul t₂⁻¹
  refine le_of_tendsto_of_tendsto htend₂ htend₁ ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with M hM
  exact scaledDirichletPartialSum_sub_le_of_nonneg hf_abs ht₁ ht₁₂ ht₂ hM hf_nonneg

/-- **Almost-increasing bound for scaled Dirichlet series** under eventual nonpositivity:
passes `AnalyticNumberTheory.scaledDirichletPartialSum_sub_le_of_nonpos` to the limit
`M → ∞` under explicit convergence at `t₁` and `t₂`. -/
theorem scaledDirichletSeries_sub_le_of_nonpos {f : ℕ → ℝ} {N₀ : ℕ} {t₁ t₂ L₁ L₂ : ℝ}
    (hf_abs : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1 / 4)
    (hf_nonpos : ∀ N : ℕ, N₀ ≤ N → ∑ n ∈ Finset.Icc 1 N, f n / Real.sqrt n ≤ 0)
    (hL₁ : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t₁)))
      Filter.atTop (nhds L₁))
    (hL₂ : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, f n * (n : ℝ) ^ (-(1 / 2 + t₂)))
      Filter.atTop (nhds L₂)) :
    scaledDirichletSeries f t₁ ≤ scaledDirichletSeries f t₂ + 8 * Real.sqrt N₀ := by
  have hL₁_neg : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, (-f) n * (n : ℝ) ^ (-(1 / 2 + t₁)))
      Filter.atTop (nhds (-L₁)) := by
    simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact hL₁.neg
  have hL₂_neg : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, (-f) n * (n : ℝ) ^ (-(1 / 2 + t₂)))
      Filter.atTop (nhds (-L₂)) := by
    simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact hL₂.neg
  have hneg := scaledDirichletSeries_sub_le_of_nonneg (f := -f) (L₁ := -L₁) (L₂ := -L₂)
    (fun n hn ↦ by simpa [Pi.neg_apply, abs_neg] using hf_abs n hn)
    ht₁ ht₁₂ ht₂
    (fun N hN ↦ by
      have := hf_nonpos N hN
      simp only [Pi.neg_apply, neg_div, Finset.sum_neg_distrib, neg_nonneg]
      exact this)
    hL₁_neg hL₂_neg
  rw [scaledDirichletSeries_eq_of_tendsto hL₂_neg,
    scaledDirichletSeries_eq_of_tendsto hL₁_neg] at hneg
  rw [scaledDirichletSeries_eq_of_tendsto hL₁, scaledDirichletSeries_eq_of_tendsto hL₂]
  linarith

/-! ### Active Positive and Negative Witnesses -/

/-- Positive witness: for the constant-one sequence `f ≡ 1`, `s ↦ dirichletPartialSum f x s / s`
is antitone on `(0, ∞)`. -/
theorem antitoneOn_dirichletPartialSum_div_self_const_one (x : ℝ) :
    AntitoneOn (fun s : ℝ ↦ dirichletPartialSum (fun _ ↦ (1 : ℝ)) x s / s) (Set.Ioi 0) :=
  antitoneOn_dirichletPartialSum_div_self fun _ _ _ ↦ by simp

/-- Negative witness: for the alternating sequence `n ↦ (-1) ^ n` at cutoff `x = 2`,
`s ↦ dirichletPartialSum (fun n ↦ (-1 : ℝ) ^ n) 2 s / s` fails to be antitone on `(0, ∞)`. -/
theorem not_antitoneOn_dirichletPartialSum_div_self_alternating :
    ¬ AntitoneOn (fun s : ℝ ↦ dirichletPartialSum (fun n ↦ (-1 : ℝ) ^ n) 2 s / s)
      (Set.Ioi 0) := by
  intro hanti
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hle := hanti h1 h2 (by norm_num)
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [dirichletPartialSum_def, hfloor, hIcc, Finset.sum_insert,
    Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat] at hle
  norm_num at hle

end AnalyticNumberTheory
