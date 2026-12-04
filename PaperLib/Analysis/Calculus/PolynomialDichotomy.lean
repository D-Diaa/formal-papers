/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Superlinear Polynomial Root-Gap Dichotomies and Continuous Barrier Arguments

Quantitative superlinear polynomial sublevel-set dichotomies, continuous-path intermediate-value
barriers on preconnected topological spaces, and Korevaar rational exponent and cutoff inequalities.

## Mathematical summary

1. **Superlinear polynomial sublevel sets and root-gap dichotomies**:
   For `δ₀, C₁, C₂ : ℝ` and `p : ℕ`, the non-negative superlinear sublevel set
   `Real.superlinearSublevel δ₀ C₁ C₂ p = {x : ℝ | 0 ≤ x ∧ x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p}`
   admits an explicit strictly forbidden open gap `(a, b)` around `[C₃, C₃ + M]` whenever
   `0 ≤ C₁`, `0 ≤ C₂`, `0 < C₃`, `0 ≤ M`, `0 < δ₀`, and
   `δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃`: specifically, setting
   `a = δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p)` gives `0 ≤ a < C₃`, and continuity at `C₃ + M` yields
   `b > C₃ + M` such that every `x ∈ superlinearSublevel δ₀ C₁ C₂ p` satisfies `x ≤ a ∨ b ≤ x`.
   When moreover `0 < C₂` and `2 ≤ p`, strict convexity of
   `g x = C₁ + C₂ * x ^ p - x / δ₀ ^ 2` on `[0, ∞)` produces unique roots `a` and `b` of
   `x / δ₀ ^ 2 = C₁ + C₂ * x ^ p` with `0 ≤ a < C₃ ≤ C₃ + M < b` and the exact decomposition
   `superlinearSublevel δ₀ C₁ C₂ p = Set.Icc 0 a ∪ Set.Ici b`.

2. **Continuous-path dichotomy barrier theorems**:
   On any topological space `α` and preconnected subset `s : Set α`, if `Λ : α → ℝ` is continuous
   on `s`, starts strictly below `C₃` at some `t₀ ∈ s`, and satisfies a conditional dichotomy
   `C₃ ≤ Λ t → Λ t ≤ a ∨ b ≤ Λ t` for constants `a < C₃ < b`, then `Λ t < C₃` for all `t ∈ s`.
   Combining this topological barrier with the superlinear polynomial dichotomy shows that any
   non-negative continuous family `Λ` on `s` satisfying the conditional superlinear estimate
   `C₃ ≤ Λ t → Λ t / δ₀ ^ 2 ≤ C₁ + C₂ * Λ t ^ p` under `δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃` remains
   strictly bounded by `C₃` (and hence bounded by `C₃ + M` for every `0 ≤ M`) along all of `s`.

3. **Korevaar rational exponent and quadratic cutoff inequalities**:
   For `1 ≤ n`, the Korevaar exponent `Real.korevaarExponent n = 1 / (11 * (n : ℝ))` satisfies
   `0 < c < 1` and the trace-absorption inequality
   `(1 + c) * ((1 + c) / (1 - c)) + 2 * c < 1 + 1 / (2 * (n : ℝ))` (and `≤`). The quadratic
   cutoff `1 + gSq / δ₀ ^ 2 - 2 * xSq` is strictly negative outside the radius-`5 / 4` ball when
   `gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2`, is bounded above by `221 / 100`, and satisfies the base
   dominance `4 * (n : ℝ) * K ≤ ((221 / 100 : ℝ)⁻¹) ^ (11 * n) *`
   `(4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * K)`.

4. **Non-vacuity and sharpness witnesses**:
   Includes the concrete degree-`7` root-gap witness `10 ^ 541 * x ≤ 1 + x ^ 7` splitting `[0, ∞)`
   with `a < 1 < 100 < b`, together with a sharpness counterexample at `δ₀ = C₁ = C₂ = C₃ = 1` and
   `p = 2` where `[0, 1] ⊆ superlinearSublevel 1 1 1 2` and the identity path reaches `C₃ = 1`.

## Main declarations

* `Real.superlinearSublevel`, `Real.superlinearSublevel_def`, `Real.mem_superlinearSublevel_iff`,
  `Real.zero_mem_superlinearSublevel`, `Real.isClosed_superlinearSublevel`,
  `Real.superlinearSublevel_mono_delta`.
* `Real.le_or_gt_of_mem_superlinearSublevel`, `Real.exists_dichotomy_of_superlinear_bound`,
  `Real.exists_exact_roots_superlinearSublevel`, `Real.exists_pos_delta_dichotomy`.
* `Real.forall_lt_of_isPreconnected_of_conditional_dichotomy`,
  `Real.forall_lt_of_isPreconnected_of_superlinear_bound`,
  `Real.forall_le_add_of_isPreconnected_of_superlinear_bound`.
* `Real.korevaarExponent`, `Real.korevaarExponent_def`, `Real.korevaarExponent_zero`,
  `Real.korevaarExponent_pos`, `Real.korevaarExponent_lt_one`,
  `Real.korevaarExponent_trace_lt`, `Real.korevaarExponent_trace_bound`,
  `Real.korevaar_cutoff_neg_outside_ball`, `Real.korevaar_cutoff_le_threshold`,
  `Real.korevaar_threshold_base_le`, `Real.korevaar_cutoff_vanish_and_threshold`.
* `Real.exists_dichotomy_pow_seven_ten_pow_541`,
  `Real.Icc_zero_one_subset_superlinearSublevel_unit_sq`,
  `Real.superlinear_barrier_sharpness_unit_sq`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Real

/-! ### 1. Superlinear Polynomial Dichotomy Set and Root-Gap Theorems -/

section PolynomialDichotomy

/-- The non-negative sublevel set `{x : ℝ | 0 ≤ x ∧ x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p}` associated with
a superlinear polynomial inequality `x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p`. -/
def superlinearSublevel (δ₀ C₁ C₂ : ℝ) (p : ℕ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p}

theorem superlinearSublevel_def (δ₀ C₁ C₂ : ℝ) (p : ℕ) :
    superlinearSublevel δ₀ C₁ C₂ p = {x : ℝ | 0 ≤ x ∧ x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p} :=
  rfl

@[simp, grind =]
theorem mem_superlinearSublevel_iff {δ₀ C₁ C₂ : ℝ} {p : ℕ} {x : ℝ} :
    x ∈ superlinearSublevel δ₀ C₁ C₂ p ↔ 0 ≤ x ∧ x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p :=
  Iff.rfl

/-- Zero belongs to `superlinearSublevel δ₀ C₁ C₂ p` whenever `0 ≤ C₁` and `0 ≤ C₂`. -/
theorem zero_mem_superlinearSublevel {δ₀ C₁ C₂ : ℝ} {p : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    (0 : ℝ) ∈ superlinearSublevel δ₀ C₁ C₂ p := by
  rw [mem_superlinearSublevel_iff, zero_div]
  exact ⟨le_rfl, add_nonneg hC₁ (mul_nonneg hC₂ (pow_nonneg le_rfl p))⟩

/-- The sublevel set `superlinearSublevel δ₀ C₁ C₂ p` is closed in `ℝ`. -/
theorem isClosed_superlinearSublevel (δ₀ C₁ C₂ : ℝ) (p : ℕ) :
    IsClosed (superlinearSublevel δ₀ C₁ C₂ p) := by
  rw [superlinearSublevel_def]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_le (continuous_id.div_const (δ₀ ^ 2))
      (continuous_const.add (continuous_const.mul (continuous_pow p))))

/-- Decreasing `δ₀ > 0` shrinks `superlinearSublevel δ₀ C₁ C₂ p`. -/
theorem superlinearSublevel_mono_delta {δ₁ δ₂ C₁ C₂ : ℝ} {p : ℕ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    superlinearSublevel δ₁ C₁ C₂ p ⊆ superlinearSublevel δ₂ C₁ C₂ p := by
  intro x hx
  rw [mem_superlinearSublevel_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := pow_le_pow_left₀ hδ₁.le hδ 2
  have hdiv : x / δ₂ ^ 2 ≤ x / δ₁ ^ 2 :=
    div_le_div_of_nonneg_left hx.1 (pow_pos hδ₁ 2) hsq
  exact hdiv.trans hx.2

/-- Explicit exclusion of the intermediate interval `(δ₀ ^ 2 * (C₁ + C₂ * R ^ p), R]`: for any
`R : ℝ`, if `0 < δ₀`, `0 ≤ C₂`, and `x ∈ superlinearSublevel δ₀ C₁ C₂ p`, then either
`x ≤ δ₀ ^ 2 * (C₁ + C₂ * R ^ p)` or `R < x`. -/
theorem le_or_gt_of_mem_superlinearSublevel {δ₀ C₁ C₂ R x : ℝ} {p : ℕ}
    (hδ₀ : 0 < δ₀) (hC₂ : 0 ≤ C₂)
    (hx : x ∈ superlinearSublevel δ₀ C₁ C₂ p) :
    x ≤ δ₀ ^ 2 * (C₁ + C₂ * R ^ p) ∨ R < x := by
  rw [mem_superlinearSublevel_iff] at hx
  rcases lt_or_ge R x with hRx | hxR
  · exact Or.inr hRx
  · left
    have hδsq : 0 < δ₀ ^ 2 := pow_pos hδ₀ 2
    have hxp : x ^ p ≤ R ^ p := pow_le_pow_left₀ hx.1 hxR p
    have hpoly : C₁ + C₂ * x ^ p ≤ C₁ + C₂ * R ^ p :=
      add_le_add_right (mul_le_mul_of_nonneg_left hxp hC₂) C₁
    have hdiv : x / δ₀ ^ 2 ≤ C₁ + C₂ * R ^ p := hx.2.trans hpoly
    have hmul := (div_le_iff₀ hδsq).mp hdiv
    linarith

/-- Quantitative superlinear polynomial dichotomy with explicit lower threshold
`a = δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p)`: whenever `0 ≤ C₁`, `0 ≤ C₂`, `0 < C₃`, `0 ≤ M`, `0 < δ₀`,
and `δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃`, there exist `a, b : ℝ` with
`a = δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p)`, `0 ≤ a`, `a < C₃`, and `C₃ + M < b` such that every
`x ∈ superlinearSublevel δ₀ C₁ C₂ p` satisfies `x ≤ a ∨ b ≤ x`. -/
theorem exists_dichotomy_of_superlinear_bound {p : ℕ} {C₁ C₂ C₃ M δ₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hsmall : δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃) :
    ∃ a b : ℝ, a = δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) ∧
      0 ≤ a ∧ a < C₃ ∧ C₃ + M < b ∧
      ∀ x ∈ superlinearSublevel δ₀ C₁ C₂ p, x ≤ a ∨ b ≤ x := by
  set R : ℝ := C₃ + M
  set a : ℝ := δ₀ ^ 2 * (C₁ + C₂ * R ^ p)
  have hR_pos : 0 < R := by linarith
  have hδsq : 0 < δ₀ ^ 2 := pow_pos hδ₀ 2
  have ha_nonneg : 0 ≤ a :=
    mul_nonneg hδsq.le (add_nonneg hC₁ (mul_nonneg hC₂ (pow_nonneg hR_pos.le p)))
  have ha_lt_R : a < R := by linarith
  have hgap_R : C₁ + C₂ * R ^ p < R / δ₀ ^ 2 := by
    rw [lt_div_iff₀ hδsq]
    linarith
  have hcont : ContinuousAt (fun x : ℝ ↦ x / δ₀ ^ 2 - (C₁ + C₂ * x ^ p)) R :=
    ((continuous_id.div_const (δ₀ ^ 2)).sub
      (continuous_const.add (continuous_const.mul (continuous_pow p)))).continuousAt
  have hpos_R : 0 < R / δ₀ ^ 2 - (C₁ + C₂ * R ^ p) := sub_pos.mpr hgap_R
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont
    ((R / δ₀ ^ 2 - (C₁ + C₂ * R ^ p)) / 2) (half_pos hpos_R)
  refine ⟨a, R + ε / 2, rfl, ha_nonneg, hsmall, by linarith, ?_⟩
  intro x hx
  rcases le_or_gt_of_mem_superlinearSublevel hδ₀ hC₂ hx with hxa | hRx
  · exact Or.inl hxa
  · right
    by_contra hbx
    push Not at hbx
    have hdist : dist x R < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hRx)]
      linarith
    have hclose := hε hdist
    rw [Real.dist_eq] at hclose
    have hsub_pos : 0 < x / δ₀ ^ 2 - (C₁ + C₂ * x ^ p) := by
      have hlt := (abs_lt.mp hclose).1
      linarith
    have hx_mem := (mem_superlinearSublevel_iff.mp hx).2
    linarith

private lemma tendsto_superlinearGap_atTop {δ₀ C₁ C₂ : ℝ} {p : ℕ}
    (hC₂ : 0 < C₂) (hp : 2 ≤ p) :
    Tendsto (fun x : ℝ ↦ C₁ + C₂ * x ^ p - x / δ₀ ^ 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 ((|B - C₁| + 1 + |1 / δ₀ ^ 2|) / C₂), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_bound : (|B - C₁| + 1 + |1 / δ₀ ^ 2|) / C₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hmul_x : |B - C₁| + 1 + |1 / δ₀ ^ 2| ≤ C₂ * x := by
    have h := (div_le_iff₀ hC₂).mp hx_bound
    linarith
  have hx_pow : x ^ 2 ≤ x ^ p := pow_le_pow_right₀ hx1 hp
  have hC₂_pow : C₂ * x ^ 2 ≤ C₂ * x ^ p := mul_le_mul_of_nonneg_left hx_pow hC₂.le
  have hx_div : x / δ₀ ^ 2 ≤ |1 / δ₀ ^ 2| * x := by
    calc
      x / δ₀ ^ 2 = (1 / δ₀ ^ 2) * x := by ring
      _ ≤ |1 / δ₀ ^ 2| * x := mul_le_mul_of_nonneg_right (le_abs_self _) hx0
  have hB_le : B - C₁ ≤ |B - C₁| * x := by
    calc
      B - C₁ ≤ |B - C₁| := le_abs_self _
      _ = |B - C₁| * 1 := (mul_one _).symm
      _ ≤ |B - C₁| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
  have hquad : (|B - C₁| + 1 + |1 / δ₀ ^ 2|) * x ≤ C₂ * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hmul_x hx0
    linarith
  linarith

/-- Exact two-root decomposition of `superlinearSublevel δ₀ C₁ C₂ p` when `0 < C₂` and `2 ≤ p`:
under `0 ≤ C₁`, `0 < C₃`, `0 ≤ M`, `0 < δ₀`, and `δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃`, there
exist unique roots `a` and `b` of `x / δ₀ ^ 2 = C₁ + C₂ * x ^ p` in `[0, C₃ + M]` and `[C₃, ∞)`
respectively, satisfying `0 ≤ a < C₃ ≤ C₃ + M < b` and
`superlinearSublevel δ₀ C₁ C₂ p = Set.Icc 0 a ∪ Set.Ici b`. -/
theorem exists_exact_roots_superlinearSublevel {p : ℕ} {C₁ C₂ C₃ M δ₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hp : 2 ≤ p) (hC₃ : 0 < C₃) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hsmall : δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < C₃ ∧ C₃ + M < b ∧
      a / δ₀ ^ 2 = C₁ + C₂ * a ^ p ∧
      b / δ₀ ^ 2 = C₁ + C₂ * b ^ p ∧
      (∀ x ∈ Icc 0 (C₃ + M), x / δ₀ ^ 2 = C₁ + C₂ * x ^ p → x = a) ∧
      (∀ x ∈ Ici C₃, x / δ₀ ^ 2 = C₁ + C₂ * x ^ p → x = b) ∧
      superlinearSublevel δ₀ C₁ C₂ p = Icc 0 a ∪ Ici b := by
  set R : ℝ := C₃ + M
  set g : ℝ → ℝ := fun x ↦ C₁ + C₂ * x ^ p - x / δ₀ ^ 2
  have hδsq : 0 < δ₀ ^ 2 := pow_pos hδ₀ 2
  have hR_ge : C₃ ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_pow p))).sub
      (continuous_id.div_const (δ₀ ^ 2))
  -- Strict convexity of `g` on `[0, ∞)`
  have hg_sconv : StrictConvexOn ℝ (Ici 0) g := by
    have hpow : StrictConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ p) := strictConvexOn_pow hp
    refine ⟨convex_Ici 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    have hp_ineq := hpow.2 hx hy hxy hu hv huv
    simp only [smul_eq_mul] at hp_ineq ⊢
    have hmul_lt := mul_lt_mul_of_pos_left hp_ineq hC₂
    have hlin_eq : (u * x + v * y) / δ₀ ^ 2 = u * (x / δ₀ ^ 2) + v * (y / δ₀ ^ 2) := by ring
    have hconst_eq : C₁ = (u + v) * C₁ := by rw [huv, one_mul]
    simp only [g]
    linarith
  have hg0 : 0 ≤ g 0 := by
    have h0p : (0 : ℝ) ^ p = 0 := zero_pow (by omega)
    simp only [g, h0p, mul_zero, add_zero, zero_div, sub_zero]
    exact hC₁
  have hgR : g R < 0 := by
    simp only [g, sub_neg]
    rw [lt_div_iff₀ hδsq]
    linarith
  have hgC₃ : g C₃ < 0 := by
    have hC₃p : C₃ ^ p ≤ R ^ p := pow_le_pow_left₀ hC₃.le hR_ge p
    have hle : δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) ≤ δ₀ ^ 2 * (C₁ + C₂ * R ^ p) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hC₃p hC₂.le) C₁) hδsq.le
    simp only [g, sub_neg]
    rw [lt_div_iff₀ hδsq]
    linarith
  -- Root `a ∈ [0, C₃)` by IVT on `[0, C₃]`
  have hIVT_a : (0 : ℝ) ∈ Icc (g C₃) (g 0) := ⟨hgC₃.le, hg0⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' hC₃.le hg_cont.continuousOn hIVT_a
  have ha0 : 0 ≤ a := ha_mem.1
  have ha_lt_C₃ : a < C₃ := lt_of_le_of_ne ha_mem.2 (fun h ↦ by subst h; linarith)
  have ha_lt_R : a < R := ha_lt_C₃.trans_le hR_ge
  -- Find `K > R` with `0 < g K`, then root `b ∈ (R, K)` by IVT on `[R, K]`
  have htend : ∀ᶠ x in atTop, 1 ≤ g x :=
    tendsto_atTop.mp (tendsto_superlinearGap_atTop (δ₀ := δ₀) (C₁ := C₁) hC₂ hp) 1
  rw [eventually_atTop] at htend
  obtain ⟨K₀, hK₀⟩ := htend
  set K : ℝ := max (R + 1) K₀
  have hRK : R < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgK : 1 ≤ g K := hK₀ K (le_max_right _ _)
  have hIVT_b : (0 : ℝ) ∈ Icc (g R) (g K) := ⟨hgR.le, by linarith⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hRK.le hg_cont.continuousOn hIVT_b
  have hRb : R < b := lt_of_le_of_ne hb_mem.1 (fun h ↦ by subst h; linarith)
  have hab : a < b := ha_lt_R.trans hRb
  have hb0 : 0 ≤ b := ha0.trans hab.le
  -- Sign analysis of strictly convex `g` relative to its two roots `a < b` in `[0, ∞)`:
  -- 1. For `x ∈ (a, b)`: `x` is a strict convex combination of `a` and `b`, so `g x < 0`.
  have hg_neg_Ioo : ∀ x, a < x → x < b → g x < 0 := by
    intro x hax hxb
    have hx_seg : x ∈ openSegment ℝ a b := by
      rw [openSegment_eq_Ioo hab]
      exact ⟨hax, hxb⟩
    have hlt := hg_sconv.lt_on_openSegment ha0 hb0 hab.ne hx_seg
    rw [ha_eq, hb_eq, max_self] at hlt
    exact hlt
  -- 2. For `0 ≤ x < a`: `a ∈ (x, b)`, so if `g x ≤ 0`, then `g a < max (g x) (g b) = 0`.
  have hg_pos_left : ∀ x, 0 ≤ x → x < a → 0 < g x := by
    intro x hx0 hxa
    by_contra hgx
    push Not at hgx
    have ha_seg : a ∈ openSegment ℝ x b := by
      rw [openSegment_eq_Ioo (hxa.trans hab)]
      exact ⟨hxa, hab⟩
    have hlt := hg_sconv.lt_on_openSegment hx0 hb0 (hxa.trans hab).ne ha_seg
    rw [ha_eq, hb_eq] at hlt
    have hmax : max (g x) 0 ≤ 0 := max_le hgx le_rfl
    linarith
  -- 3. For `b < x`: `b ∈ (a, x)`, so if `g x ≤ 0`, then `g b < max (g a) (g x) = 0`.
  have hg_pos_right : ∀ x, b < x → 0 < g x := by
    intro x hbx
    by_contra hgx
    push Not at hgx
    have hx0 : 0 ≤ x := hb0.trans hbx.le
    have hb_seg : b ∈ openSegment ℝ a x := by
      rw [openSegment_eq_Ioo (hab.trans hbx)]
      exact ⟨hab, hbx⟩
    have hlt := hg_sconv.lt_on_openSegment ha0 hx0 (hab.trans hbx).ne hb_seg
    rw [ha_eq, hb_eq] at hlt
    have hmax : max 0 (g x) ≤ 0 := max_le le_rfl hgx
    linarith
  have ha_root : a / δ₀ ^ 2 = C₁ + C₂ * a ^ p := by
    simp only [g] at ha_eq
    linarith
  have hb_root : b / δ₀ ^ 2 = C₁ + C₂ * b ^ p := by
    simp only [g] at hb_eq
    linarith
  refine ⟨a, b, ha0, ha_lt_C₃, hRb, ha_root, hb_root, ?_, ?_, ?_⟩
  · intro x hx hx_eq
    have hgx : g x = 0 := by simp only [g]; linarith
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · linarith [hg_pos_left x hx.1 hlt]
    · rfl
    · have hxb : x < b := hx.2.trans_lt hRb
      linarith [hg_neg_Ioo x hgt hxb]
  · intro x hx hx_eq
    have hgx : g x = 0 := by simp only [g]; linarith
    have hx_gt_a : a < x := ha_lt_C₃.trans_le hx
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · linarith [hg_neg_Ioo x hx_gt_a hlt]
    · rfl
    · linarith [hg_pos_right x hgt]
  · ext x
    rw [mem_superlinearSublevel_iff, mem_union, mem_Icc, mem_Ici]
    have hg_iff : x / δ₀ ^ 2 ≤ C₁ + C₂ * x ^ p ↔ 0 ≤ g x := by
      simp only [g]
      constructor <;> intro h <;> linarith
    rw [hg_iff]
    constructor
    · rintro ⟨hx0, hgx⟩
      rcases le_or_gt x a with hxa | hax
      · exact Or.inl ⟨hx0, hxa⟩
      · right
        by_contra hbx
        push Not at hbx
        linarith [hg_neg_Ioo x hax hbx]
    · rintro (⟨hx0, hxa⟩ | hbx)
      · refine ⟨hx0, ?_⟩
        rcases eq_or_lt_of_le hxa with rfl | hlt
        · linarith
        · exact (hg_pos_left x hx0 hlt).le
      · refine ⟨hb0.trans hbx, ?_⟩
        rcases eq_or_lt_of_le hbx with rfl | hlt
        · linarith
        · exact (hg_pos_right x hlt).le

/-- Existence of a positive smallness threshold `δ_max > 0` uniformly enforcing the superlinear
smallness inequality and root-gap dichotomy for all `0 < δ₀ ≤ δ_max`. -/
theorem exists_pos_delta_dichotomy {C₁ C₂ C₃ M : ℝ} (p : ℕ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hM : 0 ≤ M) :
    ∃ δ_max : ℝ, 0 < δ_max ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ_max →
        δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃ ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < C₃ ∧ C₃ + M < b ∧
          ∀ x ∈ superlinearSublevel δ₀ C₁ C₂ p, x ≤ a ∨ b ≤ x := by
  set D : ℝ := C₁ + C₂ * (C₃ + M) ^ p + 1
  have hR_nonneg : 0 ≤ C₃ + M := by linarith
  have hpoly_nonneg : 0 ≤ C₁ + C₂ * (C₃ + M) ^ p :=
    add_nonneg hC₁ (mul_nonneg hC₂ (pow_nonneg hR_nonneg p))
  have hD_pos : 0 < D := by linarith
  set δ_max : ℝ := Real.sqrt (C₃ / (2 * D))
  have hquot_pos : 0 < C₃ / (2 * D) := div_pos hC₃ (by linarith)
  have hδ_max_pos : 0 < δ_max := Real.sqrt_pos.mpr hquot_pos
  refine ⟨δ_max, hδ_max_pos, fun δ₀ hδ₀ hle ↦ ?_⟩
  have hsq_le : δ₀ ^ 2 ≤ C₃ / (2 * D) := by
    calc
      δ₀ ^ 2 ≤ δ_max ^ 2 := pow_le_pow_left₀ hδ₀.le hle 2
      _ = C₃ / (2 * D) := Real.sq_sqrt hquot_pos.le
  have hsmall : δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) < C₃ := by
    have h1 : δ₀ ^ 2 * (C₁ + C₂ * (C₃ + M) ^ p) ≤ δ₀ ^ 2 * D :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hδ₀.le 2)
    have h2 : δ₀ ^ 2 * D ≤ (C₃ / (2 * D)) * D :=
      mul_le_mul_of_nonneg_right hsq_le hD_pos.le
    have h3 : (C₃ / (2 * D)) * D = C₃ / 2 := by
      field_simp [hD_pos.ne']
    linarith
  obtain ⟨a, b, _, ha0, haC₃, hbR, hgap⟩ :=
    exists_dichotomy_of_superlinear_bound hC₁ hC₂ hC₃ hM hδ₀ hsmall
  exact ⟨hsmall, a, b, ha0, haC₃, hbR, hgap⟩

end PolynomialDichotomy

/-! ### 2. Continuous-Path Dichotomy Barrier Theorems -/

section ContinuousDichotomyBarrier

variable {α : Type*} [TopologicalSpace α]

/-- Continuous-path dichotomy barrier on a preconnected set: if `Λ : α → ℝ` is continuous on a
preconnected set `s`, satisfies `Λ t₀ < C₃` at some basepoint `t₀ ∈ s`, and obeys a conditional
root-gap dichotomy `C₃ ≤ Λ t → Λ t ≤ a ∨ b ≤ Λ t` for constants `a < C₃ < b`, then `Λ t < C₃` for
every `t ∈ s`. -/
theorem forall_lt_of_isPreconnected_of_conditional_dichotomy {s : Set α}
    (hs : IsPreconnected s) {t₀ : α} (ht₀ : t₀ ∈ s) {Λ : α → ℝ} (hcont : ContinuousOn Λ s)
    {a C₃ b : ℝ} (ha : a < C₃) (hb : C₃ < b) (hΛ₀ : Λ t₀ < C₃)
    (hdich : ∀ t ∈ s, C₃ ≤ Λ t → Λ t ≤ a ∨ b ≤ Λ t) :
    ∀ t ∈ s, Λ t < C₃ := by
  intro t ht
  by_contra hge
  push Not at hge
  obtain ⟨t₁, ht₁, hΛ₁⟩ :=
    hs.intermediate_value₂ ht₀ ht hcont continuousOn_const hΛ₀.le hge
  rcases hdich t₁ ht₁ hΛ₁.symm.le with hle_a | hge_b <;> linarith

/-- Continuous-path superlinear polynomial barrier on a preconnected set: if `0 < δ₀`, `0 ≤ C₁`,
`0 ≤ C₂`, `0 < C₃`, `δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃`, and a non-negative continuous family
`Λ : α → ℝ` on a preconnected set `s` starts with `Λ t₀ < C₃` at `t₀ ∈ s` and satisfies the
conditional superlinear estimate `C₃ ≤ Λ t → Λ t / δ₀ ^ 2 ≤ C₁ + C₂ * Λ t ^ p`, then `Λ t < C₃`
for every `t ∈ s`. -/
theorem forall_lt_of_isPreconnected_of_superlinear_bound {s : Set α}
    (hs : IsPreconnected s) {t₀ : α} (ht₀ : t₀ ∈ s) {Λ : α → ℝ} (hcont : ContinuousOn Λ s)
    {δ₀ C₁ C₂ C₃ : ℝ} {p : ℕ}
    (hδ₀ : 0 < δ₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃)
    (hsmall : δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃)
    (hΛ₀ : Λ t₀ < C₃) (hnonneg : ∀ t ∈ s, 0 ≤ Λ t)
    (hbound : ∀ t ∈ s, C₃ ≤ Λ t → Λ t / δ₀ ^ 2 ≤ C₁ + C₂ * Λ t ^ p) :
    ∀ t ∈ s, Λ t < C₃ := by
  have hsmall' : δ₀ ^ 2 * (C₁ + C₂ * (C₃ + 0) ^ p) < C₃ := by simpa using hsmall
  obtain ⟨a, b, _, _, haC₃, hbC₃, hgap⟩ :=
    exists_dichotomy_of_superlinear_bound hC₁ hC₂ hC₃ le_rfl hδ₀ hsmall'
  have hb : C₃ < b := by linarith
  refine forall_lt_of_isPreconnected_of_conditional_dichotomy hs ht₀ hcont haC₃ hb hΛ₀ ?_
  intro t ht hge
  exact hgap (Λ t) ⟨hnonneg t ht, hbound t ht hge⟩

/-- Relaxed margin corollary (`C₃ + M` upper bound for any `0 ≤ M`) of
`forall_lt_of_isPreconnected_of_superlinear_bound`. -/
theorem forall_le_add_of_isPreconnected_of_superlinear_bound {s : Set α}
    (hs : IsPreconnected s) {t₀ : α} (ht₀ : t₀ ∈ s) {Λ : α → ℝ} (hcont : ContinuousOn Λ s)
    {δ₀ C₁ C₂ C₃ M : ℝ} {p : ℕ}
    (hδ₀ : 0 < δ₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) (hM : 0 ≤ M)
    (hsmall : δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃)
    (hΛ₀ : Λ t₀ < C₃) (hnonneg : ∀ t ∈ s, 0 ≤ Λ t)
    (hbound : ∀ t ∈ s, C₃ ≤ Λ t → Λ t / δ₀ ^ 2 ≤ C₁ + C₂ * Λ t ^ p) :
    ∀ t ∈ s, Λ t ≤ C₃ + M := by
  intro t ht
  have hlt := forall_lt_of_isPreconnected_of_superlinear_bound hs ht₀ hcont
    hδ₀ hC₁ hC₂ hC₃ hsmall hΛ₀ hnonneg hbound t ht
  linarith

end ContinuousDichotomyBarrier

/-! ### 3. Korevaar Rational Exponent and Quadratic Cutoff Inequalities -/

section KorevaarExponent

/-- The Korevaar logarithmic test-function exponent `1 / (11 * (n : ℝ))` in dimension `n`. -/
def korevaarExponent (n : ℕ) : ℝ :=
  1 / (11 * (n : ℝ))

theorem korevaarExponent_def (n : ℕ) :
    korevaarExponent n = 1 / (11 * (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem korevaarExponent_zero : korevaarExponent 0 = 0 := by
  simp [korevaarExponent]

/-- For every dimension `1 ≤ n`, `0 < korevaarExponent n`. -/
theorem korevaarExponent_pos {n : ℕ} (hn : 1 ≤ n) : 0 < korevaarExponent n := by
  rw [korevaarExponent_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- For every dimension `1 ≤ n`, `korevaarExponent n < 1`. -/
theorem korevaarExponent_lt_one {n : ℕ} (hn : 1 ≤ n) : korevaarExponent n < 1 := by
  rw [korevaarExponent_def]
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : (1 : ℝ) < 11 * (n : ℝ) := by linarith
  exact (div_lt_one (by positivity)).mpr hden

/-- Strict Korevaar third-derivative trace-absorption bound: for `1 ≤ n` and
`c = korevaarExponent n = 1 / (11 * (n : ℝ))`,
`(1 + c) * ((1 + c) / (1 - c)) + 2 * c < 1 + 1 / (2 * (n : ℝ))`. -/
theorem korevaarExponent_trace_lt {n : ℕ} (hn : 1 ≤ n) :
    (1 + korevaarExponent n) * ((1 + korevaarExponent n) / (1 - korevaarExponent n)) +
        2 * korevaarExponent n <
      1 + 1 / (2 * (n : ℝ)) := by
  set c : ℝ := korevaarExponent n
  have hc_pos : 0 < c := korevaarExponent_pos hn
  have hc_lt : c < 1 := korevaarExponent_lt_one hn
  have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hc_eq : c * (11 * (n : ℝ)) = 1 := by
    simp only [c, korevaarExponent_def]
    field_simp [hn_pos.ne']
  -- Clear positive denominators `1 - c` and `2 * n`
  have hden : 0 < (1 - c) * (2 * (n : ℝ)) := mul_pos h1mc (by positivity)
  suffices hdiff : 0 < (1 + 1 / (2 * (n : ℝ)) -
      ((1 + c) * ((1 + c) / (1 - c)) + 2 * c)) * ((1 - c) * (2 * (n : ℝ))) by
    have hpos := pos_of_mul_pos_left hdiff hden.le
    linarith
  have hexpand :
      (1 + 1 / (2 * (n : ℝ)) - ((1 + c) * ((1 + c) / (1 - c)) + 2 * c)) *
          ((1 - c) * (2 * (n : ℝ))) =
        1 - c - 10 * (n : ℝ) * c + 2 * (n : ℝ) * c ^ 2 := by
    field_simp [h1mc.ne', hn_pos.ne']
    ring
  rw [hexpand]
  have h10nc : 10 * (n : ℝ) * c = 10 / 11 := by
    calc
      10 * (n : ℝ) * c = (10 / 11) * (c * (11 * (n : ℝ))) := by ring
      _ = 10 / 11 := by rw [hc_eq, mul_one]
  have h2nc : 2 * (n : ℝ) * c ^ 2 = (2 / 11) * c := by
    calc
      2 * (n : ℝ) * c ^ 2 = (2 / 11) * (c * (11 * (n : ℝ))) * c := by ring
      _ = (2 / 11) * c := by rw [hc_eq, mul_one]
  have hc_le : c ≤ 1 / 11 := by
    change korevaarExponent n ≤ 1 / 11
    rw [korevaarExponent_def]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  linarith

/-- Non-strict Korevaar third-derivative trace-absorption bound: for `1 ≤ n` and
`c = korevaarExponent n`, `(1 + c) * ((1 + c) / (1 - c)) + 2 * c ≤ 1 + 1 / (2 * (n : ℝ))`. -/
theorem korevaarExponent_trace_bound {n : ℕ} (hn : 1 ≤ n) :
    (1 + korevaarExponent n) * ((1 + korevaarExponent n) / (1 - korevaarExponent n)) +
        2 * korevaarExponent n ≤
      1 + 1 / (2 * (n : ℝ)) :=
  (korevaarExponent_trace_lt hn).le

/-- Quadratic cutoff vanishing outside the radius-`5 / 4` ball: when `0 < δ₀`,
`gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2`, and `(5 / 4 : ℝ) ^ 2 ≤ xSq`,
`1 + gSq / δ₀ ^ 2 - 2 * xSq < 0`. -/
theorem korevaar_cutoff_neg_outside_ball {δ₀ gSq xSq : ℝ}
    (hδ₀ : 0 < δ₀) (hg : gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2) (hx : (5 / 4 : ℝ) ^ 2 ≤ xSq) :
    1 + gSq / δ₀ ^ 2 - 2 * xSq < 0 := by
  have hδsq : 0 < δ₀ ^ 2 := pow_pos hδ₀ 2
  have hquot : gSq / δ₀ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
    rw [div_le_iff₀ hδsq]
    calc
      gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2 := hg
      _ = (11 / 10 : ℝ) ^ 2 * δ₀ ^ 2 := by ring
  linarith

/-- Upper bound `221 / 100` (`= 2.21`) on the Korevaar quadratic cutoff `1 + gSq / δ₀ ^ 2` when
`0 < δ₀` and `gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2`. -/
theorem korevaar_cutoff_le_threshold {δ₀ gSq : ℝ}
    (hδ₀ : 0 < δ₀) (hg : gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2) :
    1 + gSq / δ₀ ^ 2 ≤ 221 / 100 := by
  have hδsq : 0 < δ₀ ^ 2 := pow_pos hδ₀ 2
  have hquot : gSq / δ₀ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
    rw [div_le_iff₀ hδsq]
    calc
      gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2 := hg
      _ = (11 / 10 : ℝ) ^ 2 * δ₀ ^ 2 := by ring
  linarith

/-- Base-ratio dominance `(2.3 / 2.21) ^ (11 * n) ≥ 1` in Korevaar's `C₃` eigenvalue threshold:
for all `n : ℕ` and `0 ≤ K`, `4 * (n : ℝ) * K ≤ ((221 / 100 : ℝ)⁻¹) ^ (11 * n) *`
`(4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * K)`. -/
theorem korevaar_threshold_base_le (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    4 * (n : ℝ) * K ≤
      ((221 / 100 : ℝ)⁻¹) ^ (11 * n) * (4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * K) := by
  have hratio_ge_one : (1 : ℝ) ≤ (221 / 100 : ℝ)⁻¹ * (23 / 10 : ℝ) := by norm_num
  have hpow_ge_one : (1 : ℝ) ≤ ((221 / 100 : ℝ)⁻¹ * (23 / 10 : ℝ)) ^ (11 * n) :=
    one_le_pow₀ hratio_ge_one
  rw [mul_pow] at hpow_ge_one
  have h4nK_nonneg : 0 ≤ 4 * (n : ℝ) * K := by positivity
  calc
    4 * (n : ℝ) * K = 1 * (4 * (n : ℝ) * K) := (one_mul _).symm
    _ ≤ (((221 / 100 : ℝ)⁻¹) ^ (11 * n) * (23 / 10 : ℝ) ^ (11 * n)) * (4 * (n : ℝ) * K) :=
      mul_le_mul_of_nonneg_right hpow_ge_one h4nK_nonneg
    _ = ((221 / 100 : ℝ)⁻¹) ^ (11 * n) * (4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * K) := by ring

/-- Bundled Korevaar cutoff vanishing, upper-threshold, and eigenvalue-ratio estimates. -/
theorem korevaar_cutoff_vanish_and_threshold {δ₀ gSq xSq K : ℝ} (n : ℕ)
    (hδ₀ : 0 < δ₀) (hg : gSq ≤ ((11 / 10 : ℝ) * δ₀) ^ 2)
    (hx : (5 / 4 : ℝ) ^ 2 ≤ xSq) (hK : 0 ≤ K) :
    1 + gSq / δ₀ ^ 2 - 2 * xSq < 0 ∧
      1 + gSq / δ₀ ^ 2 ≤ 221 / 100 ∧
      4 * (n : ℝ) * K ≤
        ((221 / 100 : ℝ)⁻¹) ^ (11 * n) * (4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * K) :=
  ⟨korevaar_cutoff_neg_outside_ball hδ₀ hg hx,
    korevaar_cutoff_le_threshold hδ₀ hg,
    korevaar_threshold_base_le n hK⟩

end KorevaarExponent

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma ten_pow_20_mul_100_pow_7_add_one_lt_ten_pow_541 :
    (10 : ℝ) ^ 20 * (1 + (100 : ℝ) ^ 7) < (10 : ℝ) ^ 541 := by
  have h1 : (10 : ℝ) ^ 20 * (1 + (100 : ℝ) ^ 7) < (10 : ℝ) ^ 35 := by norm_num
  have h2 : (10 : ℝ) ^ 35 < (10 : ℝ) ^ 541 :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  exact h1.trans h2

/-- Concrete numerical root-gap witness (`10 ^ 541 * x ≤ 1 + x ^ 7`, corresponding to
`δ₀ = (10 : ℝ) ^ (-541 / 2 : ℝ)`, `C₁ = 1`, `C₂ = 1`, `C₃ = 1`, `M = 99`, `p = 7`):
every `x ≥ 0` satisfying `10 ^ 541 * x ≤ 1 + x ^ 7` belongs to `[0, a] ∪ [b, ∞)` for explicit
thresholds `0 ≤ a < 1 < 100 < b`. -/
theorem exists_dichotomy_pow_seven_ten_pow_541 :
    let δ₀ : ℝ := ((10 : ℝ) ^ (541 : ℕ)) ^ (-(1 / 2 : ℝ))
    ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 100 < b ∧
      superlinearSublevel δ₀ 1 1 7 = {x : ℝ | 0 ≤ x ∧ (10 : ℝ) ^ (541 : ℕ) * x ≤ 1 + x ^ 7} ∧
      superlinearSublevel δ₀ 1 1 7 = Icc 0 a ∪ Ici b := by
  intro δ₀
  have h10_541_pos : (0 : ℝ) < (10 : ℝ) ^ (541 : ℕ) := by positivity
  have hδ₀_pos : 0 < δ₀ := rpow_pos_of_pos h10_541_pos _
  have hδ₀_sq : δ₀ ^ 2 = ((10 : ℝ) ^ (541 : ℕ))⁻¹ := by
    calc
      δ₀ ^ 2 = (((10 : ℝ) ^ (541 : ℕ)) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) :=
        (rpow_natCast _ 2).symm
      _ = ((10 : ℝ) ^ (541 : ℕ)) ^ (-(1 / 2 : ℝ) * 2) :=
        (rpow_mul h10_541_pos.le _ _).symm
      _ = ((10 : ℝ) ^ (541 : ℕ)) ^ (-1 : ℝ) := by norm_num
      _ = ((10 : ℝ) ^ (541 : ℕ))⁻¹ := rpow_neg_one _
  have hsmall : δ₀ ^ 2 * (1 + 1 * (1 + (99 : ℝ)) ^ 7) < 1 := by
    rw [hδ₀_sq, inv_mul_lt_iff₀ h10_541_pos, mul_one]
    have hbound := ten_pow_20_mul_100_pow_7_add_one_lt_ten_pow_541
    have h1 : (1 : ℝ) + 1 * (1 + (99 : ℝ)) ^ 7 ≤ (10 : ℝ) ^ 20 * (1 + (100 : ℝ) ^ 7) := by
      have h1020 : (1 : ℝ) ≤ (10 : ℝ) ^ 20 := one_le_pow₀ (by norm_num)
      have h100 : (1 : ℝ) + 1 * (1 + (99 : ℝ)) ^ 7 = 1 + (100 : ℝ) ^ 7 := by norm_num
      rw [h100]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) 7]
    exact h1.trans_lt hbound
  obtain ⟨a, b, ha0, ha1, hb100, _, _, _, _, hset⟩ :=
    exists_exact_roots_superlinearSublevel
      (C₁ := 1) (C₂ := 1) (C₃ := 1) (M := 99) (δ₀ := δ₀) (p := 7)
      zero_le_one zero_lt_one (by omega) zero_lt_one (by norm_num) hδ₀_pos hsmall
  have h100_eq : (1 : ℝ) + 99 = 100 := by norm_num
  rw [h100_eq] at hb100
  refine ⟨a, b, ha0, ha1, hb100, ?_, hset⟩
  ext x
  rw [mem_superlinearSublevel_iff, mem_ofPred_eq, hδ₀_sq, div_inv_eq_mul, one_mul, mul_comm]

/-- Sharpness witness for the smallness hypothesis `δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃`: at
`δ₀ = 1`, `C₁ = 1`, `C₂ = 1`, `C₃ = 1`, and `p = 2` (where `δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) = 2 ≥ 1`),
the entire closed unit interval `[0, 1]` (indeed all of `[0, ∞)`) lies in
`superlinearSublevel 1 1 1 2`. -/
theorem Icc_zero_one_subset_superlinearSublevel_unit_sq :
    Icc (0 : ℝ) 1 ⊆ superlinearSublevel 1 1 1 2 := by
  intro x hx
  rw [mem_superlinearSublevel_iff]
  refine ⟨hx.1, ?_⟩
  have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg (x - 1 / 2)
  linarith

/-- Continuous-path barrier sharpness counterexample: when `δ₀ ^ 2 * (C₁ + C₂ * C₃ ^ p) < C₃` is
omitted (`δ₀ = C₁ = C₂ = C₃ = 1`, `p = 2`), the continuous path `Λ = id` on the preconnected
interval `s = [0, 1]` satisfies `Λ 0 = 0 < 1`, `0 ≤ Λ t`, and `Λ t ∈ superlinearSublevel 1 1 1 2`
for all `t ∈ [0, 1]`, yet reaches `Λ 1 = 1` (refuting `∀ t ∈ s, Λ t < C₃`). -/
theorem superlinear_barrier_sharpness_unit_sq :
    IsPreconnected (Icc (0 : ℝ) 1) ∧
      (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      ContinuousOn (id : ℝ → ℝ) (Icc 0 1) ∧
      (id : ℝ → ℝ) 0 < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ∈ superlinearSublevel 1 1 1 2) ∧
      ¬ ∀ t ∈ Icc (0 : ℝ) 1, (id : ℝ → ℝ) t < 1 := by
  refine ⟨isPreconnected_Icc, ⟨le_rfl, zero_le_one⟩, continuousOn_id, zero_lt_one,
    fun t ht ↦ Icc_zero_one_subset_superlinearSublevel_unit_sq ht, ?_⟩
  intro hall
  have h1 := hall 1 ⟨zero_le_one, le_rfl⟩
  exact lt_irrefl (1 : ℝ) h1

end Witnesses

end Real
