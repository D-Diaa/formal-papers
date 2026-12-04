module

public import PaperLib.Analysis.Mulholland.Defs

import Mathlib.Analysis.Convex.Slope

/-!
# Mulholland's Minkowski Inequality and Log-Log Scaling Monotonicity

This module proves Mulholland's generalization of Minkowski's inequality for Young functions whose
log-log transform `s ↦ Real.log (Φ (Real.exp s))` is convex on `ℝ`, together with its underlying
log-log scaling ratio monotonicity, signed/norm-valued specializations, multi-term extensions, and
the sharpness counterexample showing that ordinary convexity alone does not suffice.

## Main declarations

* Order & inversion API (in `MeasureTheory`): `IsMulhollandYoung.monotoneOn_Ici`,
  `IsMulhollandYoung.apply_le_apply_iff`, `IsMulhollandYoung.apply_lt_apply_iff`,
  `IsMulhollandYoung.monotone_nFunctionInv`, `IsMulhollandYoung.nFunctionInv_le_iff`,
  `IsMulhollandYoung.le_nFunctionInv_iff`, `IsMulhollandYoung.nFunctionInv_le_of_le`,
  `IsMulhollandYoung.le_nFunctionInv_of_sum_mem`,
  `IsMulhollandYoung.abs_le_nFunctionInv_of_sum_mem`.
* Log-log scaling ratio monotonicity: `IsMulhollandYoung.div_apply_antitone`,
  `IsMulhollandYoung.antitoneOn_div_apply`, `IsMulhollandYoung.div_apply_monotone`,
  `IsMulhollandYoung.monotoneOn_div_apply`, `IsMulhollandYoung.div_mul_le_div_of_le`,
  `IsMulhollandYoung.doubling_ratio_monotone`.
* Mulholland's Minkowski inequality & specializations:
  `IsMulhollandYoung.nFunctionInv_sum_add_le`, `IsMulhollandYoung.nFunctionInv_sum_le_add_of_le`,
  `IsMulhollandYoung.nFunctionInv_sum_le_add_of_abs_le`,
  `IsMulhollandYoung.nFunctionInv_sum_add_le_real`, `IsMulhollandYoung.nFunctionInv_sum_sub_le`,
  `IsMulhollandYoung.nFunctionInv_add_le`, `IsMulhollandYoung.nFunctionInv_add_le_of_le`,
  `IsMulhollandYoung.nFunctionInv_sum_norm_add_le`,
  `IsMulhollandYoung.nFunctionInv_sum_norm_sub_le`, `IsMulhollandYoung.nFunctionInv_sum_sum_le`,
  `IsMulhollandYoung.nFunctionInv_sum_smul_le`, `IsMulhollandYoung.mul_nFunctionInv_sum_le`.
* Sharpness & witnesses: `huberProfile`, `convexOn_huberProfile`,
  `not_convexOn_logLogTransform_huberProfile`, `not_mulholland_ineq_without_logLogConvex`,
  `nFunctionInv_abs_rpow`, `nFunctionInv_rpow_sum_add_le`,
  `nFunctionInv_mulhollandOfChar_exp_sum_add_le`.

## References

H. P. Mulholland, *On generalizations of Minkowski's inequality in the form of a triangle
inequality*, Proc. London Math. Soc. (2) 51 (1949), 294–307.
-/

@[expose] public section

open Filter Set Topology

namespace MeasureTheory

section OrderAndScaling

/-- Every Mulholland Young function is monotone on `[0, ∞)`. -/
theorem IsMulhollandYoung.monotoneOn_Ici {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ) :
    MonotoneOn Φ (Ici 0) :=
  hΦ.strictMonoOn_Ici.monotoneOn

/-- Order equivalence for `Φ` on `[0, ∞)`: `Φ a ≤ Φ b ↔ a ≤ b` whenever `0 ≤ a` and
`0 ≤ b`. -/
theorem IsMulhollandYoung.apply_le_apply_iff {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Φ a ≤ Φ b ↔ a ≤ b :=
  hΦ.strictMonoOn_Ici.le_iff_le ha hb

/-- Strict order equivalence for `Φ` on `[0, ∞)`: `Φ a < Φ b ↔ a < b` whenever `0 ≤ a` and
`0 ≤ b`. -/
theorem IsMulhollandYoung.apply_lt_apply_iff {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Φ a < Φ b ↔ a < b :=
  hΦ.strictMonoOn_Ici.lt_iff_lt ha hb

/-- Global monotonicity of `nFunctionInv Φ` on `ℝ` for a Mulholland Young function `Φ`. -/
theorem IsMulhollandYoung.monotone_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ) :
    Monotone (nFunctionInv Φ) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [nFunctionInv_of_nonpos Φ (hxy.trans hy), nFunctionInv_of_nonpos Φ hy]
  · rcases le_or_gt x 0 with hx | hx
    · rw [nFunctionInv_of_nonpos Φ hx]
      exact hΦ.nFunctionInv_nonneg y
    · exact hΦ.strictMonoOn_nFunctionInv.monotoneOn hx.le hy.le hxy

/-- Galois-style upper characterization of `nFunctionInv Φ`: for `0 ≤ s` and `0 ≤ t`,
`nFunctionInv Φ s ≤ t ↔ s ≤ Φ t`. -/
theorem IsMulhollandYoung.nFunctionInv_le_iff {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : nFunctionInv Φ s ≤ t ↔ s ≤ Φ t := by
  rw [← hΦ.apply_le_apply_iff (hΦ.nFunctionInv_nonneg s) ht, hΦ.apply_nFunctionInv hs]

/-- Galois-style lower characterization of `nFunctionInv Φ`: for `0 ≤ s` and `0 ≤ t`,
`t ≤ nFunctionInv Φ s ↔ Φ t ≤ s`. -/
theorem IsMulhollandYoung.le_nFunctionInv_iff {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : t ≤ nFunctionInv Φ s ↔ Φ t ≤ s := by
  rw [← hΦ.apply_le_apply_iff ht (hΦ.nFunctionInv_nonneg s), hΦ.apply_nFunctionInv hs]

/-- Upper bound on `nFunctionInv Φ s` from `s ≤ Φ t` when `0 ≤ t`, without requiring `0 ≤ s`. -/
theorem IsMulhollandYoung.nFunctionInv_le_of_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ Φ t) : nFunctionInv Φ s ≤ t := by
  rcases le_or_gt s 0 with hs | hs
  · rwa [nFunctionInv_of_nonpos Φ hs]
  · exact (hΦ.nFunctionInv_le_iff hs.le ht).2 hst

/-- Coordinate bound from a finite modular sum for nonnegative terms: `a i ≤ nFunctionInv Φ
(∑ j ∈ s, Φ (a j))` whenever `i ∈ s` and `0 ≤ a i`. -/
theorem IsMulhollandYoung.le_nFunctionInv_of_sum_mem {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} {s : Finset ι} {a : ι → ℝ} {i : ι} (hi : i ∈ s) (hai : 0 ≤ a i) :
    a i ≤ nFunctionInv Φ (∑ j ∈ s, Φ (a j)) := by
  rw [hΦ.le_nFunctionInv_iff (Finset.sum_nonneg fun j _ ↦ hΦ.nonneg (a j)) hai]
  exact Finset.single_le_sum (fun j _ ↦ hΦ.nonneg (a j)) hi

/-- Coordinate bound from a finite modular sum for arbitrary real terms: `|a i| ≤ nFunctionInv Φ
(∑ j ∈ s, Φ (a j))` whenever `i ∈ s`. -/
theorem IsMulhollandYoung.abs_le_nFunctionInv_of_sum_mem {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} {s : Finset ι} {a : ι → ℝ} {i : ι} (hi : i ∈ s) :
    |a i| ≤ nFunctionInv Φ (∑ j ∈ s, Φ (a j)) := by
  have h := hΦ.le_nFunctionInv_of_sum_mem (a := fun j ↦ |a j|) hi (abs_nonneg (a i))
  simpa only [hΦ.abs] using h

private lemma convexOn_sub_le_sub_of_lt {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f)
    {u v u' v' : ℝ} (huv : u < v) (hu'v' : u' < v') (hu : u < u') (hd : v - u = v' - u') :
    f v - f u ≤ f v' - f u' := by
  have hd_pos : 0 < v - u := sub_pos.2 huv
  rcases lt_trichotomy v u' with hvu' | rfl | hu'v
  · have h1 := hconv.slope_mono_adjacent (mem_univ u) (mem_univ u') huv hvu'
    have h2 := hconv.slope_mono_adjacent (mem_univ v) (mem_univ v') hvu' hu'v'
    rw [hd] at h1
    exact (div_le_div_iff_of_pos_right hd_pos).1 (by rw [hd]; exact h1.trans h2)
  · have h1 := hconv.slope_mono_adjacent (mem_univ u) (mem_univ v') huv hu'v'
    rw [← hd] at h1
    exact (div_le_div_iff_of_pos_right hd_pos).1 h1
  · have hvv' : v < v' := by linarith
    have huu'_pos : 0 < u' - u := sub_pos.2 hu
    have huv'_eq : u' - u = v' - v := by linarith
    have h1 := hconv.slope_mono_adjacent (mem_univ u) (mem_univ v) hu hu'v
    have h2 := hconv.slope_mono_adjacent (mem_univ u') (mem_univ v') hu'v hvv'
    rw [← huv'_eq] at h2
    linarith [(div_le_div_iff_of_pos_right huu'_pos).1 (h1.trans h2)]

/-- **Log-log scaling ratio monotonicity**: for a Mulholland Young function `Φ`, `0 ≤ r ≤ 1`, and
`0 < x ≤ y`, the ratio `Φ (r * y) / Φ y` is at most `Φ (r * x) / Φ x`. -/
theorem IsMulhollandYoung.div_apply_antitone {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    Φ (r * y) / Φ y ≤ Φ (r * x) / Φ x := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [hΦ.map_zero]
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · have hy : 0 < y := hx.trans_le hxy
    rw [one_mul, one_mul, div_self (hΦ.pos_of_ne_zero hy.ne').ne',
      div_self (hΦ.pos_of_ne_zero hx.ne').ne']
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · exact le_rfl
  have hy : 0 < y := hx.trans hxy_lt
  have hrx : 0 < r * x := mul_pos hr_pos hx
  have hry : 0 < r * y := mul_pos hr_pos hy
  have hd : Real.log x - Real.log (r * x) = Real.log y - Real.log (r * y) := by
    rw [Real.log_mul hr_pos.ne' hx.ne', Real.log_mul hr_pos.ne' hy.ne']
    ring
  have hsub := convexOn_sub_le_sub_of_lt hΦ.convexOn_logLogTransform
    (Real.log_lt_log hrx (mul_lt_of_lt_one_left hx hr_lt))
    (Real.log_lt_log hry (mul_lt_of_lt_one_left hy hr_lt))
    (Real.log_lt_log hrx (mul_lt_mul_of_pos_left hxy_lt hr_pos)) hd
  simp only [Convex.logLogTransform_apply, Real.exp_log hx, Real.exp_log hrx, Real.exp_log hy,
    Real.exp_log hry] at hsub
  have hΦx : 0 < Φ x := hΦ.pos_of_ne_zero hx.ne'
  have hΦy : 0 < Φ y := hΦ.pos_of_ne_zero hy.ne'
  have hΦrx : 0 < Φ (r * x) := hΦ.pos_of_ne_zero hrx.ne'
  have hΦry : 0 < Φ (r * y) := hΦ.pos_of_ne_zero hry.ne'
  have hlog : Real.log (Φ (r * y) / Φ y) ≤ Real.log (Φ (r * x) / Φ x) := by
    rw [Real.log_div hΦry.ne' hΦy.ne', Real.log_div hΦrx.ne' hΦx.ne']
    linarith
  exact (Real.log_le_log_iff (div_pos hΦry hΦy) (div_pos hΦrx hΦx)).1 hlog

/-- For `r ∈ [0, 1]`, the scaling ratio `x ↦ Φ (r * x) / Φ x` is antitone on `(0, ∞)`. -/
theorem IsMulhollandYoung.antitoneOn_div_apply {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    AntitoneOn (fun x ↦ Φ (r * x) / Φ x) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ hΦ.div_apply_antitone hr0 hr1 hx hxy

/-- Dual log-log scaling ratio monotonicity: for a Mulholland Young function `Φ`, `1 ≤ r`, and
`0 < x ≤ y`, the ratio `Φ (r * x) / Φ x` is at most `Φ (r * y) / Φ y`. -/
theorem IsMulhollandYoung.div_apply_monotone {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    Φ (r * x) / Φ x ≤ Φ (r * y) / Φ y := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hy : 0 < y := hx.trans_le hxy
  have hrx : 0 < r * x := mul_pos hr_pos hx
  have hry : 0 < r * y := mul_pos hr_pos hy
  have hant := hΦ.div_apply_antitone (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr) hrx
    (mul_le_mul_of_nonneg_left hxy hr_pos.le)
  have hcx : r⁻¹ * (r * x) = x := by field_simp [hr_pos.ne']
  have hcy : r⁻¹ * (r * y) = y := by field_simp [hr_pos.ne']
  rw [hcx, hcy, div_le_div_iff₀ (hΦ.pos_of_ne_zero hry.ne') (hΦ.pos_of_ne_zero hrx.ne')] at hant
  rw [div_le_div_iff₀ (hΦ.pos_of_ne_zero hx.ne') (hΦ.pos_of_ne_zero hy.ne')]
  linarith

/-- For `1 ≤ r`, the scaling ratio `x ↦ Φ (r * x) / Φ x` is monotone on `(0, ∞)`. -/
theorem IsMulhollandYoung.monotoneOn_div_apply {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {r : ℝ} (hr : 1 ≤ r) :
    MonotoneOn (fun x ↦ Φ (r * x) / Φ x) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ hΦ.div_apply_monotone hr hx hxy

/-- Monotonicity of the doubling ratio `x ↦ Φ (2 * x) / Φ x` on `(0, ∞)` for a Mulholland Young
function `Φ`. -/
theorem IsMulhollandYoung.doubling_ratio_monotone {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Φ (2 * x) / Φ x ≤ Φ (2 * y) / Φ y :=
  hΦ.div_apply_monotone one_le_two hx hxy

/-- Rescaled quotient bound: if `0 ≤ a ≤ x`, `0 < x`, and `x ≤ y`, then
`Φ (a / x * y) / Φ y ≤ Φ a / Φ x`. -/
theorem IsMulhollandYoung.div_mul_le_div_of_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {a x y : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hx : 0 < x) (hxy : x ≤ y) :
    Φ (a / x * y) / Φ y ≤ Φ a / Φ x := by
  have h := hΦ.div_apply_antitone (div_nonneg ha0 hx.le) ((div_le_one hx).2 hax) hx hxy
  rwa [div_mul_cancel₀ _ hx.ne'] at h

end OrderAndScaling

section Minkowski

private lemma IsMulhollandYoung.eq_zero_of_nFunctionInv_sum_eq_zero {Φ : ℝ → ℝ}
    (hΦ : IsMulhollandYoung Φ) {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : nFunctionInv Φ (∑ i ∈ s, Φ (f i)) = 0) : ∀ i ∈ s, f i = 0 := by
  have hS_nn : 0 ≤ ∑ i ∈ s, Φ (f i) := Finset.sum_nonneg fun i _ ↦ hΦ.nonneg (f i)
  have hS0 : ∑ i ∈ s, Φ (f i) = 0 := by rw [← hΦ.apply_nFunctionInv hS_nn, h0, hΦ.map_zero]
  exact fun i hi ↦ hΦ.eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hΦ.nonneg (f j)).1 hS0 i hi)

/-- **Mulholland's Minkowski inequality** for nonnegative finite sequences: if `Φ` is a Mulholland
Young function and `a, b : ι → ℝ` are nonnegative on `s`, then
`nFunctionInv Φ (∑ i ∈ s, Φ (a i + b i)) ≤
  nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_add_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    nFunctionInv Φ (∑ i ∈ s, Φ (a i + b i)) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i)) := by
  set Sa : ℝ := ∑ i ∈ s, Φ (a i)
  set Sb : ℝ := ∑ i ∈ s, Φ (b i)
  set A : ℝ := nFunctionInv Φ Sa
  set B : ℝ := nFunctionInv Φ Sb
  have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun i _ ↦ hΦ.nonneg (a i)
  have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg fun i _ ↦ hΦ.nonneg (b i)
  have hA_nn : 0 ≤ A := hΦ.nFunctionInv_nonneg Sa
  have hB_nn : 0 ≤ B := hΦ.nFunctionInv_nonneg Sb
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have ha0 := hΦ.eq_zero_of_nFunctionInv_sum_eq_zero hA0.symm
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [ha0 i hi, zero_add], ← hA0, zero_add]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hb0 := hΦ.eq_zero_of_nFunctionInv_sum_eq_zero hB0.symm
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hb0 i hi, add_zero], ← hB0, add_zero]
  set C : ℝ := A + B
  have hC_pos : 0 < C := add_pos hA_pos hB_pos
  set θ : ℝ := A / C
  have hθ_nn : 0 ≤ θ := div_nonneg hA_pos.le hC_pos.le
  have h1θ_eq : 1 - θ = B / C := by dsimp [θ]; field_simp [hC_pos.ne']; dsimp [C]; ring
  have h1θ_nn : 0 ≤ 1 - θ := by rw [h1θ_eq]; exact div_nonneg hB_pos.le hC_pos.le
  have hΦA_pos : 0 < Φ A := hΦ.pos_of_ne_zero hA_pos.ne'
  have hΦB_pos : 0 < Φ B := hΦ.pos_of_ne_zero hB_pos.ne'
  have hΦC_pos : 0 < Φ C := hΦ.pos_of_ne_zero hC_pos.ne'
  have hterm : ∀ i ∈ s,
      Φ (a i + b i) / Φ C ≤ θ * (Φ (a i) / Φ A) + (1 - θ) * (Φ (b i) / Φ B) := fun i hi ↦ by
    have hcomb : a i + b i = θ • (a i / A * C) + (1 - θ) • (b i / B * C) := by
      simp only [smul_eq_mul, h1θ_eq, θ]
      field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne']
    have hconv := hΦ.convexOn.2 (mem_univ (a i / A * C)) (mem_univ (b i / B * C))
      hθ_nn h1θ_nn (add_sub_cancel θ 1)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hra := hΦ.div_mul_le_div_of_le (ha i hi) (hΦ.le_nFunctionInv_of_sum_mem hi (ha i hi))
      hA_pos (le_add_of_nonneg_right hB_pos.le)
    have hrb := hΦ.div_mul_le_div_of_le (hb i hi) (hΦ.le_nFunctionInv_of_sum_mem hi (hb i hi))
      hB_pos (le_add_of_nonneg_left hA_pos.le)
    calc
      Φ (a i + b i) / Φ C ≤
          (θ * Φ (a i / A * C) + (1 - θ) * Φ (b i / B * C)) / Φ C :=
          div_le_div_of_nonneg_right hconv hΦC_pos.le
      _ = θ * (Φ (a i / A * C) / Φ C) + (1 - θ) * (Φ (b i / B * C) / Φ C) := by ring
      _ ≤ θ * (Φ (a i) / Φ A) + (1 - θ) * (Φ (b i) / Φ B) :=
          add_le_add (mul_le_mul_of_nonneg_left hra hθ_nn)
            (mul_le_mul_of_nonneg_left hrb h1θ_nn)
  have hSa_pos : 0 < Sa := by rw [← hΦ.apply_nFunctionInv hSa_nn]; exact hΦA_pos
  have hSb_pos : 0 < Sb := by rw [← hΦ.apply_nFunctionInv hSb_nn]; exact hΦB_pos
  have hsum_div : (∑ i ∈ s, Φ (a i + b i)) / Φ C ≤ 1 := by
    calc
      (∑ i ∈ s, Φ (a i + b i)) / Φ C = ∑ i ∈ s, Φ (a i + b i) / Φ C := Finset.sum_div ..
      _ ≤ ∑ i ∈ s, (θ * (Φ (a i) / Φ A) + (1 - θ) * (Φ (b i) / Φ B)) :=
          Finset.sum_le_sum hterm
      _ = θ * (Sa / Φ A) + (1 - θ) * (Sb / Φ B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div,
            Finset.sum_div]
      _ = θ * 1 + (1 - θ) * 1 := by
          rw [hΦ.apply_nFunctionInv hSa_nn, hΦ.apply_nFunctionInv hSb_nn,
            div_self hSa_pos.ne', div_self hSb_pos.ne']
      _ = 1 := by ring
  exact hΦ.nFunctionInv_le_of_le hC_pos.le ((div_le_one hΦC_pos).1 hsum_div)

/-- Triangle-friendly nonnegative domination variant of Mulholland's Minkowski inequality: if
`0 ≤ c i ≤ a i + b i` on `s` (with `0 ≤ a i` and `0 ≤ b i`), then
`nFunctionInv Φ (∑ i ∈ s, Φ (c i)) ≤
  nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_le_add_of_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) {a b c : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hcab : ∀ i ∈ s, c i ≤ a i + b i) :
    nFunctionInv Φ (∑ i ∈ s, Φ (c i)) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i)) := by
  have hle : ∑ i ∈ s, Φ (c i) ≤ ∑ i ∈ s, Φ (a i + b i) :=
    Finset.sum_le_sum fun i hi ↦
      hΦ.monotoneOn_Ici (hc i hi) (add_nonneg (ha i hi) (hb i hi)) (hcab i hi)
  exact (hΦ.monotone_nFunctionInv hle).trans (hΦ.nFunctionInv_sum_add_le s ha hb)

/-- Triangle-friendly signed domination variant of Mulholland's Minkowski inequality: if
`|c i| ≤ |a i| + |b i|` on `s`, then `nFunctionInv Φ (∑ i ∈ s, Φ (c i)) ≤
  nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_le_add_of_abs_le {Φ : ℝ → ℝ}
    (hΦ : IsMulhollandYoung Φ) {ι : Type*} (s : Finset ι) {a b c : ι → ℝ}
    (hcab : ∀ i ∈ s, |c i| ≤ |a i| + |b i|) :
    nFunctionInv Φ (∑ i ∈ s, Φ (c i)) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i)) := by
  have h := hΦ.nFunctionInv_sum_le_add_of_le s
    (a := fun i ↦ |a i|) (b := fun i ↦ |b i|) (c := fun i ↦ |c i|)
    (fun i _ ↦ abs_nonneg (a i)) (fun i _ ↦ abs_nonneg (b i))
    (fun i _ ↦ abs_nonneg (c i)) hcab
  simpa only [hΦ.abs] using h

/-- Unrestricted signed Mulholland Minkowski inequality for arbitrary `a b : ι → ℝ` on `s`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_add_le_real {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    nFunctionInv Φ (∑ i ∈ s, Φ (a i + b i)) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ (a i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i)) :=
  hΦ.nFunctionInv_sum_le_add_of_abs_le s fun i _ ↦ abs_add_le (a i) (b i)

/-- Triangle inequality for the Mulholland modular functional on differences `a - c`:
`nFunctionInv Φ (∑ i ∈ s, Φ (a i - c i)) ≤
  nFunctionInv Φ (∑ i ∈ s, Φ (a i - b i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i - c i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_sub_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) :
    nFunctionInv Φ (∑ i ∈ s, Φ (a i - c i)) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ (a i - b i)) + nFunctionInv Φ (∑ i ∈ s, Φ (b i - c i)) := by
  simpa only [sub_add_sub_cancel] using
    hΦ.nFunctionInv_sum_add_le_real s (fun i ↦ a i - b i) (fun i ↦ b i - c i)

/-- Two-term specialization of Mulholland's Minkowski inequality for arbitrary real numbers:
`nFunctionInv Φ (Φ (a₁ + b₁) + Φ (a₂ + b₂)) ≤
  nFunctionInv Φ (Φ a₁ + Φ a₂) + nFunctionInv Φ (Φ b₁ + Φ b₂)`. -/
theorem IsMulhollandYoung.nFunctionInv_add_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    (a₁ a₂ b₁ b₂ : ℝ) :
    nFunctionInv Φ (Φ (a₁ + b₁) + Φ (a₂ + b₂)) ≤
      nFunctionInv Φ (Φ a₁ + Φ a₂) + nFunctionInv Φ (Φ b₁ + Φ b₂) := by
  have h := hΦ.nFunctionInv_sum_add_le_real (Finset.univ : Finset (Fin 2)) ![a₁, a₂] ![b₁, b₂]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- Two-term dominated specialization of Mulholland's Minkowski inequality for nonnegative reals
`c₁, c₂` satisfying `c₁ ≤ a₁ + b₁` and `c₂ ≤ a₂ + b₂`. -/
theorem IsMulhollandYoung.nFunctionInv_add_le_of_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : c₁ ≤ a₁ + b₁) (h₂ : c₂ ≤ a₂ + b₂) :
    nFunctionInv Φ (Φ c₁ + Φ c₂) ≤
      nFunctionInv Φ (Φ a₁ + Φ a₂) + nFunctionInv Φ (Φ b₁ + Φ b₂) := by
  have h := hΦ.nFunctionInv_sum_le_add_of_le (Finset.univ : Finset (Fin 2))
    (a := ![|a₁|, |a₂|]) (b := ![|b₁|, |b₂|]) (c := ![c₁, c₂])
    (Fin.forall_fin_two.2 ⟨fun _ ↦ abs_nonneg a₁, fun _ ↦ abs_nonneg a₂⟩)
    (Fin.forall_fin_two.2 ⟨fun _ ↦ abs_nonneg b₁, fun _ ↦ abs_nonneg b₂⟩)
    (Fin.forall_fin_two.2 ⟨fun _ ↦ hc₁, fun _ ↦ hc₂⟩)
    (Fin.forall_fin_two.2
      ⟨fun _ ↦ h₁.trans (add_le_add (le_abs_self a₁) (le_abs_self b₁)),
       fun _ ↦ h₂.trans (add_le_add (le_abs_self a₂) (le_abs_self b₂))⟩)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hΦ.abs] using h

/-- Normed-space triangle inequality for the Mulholland modular functional:
`nFunctionInv Φ (∑ i ∈ s, Φ ‖u i + v i‖) ≤
  nFunctionInv Φ (∑ i ∈ s, Φ ‖u i‖) + nFunctionInv Φ (∑ i ∈ s, Φ ‖v i‖)`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_norm_add_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι) (u v : ι → E) :
    nFunctionInv Φ (∑ i ∈ s, Φ ‖u i + v i‖) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ ‖u i‖) + nFunctionInv Φ (∑ i ∈ s, Φ ‖v i‖) :=
  hΦ.nFunctionInv_sum_le_add_of_le s (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_add_le (u i) (v i))

/-- Normed-space difference triangle inequality for the Mulholland modular functional. -/
theorem IsMulhollandYoung.nFunctionInv_sum_norm_sub_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι) (u v w : ι → E) :
    nFunctionInv Φ (∑ i ∈ s, Φ ‖u i - w i‖) ≤
      nFunctionInv Φ (∑ i ∈ s, Φ ‖u i - v i‖) + nFunctionInv Φ (∑ i ∈ s, Φ ‖v i - w i‖) :=
  hΦ.nFunctionInv_sum_le_add_of_le s (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ by simpa only [sub_add_sub_cancel] using norm_add_le (u i - v i) (v i - w i))

/-- Iterated multi-term Mulholland Minkowski inequality for finite sums of functions:
`nFunctionInv Φ (∑ i ∈ s, Φ (∑ j ∈ t, a j i)) ≤
  ∑ j ∈ t, nFunctionInv Φ (∑ i ∈ s, Φ (a j i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_sum_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : κ → ι → ℝ) :
    nFunctionInv Φ (∑ i ∈ s, Φ (∑ j ∈ t, a j i)) ≤
      ∑ j ∈ t, nFunctionInv Φ (∑ i ∈ s, Φ (a j i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hΦ.map_zero]
  | @insert k t hk ih =>
    have hsum : ∑ i ∈ s, Φ (∑ j ∈ insert k t, a j i) = ∑ i ∈ s, Φ (a k i + ∑ j ∈ t, a j i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_insert hk]
    rw [hsum, Finset.sum_insert hk]
    exact (hΦ.nFunctionInv_sum_add_le_real s (a k) (fun i ↦ ∑ j ∈ t, a j i)).trans
      (add_le_add le_rfl ih)

/-- Super-unit dilation sub-homogeneity: for `1 ≤ |r|`,
`nFunctionInv Φ (∑ i ∈ s, Φ (r * a i)) ≤ |r| * nFunctionInv Φ (∑ i ∈ s, Φ (a i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_smul_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ |r|) (a : ι → ℝ) :
    nFunctionInv Φ (∑ i ∈ s, Φ (r * a i)) ≤ |r| * nFunctionInv Φ (∑ i ∈ s, Φ (a i)) := by
  set Sa : ℝ := ∑ i ∈ s, Φ (a i)
  set A : ℝ := nFunctionInv Φ Sa
  have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun i _ ↦ hΦ.nonneg (a i)
  have hA_nn : 0 ≤ A := hΦ.nFunctionInv_nonneg Sa
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have ha0 := hΦ.eq_zero_of_nFunctionInv_sum_eq_zero hA0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, mul_zero, hΦ.map_zero],
      nFunctionInv_zero, ← hA0, mul_zero]
  have hrA_pos : 0 < |r| * A := mul_pos (zero_lt_one.trans_le hr) hA_pos
  have hΦA_pos : 0 < Φ A := hΦ.pos_of_ne_zero hA_pos.ne'
  have hSa_pos : 0 < Sa := by rw [← hΦ.apply_nFunctionInv hSa_nn]; exact hΦA_pos
  have hterm : ∀ i ∈ s, Φ (r * a i) ≤ (Φ (|r| * A) / Φ A) * Φ (a i) := fun i hi ↦ by
    rw [← hΦ.abs (r * a i), abs_mul, ← hΦ.abs (a i)]
    rcases eq_or_lt_of_le (abs_nonneg (a i)) with hai0 | hai_pos
    · rw [← hai0, mul_zero, hΦ.map_zero, mul_zero]
    · exact (div_le_iff₀ (hΦ.pos_of_ne_zero hai_pos.ne')).1
        (hΦ.div_apply_monotone hr hai_pos (hΦ.abs_le_nFunctionInv_of_sum_mem hi))
  have hsum : ∑ i ∈ s, Φ (r * a i) ≤ Φ (|r| * A) := by
    calc
      ∑ i ∈ s, Φ (r * a i) ≤ ∑ i ∈ s, (Φ (|r| * A) / Φ A) * Φ (a i) :=
          Finset.sum_le_sum hterm
      _ = (Φ (|r| * A) / Φ A) * Sa := (Finset.mul_sum ..).symm
      _ = Φ (|r| * A) := by rw [hΦ.apply_nFunctionInv hSa_nn, div_mul_cancel₀ _ hSa_pos.ne']
  exact hΦ.nFunctionInv_le_of_le hrA_pos.le hsum

/-- Sub-unit dilation lower homogeneity: for `|r| ≤ 1`,
`|r| * nFunctionInv Φ (∑ i ∈ s, Φ (a i)) ≤ nFunctionInv Φ (∑ i ∈ s, Φ (r * a i))`. -/
theorem IsMulhollandYoung.mul_nFunctionInv_sum_le {Φ : ℝ → ℝ} (hΦ : IsMulhollandYoung Φ)
    {ι : Type*} (s : Finset ι) {r : ℝ} (hr : |r| ≤ 1) (a : ι → ℝ) :
    |r| * nFunctionInv Φ (∑ i ∈ s, Φ (a i)) ≤ nFunctionInv Φ (∑ i ∈ s, Φ (r * a i)) := by
  rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hr_pos
  · rw [← hr0, zero_mul]
    exact hΦ.nFunctionInv_nonneg _
  have hr_ne : r ≠ 0 := abs_pos.1 hr_pos
  have h := hΦ.nFunctionInv_sum_smul_le s (by rw [abs_inv]; exact (one_le_inv₀ hr_pos).2 hr)
    (fun i ↦ r * a i)
  have hcancel : ∀ i, r⁻¹ * (r * a i) = a i := fun i ↦ by field_simp [hr_ne]
  simp only [hcancel, abs_inv] at h
  exact (le_inv_mul_iff₀ hr_pos).1 h

/-- Sub-unit contraction: for `|r| ≤ 1`,
`nFunctionInv Φ (∑ i ∈ s, Φ (r * a i)) ≤ nFunctionInv Φ (∑ i ∈ s, Φ (a i))`. -/
theorem IsMulhollandYoung.nFunctionInv_sum_smul_le_of_le_one {Φ : ℝ → ℝ}
    (hΦ : IsMulhollandYoung Φ) {ι : Type*} (s : Finset ι) {r : ℝ} (hr : |r| ≤ 1)
    (a : ι → ℝ) :
    nFunctionInv Φ (∑ i ∈ s, Φ (r * a i)) ≤ nFunctionInv Φ (∑ i ∈ s, Φ (a i)) := by
  refine hΦ.monotone_nFunctionInv (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← hΦ.abs (r * a i), ← hΦ.abs (a i), abs_mul]
  exact hΦ.monotoneOn_Ici (mul_nonneg (abs_nonneg r) (abs_nonneg (a i))) (abs_nonneg (a i))
    (mul_le_of_le_one_left (abs_nonneg (a i)) hr)

end Minkowski

section Witnesses

/-- The quadratic-linear Huber profile `t ↦ if |t| ≤ 1 then t ^ 2 else 2 * |t| - 1`. It is even,
globally convex, vanishes at `0`, strictly increasing on `[0, ∞)`, and coercive at `+∞`, yet fails
log-log convexity and Mulholland's Minkowski inequality. -/
noncomputable def huberProfile (t : ℝ) : ℝ :=
  if |t| ≤ 1 then t ^ 2 else 2 * |t| - 1

/-- Definitional unfolding of `MeasureTheory.huberProfile`. -/
theorem huberProfile_def (t : ℝ) :
    huberProfile t = if |t| ≤ 1 then t ^ 2 else 2 * |t| - 1 :=
  rfl

/-- Evaluation of `huberProfile` at `0`. -/
@[simp, grind =]
theorem huberProfile_zero : huberProfile 0 = 0 := by simp [huberProfile_def]

/-- Evenness of `huberProfile`. -/
theorem huberProfile_even : Function.Even huberProfile := fun t ↦ by simp [huberProfile_def]

/-- Evaluation of `huberProfile` on `[-1, 1]`. -/
theorem huberProfile_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : huberProfile t = t ^ 2 := by
  rw [huberProfile_def]; split_ifs; rfl

/-- Evaluation of `huberProfile` for `1 < |t|`. -/
theorem huberProfile_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : huberProfile t = 2 * |t| - 1 := by
  rw [huberProfile_def]; split_ifs with h; exacts [(ht.not_ge h).elim, rfl]

private lemma huberProfile_supporting_line {s t : ℝ} (hs : |s| ≤ 1) :
    2 * s * t - s ^ 2 ≤ huberProfile t := by
  rw [huberProfile_def]
  split_ifs with ht
  · nlinarith [sq_nonneg (t - s)]
  · have hlt : 1 < |t| := lt_of_not_ge ht
    have hst : s * t ≤ |s| * |t| := (le_abs_self (s * t)).trans_eq (abs_mul s t)
    have h1s : 0 ≤ 1 - |s| := sub_nonneg.2 hs
    nlinarith [sq_abs s, sq_nonneg (1 - |s|)]

private lemma huberProfile_eq_supporting_line (z : ℝ) :
    ∃ s : ℝ, |s| ≤ 1 ∧ huberProfile z = 2 * s * z - s ^ 2 := by
  by_cases hz : |z| ≤ 1
  · exact ⟨z, hz, by rw [huberProfile_of_abs_le_one hz]; ring⟩
  · have hlt : 1 < |z| := lt_of_not_ge hz
    rcases le_or_gt 0 z with h0 | h0
    · exact ⟨1, by norm_num, by rw [huberProfile_of_one_lt_abs hlt, abs_of_nonneg h0]; ring⟩
    · exact ⟨-1, by norm_num, by rw [huberProfile_of_one_lt_abs hlt, abs_of_neg h0]; ring⟩

/-- Global convexity of `huberProfile` on `ℝ`. -/
theorem convexOn_huberProfile : ConvexOn ℝ univ huberProfile := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨s, hs, hEq⟩ := huberProfile_eq_supporting_line (a • x + b • y)
  simp only [smul_eq_mul] at hEq ⊢
  rw [hEq]
  calc
    2 * s * (a * x + b * y) - s ^ 2 =
        a * (2 * s * x - s ^ 2) + b * (2 * s * y - s ^ 2) := by
      linear_combination (s ^ 2) * hab
    _ ≤ a * huberProfile x + b * huberProfile y :=
      add_le_add (mul_le_mul_of_nonneg_left (huberProfile_supporting_line hs) ha)
        (mul_le_mul_of_nonneg_left (huberProfile_supporting_line hs) hb)

/-- Strict monotonicity of `huberProfile` on `[0, ∞)`. -/
theorem strictMonoOn_huberProfile_Ici : StrictMonoOn huberProfile (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hx0.trans hxy.le
  rw [huberProfile_def, huberProfile_def, abs_of_nonneg hx0, abs_of_nonneg hy0]
  split_ifs with hx1 hy1 hy1
  · nlinarith
  · have : 1 < y := lt_of_not_ge hy1; nlinarith
  · exact (hx1 (hxy.le.trans hy1)).elim
  · linarith

/-- Coercivity of `huberProfile` at `+∞`. -/
theorem tendsto_huberProfile_atTop : Tendsto huberProfile atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have h1 : 1 < |t| := by rw [abs_of_nonneg (by linarith)]; linarith
  rw [huberProfile_of_one_lt_abs h1, abs_of_nonneg (by linarith)]
  dsimp; linarith

/-- Non-convexity of the log-log transform of `huberProfile` on `ℝ`. -/
theorem not_convexOn_logLogTransform_huberProfile :
    ¬ ConvexOn ℝ univ (Convex.logLogTransform huberProfile) := by
  intro hconv
  have hineq := hconv.2 (mem_univ (-Real.log 2)) (mem_univ (Real.log 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-Real.log 2) + (1 / 2 : ℝ) • Real.log 2 = 0 by
    simp only [smul_eq_mul]; ring] at hineq
  have h0 : Convex.logLogTransform huberProfile 0 = 0 := by
    rw [Convex.logLogTransform_apply, Real.exp_zero, huberProfile_of_abs_le_one (by norm_num)]
    simp
  have hneg : Convex.logLogTransform huberProfile (-Real.log 2) = Real.log (1 / 4 : ℝ) := by
    rw [Convex.logLogTransform_apply, Real.exp_neg, Real.exp_log (by norm_num),
      huberProfile_of_abs_le_one (by norm_num)]; norm_num
  have hpos : Convex.logLogTransform huberProfile (Real.log 2) = Real.log (3 : ℝ) := by
    rw [Convex.logLogTransform_apply, Real.exp_log (by norm_num),
      huberProfile_of_one_lt_abs (by norm_num), abs_of_pos (by norm_num)]; norm_num
  rw [h0, hneg, hpos, smul_eq_mul, smul_eq_mul] at hineq
  have hsum : Real.log (1 / 4 : ℝ) + Real.log (3 : ℝ) = Real.log (3 / 4 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)]

private lemma nFunctionInv_eq_of_strictMonoOn {Φ : ℝ → ℝ} (hmono : StrictMonoOn Φ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (hΦt : 0 < Φ t) : nFunctionInv Φ (Φ t) = t := by
  rw [nFunctionInv_def, ite_eq_left_iff.2 fun h ↦ (h hΦt).elim]
  have hmem : ∀ x ∈ {x : ℝ | 0 ≤ x ∧ Φ x ≤ Φ t}, x ≤ t := fun x hx ↦ by
    by_contra hgt; push Not at hgt; exact (hmono ht hx.1 hgt).not_ge hx.2
  exact le_antisymm (csSup_le ⟨t, ht, le_rfl⟩ hmem) (le_csSup ⟨t, hmem⟩ ⟨ht, le_rfl⟩)

/-- Exact inverse value `nFunctionInv huberProfile (1 / 2) = Real.sqrt (1 / 2)`. -/
theorem huberProfile_nFunctionInv_half :
    nFunctionInv huberProfile (1 / 2) = Real.sqrt (1 / 2) := by
  have hsq_le : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hΦ : huberProfile (Real.sqrt (1 / 2 : ℝ)) = 1 / 2 := by
    rw [huberProfile_of_abs_le_one (abs_le.2 ⟨by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)], hsq_le⟩),
      Real.sq_sqrt (by norm_num)]
  have heq := nFunctionInv_eq_of_strictMonoOn strictMonoOn_huberProfile_Ici
    (Real.sqrt_nonneg (1 / 2)) (by rw [hΦ]; norm_num); rwa [hΦ] at heq

/-- Exact inverse value `nFunctionInv huberProfile 2 = 3 / 2`. -/
theorem huberProfile_nFunctionInv_two : nFunctionInv huberProfile 2 = 3 / 2 := by
  have hΦ : huberProfile (3 / 2 : ℝ) = 2 := by
    rw [huberProfile_of_one_lt_abs (by norm_num), abs_of_pos (by norm_num)]; norm_num
  have heq := nFunctionInv_eq_of_strictMonoOn strictMonoOn_huberProfile_Ici
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by rw [hΦ]; norm_num); rwa [hΦ] at heq

/-- **Sharpness of log-log convexity in Mulholland's Minkowski inequality**: `huberProfile`
satisfies evenness, global convexity, vanishing at `0`, strict monotonicity on `[0, ∞)`, and
coercivity at `+∞`, yet fails `ConvexOn ℝ univ (Convex.logLogTransform Φ)` and violates
Mulholland's inequality at `a = b = (1 / 2, 1 / 2)` (`√2 < 3 / 2`). -/
theorem not_mulholland_ineq_without_logLogConvex :
    ∃ Φ : ℝ → ℝ,
      Function.Even Φ ∧ ConvexOn ℝ univ Φ ∧ Φ 0 = 0 ∧ StrictMonoOn Φ (Ici 0) ∧
        Tendsto Φ atTop atTop ∧ ¬ ConvexOn ℝ univ (Convex.logLogTransform Φ) ∧
        nFunctionInv Φ (Φ (1 / 2) + Φ (1 / 2)) + nFunctionInv Φ (Φ (1 / 2) + Φ (1 / 2)) <
          nFunctionInv Φ (Φ (1 / 2 + 1 / 2) + Φ (1 / 2 + 1 / 2)) := by
  refine ⟨huberProfile, huberProfile_even, convexOn_huberProfile, huberProfile_zero,
    strictMonoOn_huberProfile_Ici, tendsto_huberProfile_atTop,
    not_convexOn_logLogTransform_huberProfile, ?_⟩
  have hhalf : huberProfile (1 / 2) + huberProfile (1 / 2) = 1 / 2 := by
    rw [huberProfile_of_abs_le_one (by norm_num)]; norm_num
  have hone : huberProfile (1 / 2 + 1 / 2) + huberProfile (1 / 2 + 1 / 2) = 2 := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, huberProfile_of_abs_le_one (by norm_num)]
    norm_num
  rw [hhalf, hone, huberProfile_nFunctionInv_half, huberProfile_nFunctionInv_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_nonneg (1 / 2 : ℝ)]

/-- Exact inverse of `t ↦ |t| ^ p` on `[0, ∞)` for `1 ≤ p`:
`nFunctionInv (fun t : ℝ ↦ |t| ^ p) s = s ^ (1 / p)` whenever `0 ≤ s`. -/
theorem nFunctionInv_abs_rpow {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    nFunctionInv (fun t : ℝ ↦ |t| ^ p) s = s ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hrhs_nn : 0 ≤ s ^ (1 / p) := Real.rpow_nonneg hs (1 / p)
  have heq : |(s ^ (1 / p))| ^ p = s := by
    rw [abs_of_nonneg hrhs_nn, ← Real.rpow_mul hs, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have h := (isMulhollandYoung_rpow hp).nFunctionInv_apply (s ^ (1 / p))
  rwa [heq, abs_of_nonneg hrhs_nn] at h

/-- Benchmark positive witness: instantiating Mulholland's Minkowski inequality on
`Φ t = |t| ^ p` (`1 ≤ p`) recovers the classical finite `L^p` Minkowski inequality. -/
theorem nFunctionInv_rpow_sum_add_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (a b : ι → ℝ) :
    (∑ i ∈ s, |a i + b i| ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, |a i| ^ p) ^ (1 / p) + (∑ i ∈ s, |b i| ^ p) ^ (1 / p) := by
  have h := (isMulhollandYoung_rpow hp).nFunctionInv_sum_add_le_real s a b
  have hnn : ∀ f : ι → ℝ, 0 ≤ ∑ i ∈ s, |f i| ^ p :=
    fun f ↦ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (f i)) p
  rwa [nFunctionInv_abs_rpow hp (hnn (fun i ↦ a i + b i)), nFunctionInv_abs_rpow hp (hnn a),
    nFunctionInv_abs_rpow hp (hnn b)] at h

/-- Positive witness beyond `Δ₂`: the non-`Δ₂` Mulholland Young function
`mulhollandOfChar Real.exp` still satisfies Mulholland's Minkowski inequality. -/
theorem nFunctionInv_mulhollandOfChar_exp_sum_add_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    nFunctionInv (mulhollandOfChar Real.exp) (∑ i ∈ s, mulhollandOfChar Real.exp (a i + b i)) ≤
      nFunctionInv (mulhollandOfChar Real.exp) (∑ i ∈ s, mulhollandOfChar Real.exp (a i)) +
        nFunctionInv (mulhollandOfChar Real.exp) (∑ i ∈ s, mulhollandOfChar Real.exp (b i)) :=
  isMulhollandYoung_mulhollandOfChar_exp.nFunctionInv_sum_add_le_real s a b

end Witnesses

end MeasureTheory
